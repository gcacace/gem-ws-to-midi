#!/usr/bin/env python3
# gem-ws-to-midi - convert GEM WS1 / WS2 / WS3 floppy dumps to MIDI files.
# Copyright 2026 Gianluca Cacace
# Licensed under the Apache License, Version 2.0 (see LICENSE and NOTICE).
"""Convert GEM WS1 / WS2 / WS3 (WS I, WS II, WS III) floppy dumps to MIDI.

Reads the .ALL (and .SEQ) files that General Music (GEM) WS-series arranger
workstations save to floppy disk and writes Standard MIDI Files for their
songs and user styles.

Reverse-engineered format notes (summary; see FORMAT.md for the full
description and the evidence behind it)
======================================================================
Each .ALL file is a raw dump of the keyboard RAM (60415 bytes).  File offset
``F`` corresponds to RAM address ``F + 0x1301``.

Sounds: 128 records of 32 bytes at file offset 0x0C, each holding a 7-char
name followed by the sound's settings.  In WS2 files the settings include a
timbre byte (at offset name + 0x0f): a 6-bit number indexing a fixed list 
of 64 factory timbres (TIMBRE_LIST below).

A .SEQ file holds only the sequencer part of the dump (the .ALL file from
offset 0x4400 on, 43007 bytes); its sound names come from a .VCE file
(6-byte header, then 32-byte sound records) in the same folder, if present.

Setups ("globals"), file offset 0x13CB, 128 records of 96 bytes: 0-31
keyboard setups, 32-63 one per song slot, 64-127 one per style.  A record
is a 7-char name, 2 bytes, then 5 part records of 13 bytes,
[flags/volume][sound][part number]..., parts 0-4 matching tracks 0-4.
A .GLO file holds the same records, starting at offset 0x5F.

Styles: the even pointer entries (j = 2*k) are the 32 user-style slots k.
Each of those entries holds four pattern addresses, one per byte position:
    +0 Fill            (usually 1 bar; the Fill button)
    +1 Intro/Ending    (the Intro/End button; one pattern serves as both)
    +2 Main loop       (1-8 bars)
    +3 Variation       (an alternative main loop; not every style has one)
Tracks: 0 drums, 1 bass, 2-3 accompaniment.  Every pattern is written over
one major chord, whose root is byte 1 of the pattern's first record (almost
always C, sometimes A).  Style directory at 0x4666, 9 bytes per slot like the
song directory; slot k's sounds are in setup 64+k.  With --chords the
converter plays a style over a chord sequence, switching sections with
[Intro] [Fill] [Main] [Var] [End]: bass and accompaniment are transposed
from the pattern's chord to each chord's root and their thirds, sixths and
sevenths adjusted to the chord type, as an arranger keyboard does.

Song chains, file offset 0x48FE: 128 entries of 2 bytes [count][0x20+slot].
An entry with count 0 starts a chain; following entries play their slot
count times.  Joined output follows the first chain that plays every song
of the dump (in order of first appearance); otherwise slot order is kept.

Song directory (32 song slots), file offset 0x4546, 9 bytes per slot:
    [track mask] [tempo/2] [7-char name]

Song start pointers: 64 entries (j = 0..63) split in two byte tables,
    hi = file[0x4A00 + 4*j + 2], lo = file[0x4B00 + 4*j + 2]
Song slot ``s`` uses entry ``j = 2*s + 1`` (byte position +2); even
entries are the user styles (see above).

Sequencer memory, RAM 0x5F00..0xFEFF, is made of 128-byte blocks:
    +0  next block address (big endian, 0xFFxx / 0x00xx = none)
    +2  bar length in ticks (0x60 = 4/4, 0x48 = 3/4 or 6/8, 0x30 = 2/4 ...)
    +3  ticks per beat (0x18 = quarter note, 0x0C = eighth note)
    +4  31 event records of 4 bytes each

Event records ``[b0 b1 b2 b3]``:
    F2 hh ll xx   bar line; hhll = address of the next bar line
    F2 AA AA AA   end of song
    F1 .. .. ..   end of song (written after the last bar line)
    F3 hh ll xx   continue reading at address hhll (inserted edits)
    otherwise b0 = tick position inside the current bar (24 ticks/quarter)
      b2 >= 0x80  compact note: track = b1 & 7, velocity = b1 & 0xF8,
                  note = b2 & 0x7F, length = b3 ticks
      b2 <  0x80  plain MIDI message: status b1 (channel = track), data b2 b3
                  (note on/off, control change, program change, pitch bend)
                  CC 7 is an attenuation: 0 = full volume, 127 = silent.

Track 0 holds the drums, track 1 the bass, tracks 2-6 chords/melody and
track 7 the layered second voice of a dual-voice part (it doubles the notes
of another track; its controllers are stored on channel 5).
"""

import argparse
import os
import re
import struct
import sys

RAM_OFFSET = 0x1301
SEQ_START = 0x5F00
BLOCK = 0x80
DIR_OFFSET = 0x4546
# Each start-pointer entry holds 4 addresses (bytes +0..+3).  For a user
# style they are its four patterns, as played by the keyboard's buttons.
SECTION_POS = {'fill': 0, 'ending': 1, 'main': 2, 'variation': 3}
STYLE_DIR = 0x4666
PTR_HI = 0x4A00
PTR_LO = 0x4B00
SOUND_NAMES = 0x0C

PPQ = 96          # output resolution
WS_PPQ = 24       # keyboard resolution
SCALE = PPQ // WS_PPQ
DRUM_CHANNEL = 9

# Factory sound names -> General MIDI program (0-based).
GM_BY_NAME = {
    'GRAND P': 0, 'PIANO': 1, 'RHODX': 4, 'FMPNO': 5, 'VIBES': 11, 'MARIMBA': 12,
    'CLAVI': 7, 'HARPSI': 6, 'GUITAR': 24, 'JAZZGTR': 26, 'LEADGTR': 29,
    'FUNKGTR': 28, 'A.BASS': 32, 'E.BASS': 33, 'FLANGED': 35, 'SLAP': 36,
    'BRASS': 61, 'T.SAX': 66, 'S.SAX': 64, 'TROMB.': 57, 'TRUMPET': 56,
    'FL.HORN': 56, 'FLUTE': 73, 'OBOE': 68, 'ORGAN 1': 16, 'ORGAN 2': 17,
    'ORGAN 3': 18, 'PLECTRA': 25, 'CHOIR': 52, 'STRINGS': 48, 'BASS.PK': 34,
    'GRANDMF': 0, 'GRANDFF': 0, 'RHODXFF': 4, 'FMPNOMF': 5, 'FMPNOFF': 5,
    'GTR.FK': 28, 'BRASSFF': 61, 'HARP': 46, 'FUNKFF': 28, 'STRINGF': 48,
    'FUNKCLA': 7, 'BRASSSL': 62, 'SLOWSAW': 90, 'SYNTH 2': 81, 'ORGAN 6': 16,
    'TUBES': 14, 'ACCORD': 21, 'BANJO': 105, 'BELLS': 9, 'SYNTH 1': 80,
    'CLARIN': 71, 'ORGAN 4': 16, 'HARMO': 22, 'HORNS': 60, 'MUTED': 59,
    'PULSE': 80, 'SAWTH': 81, 'SINUS': 80, 'VIOLIN': 40, 'HAWAII': 25,
    'SYNTH 3': 81, 'ORGAN 5': 17, 'CELLO': 42, 'HONKY': 3, 'PICKRHD': 4,
    'FMSYNTH': 88, 'SINVIBE': 11, 'WOWCLAV': 7, 'ROBOT': 85, 'SINGUIT': 24,
    'JAZZYGT': 26, 'GUITEPN': 4, 'DOUBLEB': 32, 'SINBASS': 38, 'SINVOX': 54,
    'PICK': 34, 'SINBRAS': 62, 'SINSAX': 65, 'HARDSAX': 66, 'TRBORCH': 57,
    'TRUMP2': 56, 'DETHORN': 60, 'FLUTE2': 73, 'FUNVIBE': 11, 'ORGAN 8': 16,
    'ORGAN 9': 17, 'ORGAN10': 18, 'PLECTR2': 25, 'PKVOICE': 54, 'ATKSTRG': 49,
    'PLUCK': 45, 'SIN_MUT': 59, 'REVPN': 0, 'STRANGE': 99, 'FMPICK': 5,
    'HMPIANO': 1, 'ATTKBRS': 61, 'SINHARP': 46, 'CLAVBRS': 7, 'CLAVORG': 7,
    'CLAVPUL': 7, 'HAR_ACC': 21, 'HAR_SIN': 22, 'MUT_ORG': 16, 'PUL_ORG': 16,
    'SAWPUL': 81, 'SYNTHPN': 2, 'BANJO2': 105, 'SINBELL': 14, 'CLUSTER': 99,
    'SINCLAR': 71, 'ORGAN 7': 17, 'SOFTHOR': 60, 'SOFTPUL': 80, 'SAWTH1': 81,
    'SINUS2': 80, 'VIOL2': 40, 'SIN_HOR': 60, 'SINPUL': 80,
}

# Fallback for user-renamed sounds: first matching keyword wins.
GM_KEYWORDS = [
    ('DRUM', None), ('BASS', 33), ('PIAN', 0), ('PNO', 0), ('GRAND', 0),
    ('RHOD', 4), ('ORG', 16), ('STR', 48), ('VIOL', 40), ('CELL', 42),
    ('CHOI', 52), ('VOX', 54), ('VOIC', 54), ('BRAS', 61), ('SAX', 65),
    ('TRUMP', 56), ('TROM', 57), ('HORN', 60), ('FLUT', 73), ('CLAR', 71),
    ('OBOE', 68), ('GT', 24), ('GUIT', 24), ('HARP', 46), ('ACC', 21),
    ('HARM', 22), ('BANJ', 105), ('CLAV', 7), ('VIB', 11), ('BELL', 14),
    ('SPACE', 88), ('SYN', 80), ('SAW', 81), ('SIN', 80), ('PUL', 80),
    ('HAMMOND', 16), ('HAWA', 25),
]

# A user-renamed sound whose name means nothing is matched to the most
# similar named sound in the same dump, if at most this many of its 24
# parameter bytes differ.
MAX_SOUND_DIFF = 8

# Programs used when a song does not select a sound for a track.
DEFAULT_PROGRAMS = {1: 33, 2: 0, 3: 48, 4: 0, 5: 0, 6: 0, 7: 48}
DEFAULT_VOLUME = 100

# Timbre of a voice: each WS sound record holds a timbre number (6 bits,
# 0-63) at name+0x0f, an index into this fixed list of 64 factory timbres.
# Unlike the sound name it survives any renaming of the sound (and it is
# present in every voice)
TIMBRE_LIST = [
    'ACCORD', 'BANJO', 'BASS.ac', 'BASS.el', 'BASS.fl', 'BASS.pk',
    'BASS.sl', 'BELLS', 'BRASSff', 'BRASSpp', 'CLA_BRS', 'CLA_ORG',
    'CLA_PUL', 'CLARIN', 'CLAVI', 'CLUSTER', 'CHOIR', 'FLUGELH', 'FLUTE',
    'FMPNOff', 'FMPNOmf', 'FMPNOpp', 'GRANDff', 'GRANDmf', 'GRANDpp',
    'GTR.ac', 'GTR.fk', 'GTR.jz', 'GTR.ld', 'GTR.pk', 'HAR_ACC',
    'HAR_SIN', 'HARMO', 'HORNS', 'HARP', 'HARPSI', 'MARIMBA', 'MUT_HOR',
    'MUTED', 'OBOE', 'ORG. 1', 'ORG. 2', 'ORG. 3', 'ORG. 4', 'ORG. 5',
    'PIANOff', 'PLECTRA', 'PUL_ORG', 'PULSE', 'RHODXff', 'RHODXpp',
    'SAW_PUL', 'SAWTH', 'SAX.sp', 'SAX.tn', 'SIN_HOR', 'SIN_PUL',
    'SIN_MUT', 'SINUS', 'STRINGS', 'TROMB.', 'TRUMPET', 'VIBES', 'VIOLIN',
]

# Timbre -> General MIDI program (0-based, like GM_BY_NAME above).  The
# keyboard's timbres follow the GM families; the suffixes pick variants:
# ff/mf/pp = fortissimo/mezzo/fortepiano dynamics, .ac/.fk/.jz/.ld/.pk =
# guitar picking styles, .sp/.tn = soprano/tenor sax, ORG. N / FMPNO* /
# *PUL* / *SAW* / *SIN* = organ / FM / pulse / saw / sine variants.
GM_BY_TIMBRE = [
    21, 105,      # ACCORD, BANJO
    33, 33, 35, 34, 36,   # BASS.el/ac/pk/fl/sl: e & acoustic bass, flanged, pick, slap
    9, 61, 61,    # BELLS, BRASSff, BRASSpp
    7, 16, 80, 71, 7, 99, # CLA_BRS, CLA_ORG, CLA_PUL, CLARIN, CLAVI, CLUSTER
    52, 42, 73,    # CHOIR, FLUGELH, FLUTE
    88, 88, 88,    # FMPNOff/mf/pp
    0, 0, 0,       # GRANDff/mf/pp
    24, 28, 26, 29, 34,   # GTR.ac/fk/jz/ld/pk
    21, 22, 22,    # HAR_ACC, HAR_SIN, HARMO
    60, 46, 6,      # HORNS, HARP, HARPSI
    12, 60, 59, 68,         # MARIMBA, MUT_HOR, MUTED, OBOE
    16, 17, 18, 17, 18,     # ORG. 1-5
    0, 25, 80, 80,           # PIANOff, PLECTRA, PUL_ORG, PULSE
    4, 4,                    # RHODXff, RHODXpp
    81, 81, 65, 66,           # SAW_PUL, SAWTH, SAX.sp, SAX.tn
    60, 80, 59, 80,           # SIN_HOR, SIN_PUL, SIN_MUT, SINUS
    48, 57, 56, 11, 40,       # STRINGS, TROMB., TRUMPET, VIBES, VIOLIN
]

# Drum kit map, file offset 0x120C: 88 entries of 4 bytes, one per key
# (MIDI notes 21..108).  Byte 1 is the drum sample the key plays.  The
# factory kit plays sample n-36 on key n (36..106); many files use their
# own map, e.g. a General MIDI style layout.
DRUM_KIT = 0x120C
DRUM_KIT_LOW = 21
DRUM_KIT_KEYS = 88

# General MIDI drum note for each of the 71 drum samples.  Derived from
# where disk authors placed each sample in their GM-style kit maps (31
# distinct custom kits, incl. GEM's own "R_DRUM" Roland/GM setup) and, for
# samples never placed on a GM key, from where they fall in the bar.
SAMPLE_GM = [
    35, 40, 38, 40, 48, 45, 69, 41,   # 00 kick 2, snare 2, snare, e.snare, toms, cabasa, floor tom
    54, 43, 56, 37, 75, 76, 37, 39,   # 08 tambourine, floor tom, cowbell, side stick, claves, wood block, rim, clap
    50, 47, 42, 43, 44, 70, 46, 39,   # 10 toms, closed hh, floor tom, pedal hh, shaker, open hh, clap
    36, 51, 38, 53, 48, 45, 55, 41,   # 18 kick, ride, snare, ride bell, toms, splash, floor tom
    49, 73, 52, 74, 60, 61, 63, 64,   # 20 crash, guiro, china, guiro, bongos, congas
    76, 74, 79, 65, 66, 68, 80, 71,   # 28 wood block, guiro, cuica, timbales, agogo, triangle, whistle
    69, 70, 38, 46, 50, 48, 70, 45,   # 30 cabasa, maracas, snare 3, open hh 2, toms, maracas, tom
    46, 69, 69, 37, 40, 54, 77, 40,   # 38 open hh 3, shakers, rims, tambourine 2, low wood block, snare 4
    42, 75, 62, 78, 67, 81, 70,       # 40 closed hh 2, claves, conga, cuica, agogo, triangle, shaker
]
TRACK_NAMES = ['Drums', 'Bass', 'Track 3', 'Track 4', 'Track 5', 'Track 6',
               'Track 7', 'Layer']


# --------------------------------------------------------------------------
# Dump parsing

class Dump:
    def __init__(self, data):
        self.d = data
        self.timbre_list = None   # cached sound_timbres() list
        self.kinds = None         # resolved name per voice, set by Source

    def rd(self, addr, n=4):
        f = addr - RAM_OFFSET
        if f < SEQ_START - RAM_OFFSET or f + n > len(self.d):
            return None
        return self.d[f:f + n]

    def drum_notes(self):
        """Keyboard drum note -> General MIDI drum note, through this dump's kit."""
        out = {}
        for i in range(DRUM_KIT_KEYS):
            sample = self.d[DRUM_KIT + 4 * i + 1]
            if sample < len(SAMPLE_GM):
                out[DRUM_KIT_LOW + i] = SAMPLE_GM[sample]
        return out

    def sound_params(self):
        return [self.d[SOUND_NAMES + 32 * k + 8:SOUND_NAMES + 32 * k + 32]
                for k in range(128)]

    def sound_names(self):
        out = []
        for k in range(128):
            raw = self.d[SOUND_NAMES + 32 * k:SOUND_NAMES + 32 * k + 8]
            out.append(raw.decode('latin-1').replace('\xa0', ' ').strip())
        return out

    def sound_timbres(self):
        """Timbre number of each voice: byte +0x0f of its record, masked
        to its 6 bits. The GM table then maps it like a timbre would."""
        if self.timbre_list is None:
            self.timbre_list = [self.d[SOUND_NAMES + 32 * k + 0x0f] & 0x3F
                                for k in range(128)]
        return self.timbre_list

    def song_slots(self):
        """Yield (slot, name, tempo, mask, start_addr) for used slots."""
        for s in range(32):
            e = self.d[DIR_OFFSET + 9 * s:DIR_OFFSET + 9 * s + 9]
            j = 2 * s + 1
            ptr = (self.d[PTR_HI + 4 * j + 2] << 8) | self.d[PTR_LO + 4 * j + 2]
            if not ptr:
                continue
            name = e[2:9].decode('latin-1').replace('\xa0', ' ').strip()
            yield s, name, e[1], e[0], ptr

    def style_slots(self):
        """Yield (slot, name, tempo, mask, start_addr) for used style slots."""
        for k in range(32):
            e = self.d[STYLE_DIR + 9 * k:STYLE_DIR + 9 * k + 9]
            j = 2 * k
            ptr = (self.d[PTR_HI + 4 * j + 2] << 8) | self.d[PTR_LO + 4 * j + 2]
            if not ptr:
                continue
            name = e[2:9].decode('latin-1').replace('\xa0', ' ').strip()
            yield k, name, e[1], e[0], ptr

    def style_sections(self, slot):
        """Start addresses of a user style's patterns: {section: address}."""
        j = 2 * slot
        out = {}
        for section, pos in SECTION_POS.items():
            ptr = (self.d[PTR_HI + 4 * j + pos] << 8) | self.d[PTR_LO + 4 * j + pos]
            if ptr:
                out[section] = ptr
        return out

    def records(self, start):
        """Yield event records in playback order, following block links
        and F3 jumps.  Stops at an end-of-song marker or on a loop."""
        a = start
        seen = set()
        while a not in seen:
            seen.add(a)
            blk = a - ((a - SEQ_START) % BLOCK)
            if a == blk:                  # skip block header
                a += 4
                continue
            r = self.rd(a)
            if r is None:
                return
            yield a, r
            if r[0] == 0xF1 or r == b'\xf2\xaa\xaa\xaa':
                return
            if r[0] == 0xF3:
                a = (r[1] << 8) | r[2]
                continue
            a += 4
            if (a - SEQ_START) % BLOCK == 0:
                h = self.rd(blk)
                if h is None or h[0] in (0x00, 0xFF):
                    return
                a = (h[0] << 8) | h[1]

    def block_meter(self, addr):
        blk = addr - ((addr - SEQ_START) % BLOCK)
        h = self.rd(blk)
        return (h[2], h[3]) if h else (0, 0)


def parse_song(dump, start):
    """Return (bars, meter): bars is a list of event-record lists."""
    bars = None
    for addr, r in dump.records(start):
        if r[0] in (0xF1, 0xF3):
            continue
        if r[0] == 0xF2:
            if bars is None:
                bars = []
            bars.append([])
            continue
        if bars is not None:
            bars[-1].append(r)
    if not bars:
        return [], (96, 24)
    bars.pop()  # the last bar line only marks the end of the song

    bar_ticks, beat = dump.block_meter(start)
    maxt = [max((r[0] for r in b), default=-1) for b in bars]
    if not bar_ticks or any(t >= bar_ticks for t in maxt):
        # Header meter missing or contradicted by the data: use the
        # shortest common bar length that holds (almost) every bar.
        ordered = sorted(maxt)
        top = ordered[int(len(ordered) * 0.98)] if ordered else 0
        bar_ticks = next(L for L in (48, 72, 96, 120, 144, 168, 192, 240)
                         if L > top or L == 240)
        beat = 24
    if beat not in (12, 24):  # quarter or eighth note beats only
        beat = 24
    return bars, (bar_ticks, beat)


# --------------------------------------------------------------------------
# MIDI writing

def vlq(n):
    out = [n & 0x7F]
    n >>= 7
    while n:
        out.append(0x80 | (n & 0x7F))
        n >>= 7
    return bytes(reversed(out))


def mtrk(events, end=0):
    """events: list of (abs_tick, order, bytes)."""
    events.sort(key=lambda e: (e[0], e[1]))
    body = bytearray()
    now = 0
    for t, _, msg in events:
        body += vlq(t - now) + msg
        now = t
    body += vlq(max(0, end - now)) + b'\xff\x2f\x00'
    return b'MTrk' + struct.pack('>I', len(body)) + bytes(body)


def meta(kind, payload):
    return bytes([0xFF, kind]) + vlq(len(payload)) + payload


def gm_program(name):
    key = name.upper().strip()
    if key in GM_BY_NAME:
        return GM_BY_NAME[key]
    for kw, prog in GM_KEYWORDS:
        if kw in key:
            return prog
    return 0


def voice_program(voice, dump):
    """General MIDI program of a sound slot: the fixed name-based mapping
    first, and the voice's timbre field as fallback (renamed or otherwise
    unrecognised sounds)."""
    name = dump.kinds[voice] if voice < len(dump.kinds) else ''
    if known_sound(name):
        return gm_program(name)
    if dump.timbre_list is not None:
        return GM_BY_TIMBRE[dump.timbre_list[voice]]
    return 0


def is_drum_voice(voice, dump):
    """True when a sound slot plays the drum kit: the DRUMS voice always
    does (the factory DRUMS slot); any other voice whose timbre or name
    says drums."""
    if voice == 31:
        return True
    name = dump.kinds[voice] if voice < len(dump.kinds) else ''
    return 'DRUM' in name.upper()


def known_sound(name):
    key = name.upper().strip()
    return bool(key) and (key in GM_BY_NAME or any(kw in key for kw, _ in GM_KEYWORDS))


def resolve_sounds(names, params):
    """Names to map to GM instruments: unrecognised names (users often
    renamed sounds into notes to themselves) are replaced by the name of
    the most similar recognised sound of the same dump."""
    out = list(names)
    for k, name in enumerate(names):
        if not name or known_sound(name):
            continue
        diff, j = min((sum(a != b for a, b in zip(params[k], params[j])), j)
                      for j in range(len(names)) if j != k and known_sound(names[j]))
        if diff <= MAX_SOUND_DIFF:
            out[k] = names[j]
    return out


class Song:
    """Collects the converted events of one or more song slots."""

    def __init__(self, sounds, kinds, timbres, tempo_scale, drum_map, dump):
        self.sounds = sounds   # names as stored, for the MIDI text
        self.kinds = kinds     # names used to pick the GM instrument
        self.timbres = timbres  # timbre number per voice, or None
        self.dump = dump
        self.tempo_scale = tempo_scale
        self.drum_map = drum_map
        self.conductor = []
        self.tracks = {t: [] for t in range(8)}
        self.used = set()
        self.drum = {0}
        self.first_prog = {}
        self.now = 0

    def add(self, name, tempo, bars, meter, setup=None):
        bar_ticks, beat = meter
        start = self.now
        for trk, sound in (setup or {}).items():
            self.first_prog.setdefault(trk, sound)
            self.tracks[trk].append((start, 1, ('prog', sound)))
        bpm = max(1, tempo) * self.tempo_scale
        self.conductor.append((start, 0, meta(0x51, struct.pack('>I', int(60_000_000 / bpm))[1:])))
        denom = 8 if beat == 12 else 4
        num = max(1, bar_ticks // (beat if denom == 8 else 24))
        self.conductor.append((start, 1, meta(0x58, bytes([num, 3 if denom == 8 else 2, 24, 8]))))
        if name:
            self.conductor.append((start, 2, meta(0x06, name.encode('latin-1', 'replace'))))

        # Track 7 is the layered second voice of a dual-voice part; when
        # track 5 plays no notes, its controller messages belong to track 7.
        has_notes = {r[1] & 7 for b in bars for r in b if r[2] & 0x80}
        has_notes |= {r[1] & 7 for b in bars for r in b
                      if not r[2] & 0x80 and (r[1] & 0xF0) == 0x90}
        layer_cc = 7 in has_notes and 5 not in has_notes

        # Each part starts at the default level, so a fade in one part
        # does not carry over into the next.
        for trk in range(8):
            self.tracks[trk].append((start, 1, [0xB0, 7, DEFAULT_VOLUME]))

        hanging = {}
        for i, bar in enumerate(bars):
            t0 = start + i * bar_ticks * SCALE
            for r in bar:
                t = t0 + r[0] * SCALE
                s, d1, d2 = r[1], r[2], r[3]
                if d1 & 0x80:                       # compact note
                    trk = s & 7
                    vel = min(127, ((s >> 3) << 2) | 3)
                    note = d1 & 0x7F
                    length = max(1, d2) * SCALE
                    self._note(trk, t, note, vel, length)
                elif s >= 0x80:                     # plain MIDI message
                    trk = s & 7
                    kind = s & 0xF0
                    if trk == 5 and layer_cc and kind not in (0x80, 0x90):
                        trk = 7
                    self.used.add(trk)
                    key = (trk, d1)
                    if kind == 0x90 and d2:
                        if key in hanging:
                            self.tracks[trk].append((t, 0, [0x80, d1, 0x40]))
                        hanging[key] = t
                        self.tracks[trk].append((t, 2, [0x90, d1, d2]))
                    elif kind in (0x80, 0x90):
                        if key in hanging:
                            del hanging[key]
                            self.tracks[trk].append((t, 0, [0x80, d1, 0x40]))
                    elif kind == 0xC0:
                        self.first_prog.setdefault(trk, d1)
                        self.tracks[trk].append((t, 1, ('prog', d1)))
                    elif kind == 0xB0 and d1 == 7:   # attenuation -> volume
                        self.tracks[trk].append((t, 1, [kind, 7, 127 - d2]))
                    elif kind in (0xB0, 0xE0, 0xA0):
                        self.tracks[trk].append((t, 1, [kind, d1, d2]))
                    elif kind == 0xD0:
                        self.tracks[trk].append((t, 1, [kind, d1]))
        end = start + len(bars) * bar_ticks * SCALE
        for (trk, note) in hanging:
            self.tracks[trk].append((end, 0, [0x80, note, 0x40]))
        self.now = end

    def _note(self, trk, t, note, vel, length):
        self.used.add(trk)
        self.tracks[trk].append((t, 2, [0x90, note, vel]))
        self.tracks[trk].append((t + length, 0, [0x80, note, 0x40]))

    def write(self, path):
        for trk, prog in self.first_prog.items():
            if prog < len(self.kinds) and is_drum_voice(prog, self.dump):
                self.drum.add(trk)
            elif trk == 0:
                self.drum.discard(0)
        chunks = [mtrk(self.conductor, self.now)]
        for trk in sorted(self.used):
            ch = DRUM_CHANNEL if trk in self.drum else trk
            ev = [(0, 0, meta(0x03, TRACK_NAMES[trk].encode()))]
            if trk not in self.drum and trk not in self.first_prog:
                ev.append((0, 1, bytes([0xC0 | ch, DEFAULT_PROGRAMS.get(trk, 0)])))
            for t, order, msg in self.tracks[trk]:
                if isinstance(msg, tuple):          # keyboard program change
                    prog = msg[1]
                    name = self.sounds[prog] if prog < len(self.sounds) else ''
                    if is_drum_voice(prog, self.dump):
                        # A drum kit on a melodic channel has no GM program.
                        continue
                    ev.append((t, order, bytes([0xC0 | ch, voice_program(prog, self.dump)])))
                    if name:
                        ev.append((t, order, meta(0x04, name.encode('latin-1', 'replace'))))
                else:
                    if ch == DRUM_CHANNEL and msg[0] in (0x80, 0x90):
                        msg = [msg[0], self.drum_map.get(msg[1], msg[1])] + msg[2:]
                    ev.append((t, order, bytes([msg[0] | ch] + msg[1:])))
            chunks.append(mtrk(ev))
        hdr = b'MThd' + struct.pack('>IHHH', 6, 1, len(chunks), PPQ)
        with open(path, 'wb') as f:
            f.write(hdr + b''.join(chunks))


# --------------------------------------------------------------------------

CHAIN = 0x48FE
CHAIN_ENTRIES = 128


def song_chains(d):
    """Chains of song slots, repeats expanded."""
    chains = []
    for i in range(CHAIN_ENTRIES):
        count, slot = d[CHAIN + 2 * i], d[CHAIN + 2 * i + 1] - 0x20
        if count == 0:
            chains.append([slot])
        elif chains:
            chains[-1] += [slot] * count
    return chains


def chain_order(d, slots):
    """Play order of the song slots from the song chains, or None."""
    for chain in song_chains(d):
        if set(slots) <= set(chain):
            return list(dict.fromkeys(s for s in chain if s in slots))
    return None


def safe(name):
    return re.sub(r'[^A-Za-z0-9_\-]+', '_', name).strip('_') or 'song'


SEQ_SIZE = 43007
SEQ_OFFSET = 0x4400
VCE_HEADER = 6


SETUP_ALL = 0x13CB
SETUP_GLO = 0x5F
SETUP_SIZE = 96
SONG_SETUPS = 32
STYLE_SETUPS = 64
PART_RECORDS = 9
PART_SIZE = 13


def sibling(folder, ext):
    """Contents of the first file with extension ext in folder, or None."""
    for fn in sorted(os.listdir(folder)):
        if fn.upper().endswith(ext):
            with open(os.path.join(folder, fn), 'rb') as f:
                return f.read()
    return None


def setup_sounds(setups, base, index, sounds, dump):
    """Sounds of setup number index, for tracks 1-4: {track: sound}.

    The drum part and drum sounds on other parts are left out, as are
    unnamed (unused) sounds: some files keep stale setups there."""
    if setups is None:
        return {}
    o = base + SETUP_SIZE * index + PART_RECORDS
    out = {}
    for trk in range(1, 5):
        sound = setups[o + PART_SIZE * trk + 1]
        name = sounds[sound] if sound < len(sounds) else ''
        if name and not is_drum_voice(sound, dump):
            out[trk] = sound
    return out


def vce_sounds(folder):
    """Dump holding the sounds of a .VCE file next to a .SEQ file, if any."""
    d = sibling(folder, '.VCE')
    if d is None:
        return None
    # Lay the voices out as in a .ALL file so Dump can read them.
    return Dump(bytes(SOUND_NAMES) + d[VCE_HEADER:])


class Source:
    """A dump file with everything the conversion needs from it."""

    def __init__(self, path, drum_map):
        with open(path, 'rb') as f:
            data = f.read()
        self.base = os.path.splitext(os.path.basename(path))[0]
        if len(data) == SEQ_SIZE:
            folder = os.path.dirname(path) or '.'
            self.dump = Dump(bytes(SEQ_OFFSET) + data)
            voices = vce_sounds(folder)
            kit = {n: SAMPLE_GM[n - 36] for n in range(36, 36 + len(SAMPLE_GM))}
            self.setups, self.setup_base = sibling(folder, '.GLO'), SETUP_GLO
            self.base += '_SEQ'
        else:
            self.dump = Dump(data)
            voices = self.dump
            kit = self.dump.drum_notes()
            self.setups, self.setup_base = data, SETUP_ALL
        self.drum_map = {} if drum_map is None else {**kit, **drum_map}
        self.timbres = None
        if voices is None:
            self.sounds = self.kinds = [''] * 128
        else:
            self.timbres = voices.sound_timbres()
            self.sounds = voices.sound_names()
            self.kinds = resolve_sounds(self.sounds, voices.sound_params())
            voices.kinds = self.kinds

    def setup(self, index):
        return setup_sounds(self.setups, self.setup_base, index, self.kinds,
                            self.dump)

    def song(self, tempo_scale):
        return Song(self.sounds, self.kinds, self.timbres, tempo_scale,
                    self.drum_map, self.dump)


def convert(path, outdir, split, tempo_scale, drum_map, verbose):
    src = Source(path, drum_map)
    dump, kinds, base = src.dump, src.kinds, src.base
    parts = []
    for slot, name, tempo, mask, start in dump.song_slots():
        bars, meter = parse_song(dump, start)
        notes = sum(1 for b in bars for r in b if r[2] & 0x80 or (r[1] & 0xF0) == 0x90)
        if not notes:
            continue
        setup = src.setup(SONG_SETUPS + slot)
        parts.append((slot, name, tempo, bars, meter, setup))
        if verbose:
            print(f'  slot {slot + 1:2d} "{name}": {len(bars)} bars, '
                  f'{meter[0] // meter[1]}/{8 if meter[1] == 12 else 4}, '
                  f'tempo {tempo * tempo_scale}, {notes} notes, '
                  f'sounds {[kinds[setup[t]] for t in sorted(setup)]}')
    if not parts:
        print(f'{path}: no songs found')
        return []
    order = chain_order(dump.d, [p[0] for p in parts])
    if order:
        parts.sort(key=lambda p: order.index(p[0]))
    written = []
    if split:
        for slot, name, tempo, bars, meter, setup in parts:
            song = src.song(tempo_scale)
            song.add(name, tempo, bars, meter, setup)
            out = os.path.join(outdir, f'{base}_{slot + 1:02d}_{safe(name)}.mid')
            song.write(out)
            written.append(out)
    else:
        song = src.song(tempo_scale)
        for slot, name, tempo, bars, meter, setup in parts:
            song.add(f'{slot + 1}: {name}', tempo, bars, meter, setup)
        out = os.path.join(outdir, f'{base}.mid')
        song.write(out)
        written.append(out)
    bars = sum(len(p[3]) for p in parts)
    print(f'{path}: {len(parts)} part(s), {bars} bars -> '
          + ', '.join(os.path.basename(w) for w in written))
    return written


# --------------------------------------------------------------------------
# Styles and chords

NOTE_PC = {'C': 0, 'D': 2, 'E': 4, 'F': 5, 'G': 7, 'A': 9, 'B': 11}

# How a major pattern's pitch classes change for each chord type (pattern
# pitch class -> chord pitch class), relative to the pattern's root.
CHORD_TYPES = {
    '': {},
    'm': {4: 3},
    '7': {9: 10, 11: 10},
    'm7': {4: 3, 9: 10, 11: 10},
    'maj7': {9: 11},
    '6': {},
    'm6': {4: 3},
    'dim': {4: 3, 7: 6},
    'dim7': {4: 3, 7: 6, 10: 9, 11: 9},
    'aug': {7: 8},
    '+': {7: 8},
    'sus4': {4: 5},
    '7sus4': {4: 5, 9: 10, 11: 10},
}
CHORD_RE = re.compile(r'([A-G])([#b]?)(maj7|7sus4|sus4|dim7|dim|aug|m7|m6|m|7|6|\+)?'
                      r'(?:/([A-G])([#b]?))?$')


def pitch_class(letter, accidental):
    return (NOTE_PC[letter] + {'#': 1, 'b': -1}.get(accidental, 0)) % 12


def nearest_shift(interval):
    """Transposition by interval semitones, kept within -5..+6."""
    interval %= 12
    return interval - 12 if interval > 6 else interval


def parse_chord(text):
    """Chord name -> (root pitch class, chord type mapping, bass pitch class)."""
    m = CHORD_RE.match(text)
    if not m:
        raise ValueError(f'unknown chord "{text}"')
    root = pitch_class(m.group(1), m.group(2))
    bass = pitch_class(m.group(4), m.group(5)) if m.group(4) else root
    return root, CHORD_TYPES[m.group(3) or ''], bass


SECTION_WORDS = {
    'intro': 'intro', 'fill': 'fill', 'main': 'main', 'a': 'main',
    'var': 'variation', 'variation': 'variation', 'b': 'variation',
    'end': 'ending', 'ending': 'ending',
}


def parse_chords(text):
    """Chord sequence -> list of ('bar', [chords]) and ('section', name).

    Bars are separated by spaces or "|"; "C,G" splits a bar evenly, "C*4"
    repeats a bar, "%" repeats the previous bar.  [Intro], [Fill], [Main],
    [Var] and [End] switch the style section, like the keyboard buttons."""
    items = []
    last = None
    for token in re.split(r'[\s|]+', text.strip()):
        if not token:
            continue
        m = re.fullmatch(r'\[(\w+)\]', token)
        if m:
            word = m.group(1).lower()
            if word not in SECTION_WORDS:
                raise ValueError(f'unknown section "{token}" '
                                 '(use [Intro], [Fill], [Main], [Var] or [End])')
            items.append(('section', SECTION_WORDS[word]))
            continue
        token, _, times = token.partition('*')
        if token == '%':
            if last is None:
                raise ValueError('"%" needs a previous bar')
            bar = last
        else:
            bar = [parse_chord(c) for c in token.split(',')]
        last = bar
        items += [('bar', bar)] * (int(times) if times else 1)
    return items


def follow_chord(note, chord, track, ref):
    """Move a note of a pattern written over major chord ref to chord."""
    root, mapping, bass = chord
    rel = (note - ref) % 12
    note += mapping.get(rel, rel) - rel
    note += nearest_shift((bass if track == 1 else root) - ref)
    return max(0, min(127, note))


def transpose_bar(bar, bar_ticks, bar_chords, ref, held):
    """Move the non-drum notes of one pattern bar (written over major chord
    ref) to the chords of this bar.  held tracks notes still sounding."""
    if not bar_chords:
        return list(bar)
    out = []
    for t, s, d1, d2 in bar:
        chord = bar_chords[min(t * len(bar_chords) // bar_ticks, len(bar_chords) - 1)]
        if d1 & 0x80 and s & 7:                                 # compact note
            d1 = 0x80 | follow_chord(d1 & 0x7F, chord, s & 7, ref)
        elif not d1 & 0x80 and s & 0xE0 == 0x80 and s & 7:     # note on/off
            key = (s & 7, d1)
            if s & 0xF0 == 0x90 and d2:
                held[key] = follow_chord(d1, chord, s & 7, ref)
                d1 = held[key]
            else:
                d1 = held.pop(key, follow_chord(d1, chord, s & 7, ref))
        out.append(bytes([t, s, d1, d2]))
    return out


SECTION_LABELS = {'intro': 'Intro', 'fill': 'Fill', 'main': 'Main',
                  'variation': 'Variation', 'ending': 'Ending'}


def arrange(patterns, items):
    """Play a style like the keyboard: loop Main (or Variation), insert
    Intro / Fill / Ending once when asked, and stop after the Ending.

    patterns: {section: [bars]}; items: from parse_chords().
    Returns [(section, pattern bar index, chords, marker or None)]."""
    out = []
    state = {'loop': 'main', 'pos': 0, 'shot': None, 'shot_pos': 0,
             'marker': 'Main', 'stop': False}
    warned = set()

    def available(section):
        pattern = 'ending' if section == 'intro' else section
        if patterns.get(pattern):
            return True
        if section not in warned:
            warned.add(section)
            print(f'  note: this style has no {SECTION_LABELS[section]} pattern')
        return False

    def emit(chords):
        marker, state['marker'] = state['marker'], None
        if state['shot']:
            section = state['shot']
            pattern = 'ending' if section == 'intro' else section
            out.append((pattern, state['shot_pos'], chords, marker))
            state['shot_pos'] += 1
            if state['shot_pos'] >= len(patterns[pattern]):
                state.update(shot=None, pos=0, stop=section == 'ending',
                             marker=SECTION_LABELS[state['loop']])
        else:
            bars = patterns[state['loop']]
            out.append((state['loop'], state['pos'] % len(bars), chords, marker))
            state['pos'] += 1

    last = None
    for kind, value in items:
        if state['stop']:
            break
        if kind == 'section':
            if not available(value):
                continue
            if value in ('main', 'variation'):
                state.update(loop=value, pos=0)
                if not state['shot']:
                    state['marker'] = SECTION_LABELS[value]
            else:
                state.update(shot=value, shot_pos=0, marker=SECTION_LABELS[value])
            continue
        last = value
        emit(value)
    while state['shot'] and not state['stop']:   # let Intro/Fill/Ending finish
        emit(last)
    return out


def list_styles(path, tempo_scale):
    src = Source(path, {})
    print(f'{path}:')
    for slot, name, tempo, mask, start in src.dump.style_slots():
        bars, (bar_ticks, beat) = parse_song(src.dump, start)
        setup = src.setup(STYLE_SETUPS + slot)
        sections = {sec: len(parse_song(src.dump, ptr)[0])
                    for sec, ptr in src.dump.style_sections(slot).items()}
        print(f'  style {slot + 1:2d} "{name}": {len(bars)} bars, '
              + ('drums only, ' if drums_only(bars) else '')
              + f'{bar_ticks // beat}/{8 if beat == 12 else 4}, tempo {tempo * tempo_scale:g}, '
              f'sounds {[src.kinds[setup[t]] for t in sorted(setup)]}')
        print('      sections: ' + ', '.join(
            f'{"Intro/Ending" if sec == "ending" else SECTION_LABELS[sec]} '
            f'{n} bar{"s" if n != 1 else ""}'
            for sec in ('main', 'variation', 'fill', 'ending')
            for n in [sections.get(sec, 0)] if n))


def drums_only(pattern):
    """True if a style pattern plays nothing but drums (track 0), like the
    factory user styles most dumps still carry."""
    return not any((r[2] & 0x80 or r[1] & 0xE0 == 0x80) and r[1] & 7
                   for bar in pattern for r in bar)


def convert_styles(path, outdir, which, chords, bpm, tempo_scale, drum_map,
                   with_drums_only=False):
    """Write one MIDI per selected style slot (1-based numbers in which, or
    all).  With a chord sequence the style is played over it; without, the
    file holds the style's sections one after the other (Main, Variation,
    Fill, Ending), unchanged.  Without explicit slot numbers, drums-only
    styles are skipped unless with_drums_only."""
    src = Source(path, drum_map)
    written = []
    skipped = 0
    for slot, name, tempo, mask, start in src.dump.style_slots():
        if which and slot + 1 not in which:
            continue
        main, meter = parse_song(src.dump, start)
        if not main:
            continue
        if not which and not with_drums_only and drums_only(main):
            skipped += 1
            continue
        patterns, refs = {}, {}
        for section, ptr in src.dump.style_sections(slot).items():
            bars, _ = parse_song(src.dump, ptr)
            if bars:
                patterns[section] = bars
                refs[section] = src.dump.rd(ptr + 4)[1] % 12
        if chords:
            items = chords
        else:   # every section once, as stored
            items = []
            for section in ('main', 'variation', 'fill', 'ending'):
                if section in patterns:
                    items += [('section', section)] + [('bar', None)] * len(patterns[section])
        plan = arrange(patterns, items)
        held = {}
        bars = [transpose_bar(patterns[sec][i], meter[0], ch, refs[sec], held)
                for sec, i, ch, _ in plan]
        song = src.song(tempo_scale)
        t0 = song.now
        song.add(name, bpm / tempo_scale if bpm else tempo, bars, meter,
                 src.setup(STYLE_SETUPS + slot))
        for i, (_, _, _, marker) in enumerate(plan):
            if marker:
                song.conductor.append((t0 + i * meter[0] * SCALE, 3,
                                       meta(0x06, marker.encode('latin-1'))))
        out = os.path.join(outdir, f'{src.base}_style{slot + 1:02d}_{safe(name)}.mid')
        song.write(out)
        written.append(out)
    print(f'{path}: {len(written)} style(s)'
          + (f' ({skipped} drums-only skipped)' if skipped else '') + ' -> '
          + (', '.join(os.path.basename(w) for w in written) or 'none'))
    return written


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0],
                                 epilog='See README.md for details.')
    ap.add_argument('files', nargs='+', help='.ALL (or .SEQ) dump files')
    ap.add_argument('-o', '--outdir', default='midi', help='output directory (default: midi)')
    ap.add_argument('--split', action='store_true',
                    help='write one MIDI per song slot instead of joining the slots')
    ap.add_argument('--tempo-scale', type=float, default=2.0,
                    help='BPM = stored tempo value x this factor (default: 2)')
    ap.add_argument('--drum-map', default='',
                    help='override drum notes, e.g. "60=36,62=38" (keyboard note=GM note)')
    ap.add_argument('--raw-drums', action='store_true',
                    help='keep the keyboard drum note numbers unchanged')
    ap.add_argument('--list-styles', action='store_true',
                    help='list the user styles in each file')
    ap.add_argument('--styles', action='store_true',
                    help='convert the user styles instead of the songs (without --chords: '
                         'all sections of each style in a row, as stored)')
    ap.add_argument('--style', default='',
                    help='style numbers to convert, e.g. "1" or "1,17" (implies --styles)')
    ap.add_argument('--chords', default='',
                    help='chord sequence for styles, one bar per chord: "C Am F G7", '
                         '"C,G" splits a bar, "F*2" repeats it, "%%" repeats the last bar; '
                         '[Intro] [Fill] [Main] [Var] [End] switch the style section')
    ap.add_argument('--with-drums-only', action='store_true',
                    help='also convert styles that contain only drums (skipped by '
                         'default; they are mostly the factory styles left in dumps)')
    ap.add_argument('--bpm', type=float, default=0,
                    help='tempo for styles (default: the style\'s own tempo)')
    ap.add_argument('-v', '--verbose', action='store_true')
    args = ap.parse_args()
    drum_map = None if args.raw_drums else {}
    for pair in filter(None, args.drum_map.split(',')):
        src, dst = pair.split('=')
        if drum_map is not None:
            drum_map[int(src)] = int(dst)
    if args.list_styles:
        for path in args.files:
            list_styles(path, args.tempo_scale)
        return
    try:
        chords = parse_chords(args.chords) if args.chords else None
    except ValueError as e:
        ap.error(str(e))
    which = {int(n) for n in args.style.split(',') if n.strip()}
    os.makedirs(args.outdir, exist_ok=True)
    for path in args.files:
        if args.styles or which or chords:
            convert_styles(path, args.outdir, which, chords, args.bpm,
                           args.tempo_scale, drum_map, args.with_drums_only)
        else:
            convert(path, args.outdir, args.split, args.tempo_scale, drum_map, args.verbose)


if __name__ == '__main__':
    main()
