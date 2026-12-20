#!/usr/bin/env python3
"""cube_expect.py [--full] [--neg8]: GB-7t's cube lines, replayed on the host.

An independent integer replay of the cube window's script (BOARD_GFX_WIN=3,
stub/gfx_win_x64.inc): the 14-fraction-bit sine table computed again from math.sin, the
corners turned (yaw about y, then pitch about x, arithmetic shifts), projected
into K (384 x 384, y down), each face visible when clockwise on the screen.
Prints one "gb7: cube frame ..." line a frame, as the image does. Asserts the
guard band: every projected corner inside K's [0, 384) with the probes' 2-pixel
margin. --full: the board script (GB7_SHORT=0); default the -short rows'.
--neg8: GB7_TEST=8 (turned the other way).
"""
import math
import sys

FULL = "--full" in sys.argv
NEG8 = "--neg8" in sys.argv
KW, HALF = 384, 100
SPIN_N, ARC_N = (120, 60) if FULL else (8, 6)
YAW0, TILT, SPIN_STEP, ARC_YAW, ARC_PITCH = 10, 20, 3, 2, 1
QUARTER = [round(16384 * math.sin(2 * math.pi * i / 256)) for i in range(65)]


def sin_q(a):
    return round(16384 * math.sin(2 * math.pi * (a % 256) / 256))


assert all(sin_q(i) == QUARTER[i] for i in range(65))
for a in range(256):  # the quarter wave's symmetry gives the whole table
    assert sin_q(a) == (QUARTER[a] if a <= 64 else QUARTER[128 - a] if a <= 128 else
                        -QUARTER[a - 128] if a <= 192 else -QUARTER[256 - a]), a


def cos_q(a):
    return sin_q(a + 64)


# Faces +x, -x, +y, -y, +z, -z as outward normals; their corners are found,
# not copied: the 4 corners on the face, ordered counter-clockwise about the
# normal (seen from outside).
def corner(i):
    return [HALF if i >> k & 1 else -HALF for k in range(3)]


NORMALS = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def face_corners(n):
    ax = [abs(v) for v in n].index(1)
    pts = [i for i in range(8) if corner(i)[ax] * n[ax] > 0]
    u, v = [k for k in range(3) if k != ax]
    if n[ax] < 0:  # mirrored: keep counter-clockwise about the normal
        u, v = v, u
    if ax == 1:  # right-handed (u, v, n): y's in-plane axes are z, x
        u, v = v, u
    return sorted(pts, key=lambda i: math.atan2(corner(i)[v], corner(i)[u]))


FACES = [face_corners(n) for n in NORMALS]
for n, f in zip(NORMALS, FACES):  # counter-clockwise from outside: (b - a) x (c - a) . n > 0
    a, b, c = (corner(i) for i in f[:3])
    e1 = [b[k] - a[k] for k in range(3)]
    e2 = [c[k] - a[k] for k in range(3)]
    cr = [e1[1] * e2[2] - e1[2] * e2[1], e1[2] * e2[0] - e1[0] * e2[2], e1[0] * e2[1] - e1[1] * e2[0]]
    assert sum(cr[k] * n[k] for k in range(3)) > 0, (n, f)


def frame(f, yaw, pitch):
    a = (256 - (yaw & 255)) if NEG8 else yaw
    cy, sy, cp, sp = cos_q(a), sin_q(a), cos_q(pitch), sin_q(pitch)
    sx, syy = [], []
    for i in range(8):
        x, y, z = corner(i)
        x1 = (cy * x + sy * z) >> 14
        z1 = (cy * z - sy * x) >> 14
        y2 = (cp * y - sp * z1) >> 14
        sx.append(KW // 2 + x1)
        syy.append(KW // 2 - y2)
        assert 2 <= sx[-1] <= KW - 3 and 2 <= syy[-1] <= KW - 3, ("guard band", f, i, sx[-1], syy[-1])
    mask, parts = 0, []
    for fi, q in enumerate(FACES):
        s2 = sum(sx[q[k]] * syy[q[(k + 1) % 4]] - sx[q[(k + 1) % 4]] * syy[q[k]] for k in range(4))
        if s2 > 0:
            mask |= 1 << fi
            parts.append(" %x at %x,%x" % (fi, sum(sx[i] for i in q) // 4, sum(syy[i] for i in q) // 4))
    assert bin(mask).count("1") in (1, 2, 3), (f, mask)
    return "gb7: cube frame %x yaw %x pitch %x faces %x%s" % (f, yaw & 255, pitch & 255, mask, "".join(parts))


f = 0
for s in range(SPIN_N):
    print(frame(f, YAW0 + SPIN_STEP * s, TILT))
    f += 1
for s in range(ARC_N):
    print(frame(f, YAW0 + SPIN_STEP * (SPIN_N - 1) + ARC_YAW * (s + 1), TILT + ARC_PITCH * (s + 1)))
    f += 1
