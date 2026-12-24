"""Branch and bound with a tight interval prune test.

Each square is (cx, cy, t), t = tan(theta/2). For a box, vertex coordinates get interval
enclosures; containment is checked directly, and pairwise separation is checked over a grid of
axis directions with an angular slack so that axes between grid points are covered.
"""
import math

R3 = math.sqrt(3)
TMAX = math.tan(math.radians(22.5))
NGRID = 24                                  # axis directions over 180 degrees
STEP = math.pi / NGRID
AXES = [(math.cos(k * STEP), math.sin(k * STEP)) for k in range(NGRID)]

def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))

def iv_div(a, b):
    p = (a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1])
    return (min(p), max(p))

def iv_scale(a, k):
    return (a[0] * k, a[1] * k) if k >= 0 else (a[1] * k, a[0] * k)

def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def verts(box):
    cx, cy, t = box
    t2 = iv_mul(t, t)
    den = (1.0 + t2[0], 1.0 + t2[1])
    c = iv_div((1.0 - t2[1], 1.0 - t2[0]), den)
    sn = iv_div((2 * t[0], 2 * t[1]), den)
    out = []
    for su in (1.0, -1.0):
        for sv in (1.0, -1.0):
            out.append((iv_add(iv_add(cx, iv_scale(c, 0.5 * su)), iv_scale(sn, -0.5 * sv)),
                        iv_add(iv_add(cy, iv_scale(sn, 0.5 * su)), iv_scale(c, 0.5 * sv))))
    return out

def contain_ok(vs, side):
    half = side / 2
    for x, y in vs:
        if y[1] < 0 or y[0] - R3 * (x[1] + half) > 0 or y[0] - R3 * (half - x[0]) > 0:
            return False
    return True

def overlapping(va, vb, ang_slack):
    """True if the pair provably overlaps on every axis over the whole box"""
    for ax, ay in AXES:
        pa = [(ax * x[0] + ay * y[0], ax * x[1] + ay * y[1]) for x, y in va]
        pb = [(ax * x[0] + ay * y[0], ax * x[1] + ay * y[1]) for x, y in vb]
        lo = min(max(p[0] for p in pa), max(p[0] for p in pb)) - max(min(p[1] for p in pa), min(p[1] for p in pb))
        if lo - ang_slack <= 0:
            return False
    return True

def box_ok(boxes, side):
    vs = [verts(b) for b in boxes]
    for v in vs:
        if not contain_ok(v, side):
            return False
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            th = max(boxes[i][2][1] - boxes[i][2][0], boxes[j][2][1] - boxes[j][2][0])
            slack = 8.0 * (th + STEP)          # projection derivative times angular uncertainty
            if overlapping(vs[i], vs[j], slack):
                return False
    return True

def run(n, side, turn0=None, cap=300000):
    h = side * R3 / 2
    start = [((-side / 2, side / 2), (0.0, h), (0.0, TMAX)) for _ in range(n)]
    if turn0 is not None:
        start[0] = (start[0][0], start[0][1], (math.tan(turn0 / 2), TMAX))
    stack = [start]
    done = 0
    while stack and done < cap:
        box = stack.pop()
        done += 1
        if not box_ok(box, side):
            continue
        best, bi, bj = -1.0, 0, 0
        for i, b in enumerate(box):
            for j, (lo, hi) in enumerate(b):
                if hi - lo > best:
                    best, bi, bj = hi - lo, i, j
        lo, hi = box[bi][bj]
        mid = (lo + hi) / 2
        for part in ((lo, mid), (mid, hi)):
            nb = list(box)
            nb[bi] = tuple(part if k == bj else w for k, w in enumerate(box[bi]))
            stack.append(nb)
    return done, len(stack)
