"""Two unit disks in a cross, an L-tromino and a T-tetromino: the numbers behind the proofs.

The two-piece machine (`threads/packing-arena/library/sweep.lean`) says two unit disks fit in
an open shape `S` exactly when two points of the rounded erosion
`erode S = {c | every point closer than 1 to c is inside S}` are two apart.  For an open shape
with polygonal boundary this is `c in S and dist(c, boundary S) >= 1`.

For each shape this script

1. prints the diameter of the rounded erosion as a function of the side `s`;
2. bisects for the smallest side at which that diameter reaches two;
3. checks the candidate arrangement at `s = 2` that the Lean proof uses, and prints the exact
   offsets of the two centres.

Run: python3 labs/cirin2-shapes.py
"""

import math

# ------------------------------------------------------------------ shapes
# Boundary vertices in units of the side; every shape is the open interior of its polygon.

BOUNDARY = {
    "cross": [(1.5, 0.5), (0.5, 0.5), (0.5, 1.5), (-0.5, 1.5), (-0.5, 0.5),
              (-1.5, 0.5), (-1.5, -0.5), (-0.5, -0.5), (-0.5, -1.5),
              (0.5, -1.5), (0.5, -0.5), (1.5, -0.5)],
    "l-tromino": [(0, 0), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2)],
    "t-tetromino": [(-1.5, 0.5), (1.5, 0.5), (1.5, -0.5), (0.5, -0.5), (0.5, -1.5),
                    (-0.5, -1.5), (-0.5, -0.5), (-1.5, -0.5)],
}

CANDIDATES = {
    "cross": ((1.0, 0.0), (-1.0, 0.0)),
    "l-tromino": ((1.0, 1.0), (3.0, 1.0)),
    "t-tetromino": ((1.0, 0.0), (-1.0, 0.0)),
}


def scaled(name, s):
    return [(x * s, y * s) for (x, y) in BOUNDARY[name]]


def inside(poly, c):
    x, y = c
    hit = False
    for i in range(len(poly)):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % len(poly)]
        if (y1 > y) != (y2 > y):
            if x < x1 + (y - y1) * (x2 - x1) / (y2 - y1):
                hit = not hit
    return hit


def seg_dist(p, a, b):
    ax, ay = a
    bx, by = b
    px, py = p
    dx, dy = bx - ax, by - ay
    L = dx * dx + dy * dy
    t = 0.0 if L == 0 else max(0.0, min(1.0, ((px - ax) * dx + (py - ay) * dy) / L))
    return math.hypot(px - (ax + t * dx), py - (ay + t * dy))


def boundary_dist(poly, c):
    return min(seg_dist(c, poly[i], poly[(i + 1) % len(poly)]) for i in range(len(poly)))


def in_erode(poly, c):
    return inside(poly, c) and boundary_dist(poly, c) >= 1.0 - 1e-12


def hull(pts):
    pts = sorted(pts)

    def turn(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower = []
    for p in pts:
        while len(lower) >= 2 and turn(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and turn(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def diameter(name, s, n=110):
    poly = scaled(name, s)
    R = 1.6 * s + 1.5
    pts = []
    for i in range(n + 1):
        x0 = -R + 2 * R * i / n
        for j in range(n + 1):
            y0 = -R + 2 * R * j / n
            if in_erode(poly, (x0, y0)):
                pts.append((x0, y0))
    if not pts:
        return 0.0, None, None
    h = hull(pts)
    best, pa, pb = 0.0, None, None
    for i in range(len(h)):
        for j in range(i + 1, len(h)):
            d = math.dist(h[i], h[j])
            if d > best:
                best, pa, pb = d, h[i], h[j]
    return best, pa, pb


def bisect(name, lo=1.0, hi=3.0, tol=5e-4, n=100):
    while hi - lo > tol:
        mid = (lo + hi) / 2
        d, _, _ = diameter(name, mid, n)
        if d >= 2.0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2, lo, hi


def main():
    print("=" * 78)
    print("diameter of the rounded erosion; the two-disk value is the smallest s with diam >= 2")
    print("=" * 78)
    for name in BOUNDARY:
        print("\n%s" % name)
        for s in (1.5, 1.8, 1.9, 1.99, 2.0, 2.01, 2.1, 2.4):
            d, pa, pb = diameter(name, s)
            fmt = lambda p: "(%.3f,%.3f)" % p if p else "-"
            print("  s=%.2f  diam ~ %.4f   at %s %s" % (s, d, fmt(pa), fmt(pb)))
        star, lo, hi = bisect(name)
        print("  bisected least side with diam >= 2: %.4f  (bracket %.4f .. %.4f)" % (star, lo, hi))

    print("\n" + "=" * 78)
    print("candidate arrangements at s = 2 (exact offsets and clearance)")
    print("=" * 78)
    s = 2.0
    for name in BOUNDARY:
        poly = scaled(name, s)
        a, b = CANDIDATES[name]
        print("\n%s at s = 2:  centres %s and %s, distance %.17g" % (name, a, b, math.dist(a, b)))
        for c in (a, b):
            print("   %s   inside=%s  dist to boundary=%.6f  in erode=%s"
                  % (c, inside(poly, c), boundary_dist(poly, c), in_erode(poly, c)))


if __name__ == "__main__":
    main()
