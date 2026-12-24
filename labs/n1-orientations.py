"""Minimal equilateral triangle containing one unit square, over all orientations.

For a turn psi, the triangle (base horizontal, apex up, side s) has constraints
    y >= 0,  y <= sqrt3 (x + s/2),  y <= sqrt3 (s/2 - x).
The square's four vertices must satisfy them; solve for the smallest s over placements.
"""
import math
R3 = math.sqrt(3)

def verts(cx, cy, th):
    c, sn = math.cos(th), math.sin(th)
    return [(cx + dx * c - dy * sn, cy + dx * sn + dy * c)
            for dx, dy in ((-0.5, -0.5), (0.5, -0.5), (0.5, 0.5), (-0.5, 0.5))]

def s_for(th, cx, cy):
    """smallest side whose triangle contains this square at (cx, cy)"""
    need = 0.0
    for x, y in verts(cx, cy, th):
        if y < -1e-12:
            return float('inf')
        # y <= R3 (x + s/2)  ->  s >= 2 (y/R3 - x)
        need = max(need, 2 * (y / R3 - x))
        # y <= R3 (s/2 - x)  ->  s >= 2 (y/R3 + x)
        need = max(need, 2 * (y / R3 + x))
    return max(need, 0.0)

def best_for_angle(th):
    best = float('inf')
    # coarse grid then refine
    for i in range(-40, 41):
        for j in range(0, 41):
            cx, cy = i * 0.05, j * 0.05
            v = s_for(th, cx, cy)
            if v < best:
                best, bx, by = v, cx, cy
    step = 0.05
    for _ in range(60):
        step *= 0.7
        for dx in (-step, 0, step):
            for dy in (-step, 0, step):
                v = s_for(th, bx + dx, by + dy)
                if v < best:
                    best, bx, by = v, bx + dx, by + dy
    return best, bx, by

print("turn   minimal side")
overall = float('inf')
for k in range(0, 91, 3):
    th = math.radians(k / 2)          # 0 .. 45 degrees
    s, x, y = best_for_angle(th)
    overall = min(overall, s)
    print("%4.1f   %.6f" % (k / 2, s))
print()
print("best over orientations: %.6f" % overall)
print("record 1+2/sqrt3      : %.6f" % (1 + 2 / R3))
