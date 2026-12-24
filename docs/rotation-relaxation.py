import math, random
R3 = math.sqrt(3)
EPS = 1e-7

def verts(theta):
    c, s = math.cos(theta), math.sin(theta)
    return [(0.0, 0.0), (c, s), (c - s, s + c), (-s, c)]

def section(theta, t):
    """horizontal cross-section of a unit square turned by theta with its lowest point at 0"""
    V = math.cos(theta) + math.sin(theta)
    if t < -EPS or t > V + EPS:
        return 0.0
    t = min(max(t, 0.0), V)
    v = verts(theta)
    xs = []
    for i in range(4):
        x1, y1 = v[i]; x2, y2 = v[(i + 1) % 4]
        if (y1 - t) * (y2 - t) < 0:
            xs.append(x1 + (x2 - x1) * (t - y1) / (y2 - y1))
        elif abs(y1 - t) <= EPS:
            xs.append(x1)
    return max(xs) - min(xs) if len(xs) >= 2 else 0.0

def kinks(ys, ths):
    out = {0.0}
    for y, th in zip(ys, ths):
        V = math.cos(th) + math.sin(th)
        for vy in (0.0, math.sin(th), V - math.sin(th), V):
            out.add(y + vy)
    # left limits: the constraint at a top edge is the limit from below
    return [max(0.0, h - EPS) for h in out] + [0.0]

def s_needed(ys, ths):
    worst = 0.0
    for y, th in zip(ys, ths):
        V = math.cos(th) + math.sin(th)
        worst = max(worst, 2 * (y + V) / R3)
    for Y in kinks(ys, ths):
        tot = sum(section(th, Y - y) for y, th in zip(ys, ths))
        worst = max(worst, tot + 2 * Y / R3)
    return worst

def optimise(n, iters=8000, restarts=10, seed=0):
    rnd = random.Random(seed)
    best = None
    for r in range(restarts):
        ys = [float(i % 3) for i in range(n)] if r == 0 else [rnd.uniform(0, 3) for _ in range(n)]
        ths = [0.0] * n if r == 0 else [rnd.uniform(0, math.pi / 4) for _ in range(n)]
        cur = s_needed(ys, ths)
        step = 0.4
        for it in range(iters):
            j = rnd.randrange(n)
            old_y, old_t = ys[j], ths[j]
            if rnd.random() < 0.5:
                ys[j] = max(0.0, ys[j] + rnd.gauss(0, step))
            else:
                ths[j] = min(math.pi / 4, max(0.0, ths[j] + rnd.gauss(0, step)))
            new = s_needed(ys, ths)
            if new <= cur:
                cur = new
            else:
                ys[j], ths[j] = old_y, old_t
            if it % 800 == 799:
                step *= 0.65
        if best is None or cur < best[0]:
            best = (cur, list(ys), list(ths))
    return best

def rows(n):
    def comps(n, mx=None):
        if n == 0: yield (); return
        for k in range(1, (min(n, mx) if mx else n) + 1):
            for rest in comps(n - k, k): yield (k,) + rest
    return min(max(k + 2 * (j + 1) / R3 for j, k in enumerate(c)) for c in comps(n))

print("%-3s %-10s %-12s %-12s %s" % ("n", "rows", "relaxation", "record", "turns found"))
rec = {1: 1 + 2 / R3, 2: 2 + 2 / R3, 3: 1.5 + R3, 7: 4 + 2 / R3}
for n in (1, 2, 3, 7):
    b = optimise(n, seed=n)
    print("%-3d %-10.6f %-12.6f %-12.6f %s" % (
        n, rows(n), b[0], rec[n], sorted("%.0f" % math.degrees(t) for t in b[2] if t > 1e-4)))

print()
print("--- rotations frozen at 0 ---")
def optimise_fixed_angle(n, iters=6000, restarts=8, seed=0):
    rnd = random.Random(seed)
    best = None
    for r in range(restarts):
        ys = [float(i % 3) for i in range(n)] if r == 0 else [rnd.uniform(0, 3) for _ in range(n)]
        ths = [0.0] * n
        cur = s_needed(ys, ths)
        step = 0.4
        for it in range(iters):
            j = rnd.randrange(n)
            old = ys[j]
            ys[j] = max(0.0, ys[j] + rnd.gauss(0, step))
            new = s_needed(ys, ths)
            if new <= cur: cur = new
            else: ys[j] = old
            if it % 600 == 599: step *= 0.65
        if best is None or cur < best[0]:
            best = (cur, list(ys))
    return best

for n in (3, 7):
    b = optimise_fixed_angle(n, seed=n)
    print("n=%d  relaxation(axis-parallel) %.6f   row bound %.6f" % (n, b[0], rows(n)))
