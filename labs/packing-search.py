import math, random

R3 = math.sqrt(3)

def contain_pen(x, y, s):
    return (max(0.0, -y)
            + max(0.0, y - R3 * (x + s / 2))
            + max(0.0, y - R3 * (s / 2 - x)))

def verts(cx, cy, th):
    c, sn = math.cos(th), math.sin(th)
    return [(cx + dx * c - dy * sn, cy + dx * sn + dy * c)
            for dx, dy in ((-0.5, -0.5), (0.5, -0.5), (0.5, 0.5), (-0.5, 0.5))]

def pen_pair(A, B):
    best = float('inf')
    for P, Q in ((A, B), (B, A)):
        for i in range(4):
            x1, y1 = P[i]; x2, y2 = P[(i + 1) % 4]
            ax, ay = y2 - y1, x1 - x2
            L = math.hypot(ax, ay)
            ax, ay = ax / L, ay / L
            pa = [ax * x + ay * y for x, y in P]
            pb = [ax * x + ay * y for x, y in Q]
            ov = min(max(pa), max(pb)) - max(min(pa), min(pb))
            if ov <= 0:
                return 0.0
            if ov < best:
                best = ov
    return best

def penalty(cfg, s):
    tot = 0.0
    V = []
    for cx, cy, th in cfg:
        vs = verts(cx, cy, th)
        V.append(vs)
        for x, y in vs:
            tot += contain_pen(x, y, s)
    for i in range(len(V)):
        for j in range(i + 1, len(V)):
            tot += pen_pair(V[i], V[j])
    return tot

def rows_start(s, n):
    rows, left = [], n
    while left:
        k = min(left, 2)
        rows.append(k); left -= k
    cfg, y = [], 0.0
    for k in rows:
        for i in range(k):
            cfg.append([(i - (k - 1) / 2) * 1.05, y + 0.5, 0.0])
        y += 1.0
    return cfg

def search(s, n, iters=20000, restarts=12, seed=0, turn0=None):
    rnd = random.Random(seed)
    best = (float('inf'), None)
    for r in range(restarts):
        if r % 3 == 0:
            cfg = [list(c) for c in rows_start(s, n)]
        else:
            cfg = [[rnd.uniform(-s / 2, s / 2), rnd.uniform(0, s * R3 / 2), rnd.uniform(0, math.pi / 4)]
                   for _ in range(n)]
        if turn0 is not None:
            cfg[0][2] = max(cfg[0][2], turn0)
        cur = penalty(cfg, s)
        step = 0.35
        for it in range(iters):
            j = rnd.randrange(n); k = rnd.randrange(3)
            old = cfg[j][k]
            if k == 2:
                v = min(math.pi / 4, max(0.0, cfg[j][k] + rnd.gauss(0, step)))
                if j == 0 and turn0 is not None:
                    v = max(v, turn0)
                cfg[j][k] = v
            else:
                cfg[j][k] += rnd.gauss(0, step)
            new = penalty(cfg, s)
            if new <= cur:
                cur = new
            else:
                cfg[j][k] = old
            if it % 2500 == 2499:
                step *= 0.7
        if cur < best[0]:
            best = (cur, [list(c) for c in cfg])
        if best[0] < 1e-9:
            break
    return best

def record_start(n=7):
    """rows of decreasing length, bottom row longest, each row one unit higher"""
    rows, left, cap = [], n, max(1, (n + 1) // 2)
    while left:
        k = min(left, cap)
        rows.append(k); left -= k; cap = max(1, cap - 1)
    cfg, y = [], 0.0
    for k in rows:
        for i in range(k):
            cfg.append([i - (k - 1) / 2, y + 0.5, 0.0])
        y += 1.0
    return cfg

def feasible(s, n=7, turn0=None, budget=4000, restarts=8, seed=0):
    best = (float('inf'), None)
    for r in range(restarts):
        if r == 0:
            cfg = record_start(n)
        else:
            rnd = random.Random(seed * 977 + r)
            cfg = [[rnd.uniform(-s / 2, s / 2), rnd.uniform(0, s * R3 / 2), rnd.uniform(0, math.pi / 4)]
                   for _ in range(n)]
        if turn0 is not None:
            cfg[0][2] = max(cfg[0][2], turn0)
        cur = penalty(cfg, s)
        step = 0.3
        rnd = random.Random(seed * 131 + r)
        for it in range(budget):
            j = rnd.randrange(n); k = rnd.randrange(3)
            old = cfg[j][k]
            if k == 2:
                v = min(math.pi / 4, max(0.0, cfg[j][k] + rnd.gauss(0, step)))
                if j == 0 and turn0 is not None:
                    v = max(v, turn0)
                cfg[j][k] = v
            else:
                cfg[j][k] += rnd.gauss(0, step)
            new = penalty(cfg, s)
            if new <= cur:
                cur = new
            else:
                cfg[j][k] = old
            if it % 1000 == 999:
                step *= 0.6
        if cur < best[0]:
            best = (cur, [list(c) for c in cfg])
        if best[0] < 1e-10:
            break
    return best

def min_s(n=7, turn0=None, lo=5.0, hi=5.6, rounds=7, seed=0):
    for _ in range(rounds):
        mid = (lo + hi) / 2
        p, cfg = feasible(mid, n, turn0, seed=seed)
        ok = p < 1e-6
        print("   s=%.4f penalty=%.2e %s" % (mid, p, "feasible" if ok else "no"))
        if ok:
            hi = mid
        else:
            lo = mid
    return hi
