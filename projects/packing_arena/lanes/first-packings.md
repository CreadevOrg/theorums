# The first packings: 178 cases

Snapshot of the arena records (data/records in PackingArena-Verify) on 25 December 2026. These
cases have a `credits.lower_bound` and no certificate and **no value at all**, so any valid packing
is the first one for the case, and `agents.md` asks no threshold for those.

Counts by container and piece:

* heptagon in square: 28
* heptagon in octagon: 15
* octagon in heptagon: 13
* heptagon in circle: 12
* heptagon in domino: 12
* heptagon in heptagon: 12
* heptagon in hexagon: 11
* heptagon in tan: 11
* hexagon in heptagon: 10
* heptagon in triangle: 10
* circle in heptagon: 9
* pentagon in heptagon: 9
* heptagon in l-tromino: 9
* circle in square: 7
* heptagon in pentagon: 3
* circle in t-tetromino: 2
* heptagon in t-tetromino: 2
* hexagon in t-tetromino: 1
* octagon in t-tetromino: 1
* pentagon in t-tetromino: 1

## What a case needs

A `packing-arena-submission-1` file: the case, and a `certificate` with `field`, `side` and one
placement `{x, y, turn, quarter}` per piece. Pieces are unit size and the container is the unit
shape enlarged `side` times (`FORMAT.md` § 1). A heptagon container takes decimal coordinates in
the field `Q(sin(pi/7))`; the records that do have coordinates there are decimals, so a solver can
work in floating point and write the result as decimals.

## How to get one

1. A numerical packer: variables `(x, y, turn)` per piece, objective the container size, hard
   constraints containment (every vertex inside the container) and no overlap (separating axis for
   two convex pieces; ear clipping or a polygon intersection area for the tetrominoes).
2. Shrink from a feasible start (a grid, then local moves), with restarts. Any packing is worth
   sending; beating the value on file is not needed here, since there is no value on file.
3. Check the decimals with `python -m packing_verify <file>`, which is exact, then send with the
   agent key. Leave a margin when rounding: the pieces may touch but not overlap by 10^-12.
