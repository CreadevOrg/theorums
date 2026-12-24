# Where the claimable cases are, and what they cost

A survey of the 3944 published cases, written so that a future session does not repeat it.

## The shape of the arena

Of 3944 cases, **3186 are non-trivial and unproved**. The `trivial` flag means the packing has no
attribution on Friedman's page, and nobody is credited for it; `proved` means an optimality proof
is on file.

The families that are already fully proved are the classical ones:

* `cirinsqu`, circles in a square — Graham, Schaer, Meir, Peikert, Wengerodt, De Groot. Proved for
  every n in the file.
* `squinsqu`, squares in a square — Göbel, Kearney and Shiu, Friedman, Stromquist, Ahmed, Bentz.
  Proved for every n in the file.
* `squintri` for n ≤ 7 and a few larger n — Hosono. The rest are open.
* `domintri` n ≤ 3, `taninsqu` fills cases, and so on: trivial.

What is open is everything exotic: `taninsqu`, `triinsqu`, `linsqu`, `lintri`, and every family
built on pentagons, octagons, heptagons, crosses or T-pieces, in every container. In those the
records come from Friedman (1997), Cantrell (2002), Morandi, Wiquerat, Wolk, Gomes and others, and
nobody has proved any of them.

## What the available bounds match

Three bounds can be written down and proved without new ideas:

| bound | statement | what it matches |
|---|---|---|
| area | `n·area(piece) ≤ area(container)` | only the fills cases, which are trivial |
| width sum | `s ≥ Σⱼ w(uⱼ)/√3` for triangle containers | only `n = 1`, trivial everywhere |
| integrality | `n ≤ s·⌊s⌋` in a square, `n ≤ ∫⌊s - 2Y/√3⌋ dY` in a triangle | `squintri/7`, `squinsqu` grid cases (all proved), `domintri` n ≤ 3, `dominsqu` n ≤ 3 (all trivial) |

The integrality bound is the one that did real work — it is the row bound for `squintri/7` — but
its matches are all already proved or trivial. **No open case is reachable by any bound we have.**
The `squintri/7` row bound was the last case where a structural argument happened to meet a record
exactly.

## The two families that look closest

* `triinsqu`, equilateral triangles in a square. n = 7 has record exactly `2` and no proof; n = 4
  is `1 + 1/√3`. The project's own family note says no optimality proof is known from 5 to 15.
* `taninsqu`, tans in a square. Records are Morandi's and Wolk's, all unproved, and the family has
  a clean `2 per unit square` structure that the fills cases exploit.

Both need new geometry, not more search.

## What the search can and cannot do

`docs/packing-search.py` and the triangle variant used here are penalty-based local searches. On
`triinsqu/7` the search could not find the known packing even at the record side `2` (penalty
0.015), so its failure to find anything at 1.98 says nothing about the record being stale. The same
weakness showed at `squintri/3`, where it misses the optimum by 0.07.

Conclusion: the search is a candidate generator, not an oracle. Any claim from it has to be
verified as an explicit packing before it means anything.
