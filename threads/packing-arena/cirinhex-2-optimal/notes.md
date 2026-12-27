# Two unit circles in a regular hexagon need side 1 + 2/sqrt(3)

Status: proved. `Proof.lean` has no `sorry` and `#print axioms SquarePacking.cirinhex_2_optimal`
gives `[propext, Classical.choice, Quot.sound]`.

## The arrangement

The arena's container is `RegularPolygon 6 s`, the intersection of the six half-planes whose outward
normals are `n_i = (cos(i pi/3), sin(i pi/3))` at distance `s sqrt(3)/2` from the centre, so its
vertices point at 30, 90, 150, ... degrees and its diameter is `2s`.

At `s = 1 + 2/sqrt(3)` put the two centres at `+-(sqrt(3)/2, 1/2)`, the direction of a vertex. Each is
`sqrt(3)/2` from the two binding sides, so its unit disk keeps `1` of margin, and the two centres are
`2` apart. The same arrangement is `(+-1, 0)` when the hexagon has a vertex at `+x`, which is the
certificate's frame.

## The lower bound

Let `b = s sqrt(3)/2` be the distance from the centre to each side and let `c_0`, `c_1` be the two
centres. Every centre is at least `1` inside every side: for each `i`, the point `c + t n_i` is in the
disk around `c` for `t < 1`, so `n_i . c + t < b` for all `t < 1` and hence `n_i . c + 1 <= b`.

Write `d = c_1 - c_0` and `h = b - 1`. Subtracting the two centres' inequalities gives the six bounds

    +- d_x <= 2h,  +-(d_x/2 + sqrt(3)/2 d_y) <= 2h,  +-(-d_x/2 + sqrt(3)/2 d_y) <= 2h.

The three linear forms are `n_0`, `n_1`, `n_2` dotted with `d`, and their negatives are the other
three. Whichever of the three has the largest modulus at least `sqrt(3)/2 |d|`, because the six
normals are `pi/3` apart: the direction of `d` lies within `pi/6` of one of them. In coordinates that
is: if `3 d_y^2 <= d_x^2` then `|d_x| >= sqrt(3)/2 |d|`, and otherwise one of the other two forms.
So

    |d|^2 <= (4/3) (2h)^2 = (16/3) (b - 1)^2,   |d| <= (4/sqrt(3)) (s sqrt(3)/2 - 1) = 2s - 4/sqrt(3).

The two centres are `2` apart, so `2 <= 2s - 4/sqrt(3)`, that is `s >= 1 + 2/sqrt(3)`.

The case split is the content: `hex_bound` in Lean takes the six inequalities and `h >= 0` and
returns `d_x^2 + d_y^2 <= (4/3) h^2` after four sign cases (the hypothesis set is symmetric under
`d_x -> -d_x` and `d_y -> -d_y`) and, in each, the split `3 d_y^2 <= d_x^2`.

## Checked numerically

At `s = 1 + 2/sqrt(3)` the two centres sit exactly `1` from the two binding sides (margins
`[2.73, 2.73, 1.87, 1.0, 1.0, 1.87]` over the six sides) and exactly `2` apart, and
`2s - 4/sqrt(3) = 2` exactly. The ratio `|d| / ((2/sqrt(3)) max_i n_i . d)` peaks at `sqrt(3)/2`,
attained when `d` points at a vertex.

## In Lean

`Proof.lean` keeps the head of the challenge and the helpers that do not mention a container
(`pt`, `dist_sq_eq`, `image_circle_one`, `coord_abs_le_dist`, `centres_apart`, `shift_disjoint`), then

* `hex_bound`, the six-sided heart: the six bounds on `d` give `d_x^2 + d_y^2 <= (4/3) h^2`. Four
  sign cases (the hypothesis set is symmetric under `d_x -> -d_x` and `d_y -> -d_y`) and, inside
  each, the split `3 d_y^2 <= d_x^2`: whichever of the three forms is largest is at least
  `sqrt(3)/2 |d|`;
* twelve trig values at `2 pi i / 6`, each `norm_num` to reduce the `Fin` coercion and `ring_nf` for
  the identity in `pi`;
* `hex_erode`: every centre is one inside every side. The point `c + t n_i` is in the disk for
  `t < 1`, so `n_i . c + t < b` for all `t < 1` and `le_of_forall_pos_le_add` sends `t` to one;
* `hex_six`: the six sides with the margin taken off;
* `cirinhex_2_lower`. One trap: `hex_six` talks about `a 0` while the packing's centres arrive as
  `((P.embeddings 0) 0).ofLp 0`, which `linarith` will not unify, so `set a := P.embeddings 0 0`
  first and then `rw [dist_sq_eq, ← ha, ← hb]` on the separation;
* `disk_in_hex` and `tri2hex`: the arrangement. Enumerate the six sides with a decidable
  disjunction `i = 0 ∨ ... ∨ i = 5` proved by `fin_cases <;> simp` and then `rw [h1, hexc1, hexs1]`,
  not `fin_cases` alone: the latter leaves `↑↑⟨1, ⋯⟩` while the trig lemmas state `↑↑1`, and the
  rewrites do not fire.

The closing step divides by `sqrt 3`: rewrite `1 + 2/sqrt 3` as `(sqrt 3 + 2)/sqrt 3` and use
`div_le_iff₀`, because `nlinarith` cannot divide by an irrational.
