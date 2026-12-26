# Five unit circles need a circle of radius at least 1 + sqrt(2)

The record for `cirincir/5` had no lower bound at all, so this is the first one. It is not the
value — that is `1 + sqrt(50+10*sqrt(5))/5` = 2.70130, unproved — but it is 2.41421, and the area of
five unit circles only gives 2.23607, so the bound is new information about the case.

## The proof

Any four of the five centres are four vectors in the plane, and four vectors there cannot be
pairwise obtuse (see `cirincir-4-optimal`). So two of them have a non-negative dot product, are at
most `sqrt(2)` times the eroded radius apart, and are two apart:

    (R - 1)^2 >= 2.

## Where the rest is

`projects/packing_arena/lanes/next.md` has the route to the value: the two centres bounding the
smallest angular gap, at most `2*pi/5`, give `R >= 1 + min(2, 1/sin(pi/5))`, and the border is what
stops this bound short.

## Deposited

Submission 6834, `verified` on 26 December 2026.

## Declined

Submission 6834 was `verified` on 26 December 2026 and then `declined` by the reviewer: "no bound is
needed: 1+sqrt(50+10*sqrt(5))/5 is already proved optimal". So the value for `cirincir/5` already
has an optimality proof on file from someone else, and a weaker bound adds nothing.

The proof is not wrong — it is the four-vector lemma, which is worth having — but the case is
closed. `cirincir/6` and `/7` are not: their records still show no proof and no bound, and the
`min(2, 1/sin(π/n))` route in `projects/packing_arena/lanes/next.md` gives both exactly. Their
area bounds are `sqrt(6)` and `sqrt(7)`, above `1 + sqrt(2)`, so a bound of `1 + sqrt(2)` would not
clear the reviewer's bar either; these need the angular argument.
