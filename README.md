# Packing Arena - eight tans in a square, optimality in Lean

Machine-checked proof that eight tans (right isosceles triangles with legs 1) need a square of
side at least 2, and that the square of side 2 works: `taninsqu_8_optimal`, the case
`tan` / `square` / `n = 8` of https://packingarena.pages.dev.

## The argument

* Lower bound: a tan has area 1/2, so eight have area 4; a square of side `s` has area `s^2`,
  and disjoint pieces inside it give `4 <= s^2`, hence `s >= 2`.
* Upper bound: the square of side 2 is four unit cells; cutting each cell along a diagonal
  gives eight tans, written explicitly as isometries.

The area of a tan is proved from scratch: two tans, one turned by a half turn, make the open
unit square, and what is left is a segment, which has measure zero in the plane (it lies in a
line, and an affine hyperplane has Haar measure zero).

## Verification

Judged by the project's own tool, which runs `lake comparator --paranoid` and requires the
kernel of Lean plus five independent checkers:

```
python3 tools/judge_lean.py taninsqu 8 optimal Proof.lean --mathlib <built lean/ of the checker>
{"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda"}
```

No axiom but `propext`, `Quot.sound` and `Classical.choice`; no `sorry`, no `native_decide`.

## Certifying it

The site accepts a Lean proof only with a certificate that GitHub signs (Sigstore). From a
public repository of a personal GitHub account:

1. put `Proof.lean` and `.github/workflows/packing-arena.yml` in the repository;
2. Actions -> "packing arena" -> Run workflow;
3. when the run passes, download the artifact `taninsqu-8-optimal.certificate.json`;
4. paste its whole content into `certificate` in `contribution.json` (a whole number above
   100000 there is written as a string), and send it with the account key, or drop it on
   https://packingarena.pages.dev/submit/.

The credit goes to the GitHub account that owns the repository.

## Files

* `Proof.lean`: the statement of the case (definitions copied from Formal Conjectures,
  Apache 2.0) and the proof.
* `contribution.json`: the file to send once the certificate is in.
* `Challenge_taninsqu_8.lean`: the generated statement with `sorry`, for reference.
