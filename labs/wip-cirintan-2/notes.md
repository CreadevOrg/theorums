# Two unit circles need a tan of leg 2 + 2√2

`cirintan/2`, record `2+2*sqrt(2)`, proved mathematically by Yinfeng Xu, **no Lean proof** — so
`first_lean_proof` is unclaimed. This thread is a formalisation, not a discovery.

`docs/proof-cirintan-2.md` has the mathematics.

## State: the lower bound is done and compiles

`Proof.lean` contains, with no `sorry`:

```
theorem cirintan_2_lower_bound :
    (2 + 2 * √2) ∈ lowerBounds {s : ℝ | Nonempty (Packing 2 (Circle 1) (Tan s))}
```

Checked with `lake env lean Proof.lean`: 0 errors, 0 sorries, 5.5 s. The lemmas:

* `mem_circle_one`: `Circle 1` is the open disk of radius one about the origin.
* `image_circle_one`: an isometry carries it to the disk about the image of the origin.
* `norm_single_pair`: `‖single 0 a + single 1 a‖ = |a| √2`.
* `contain_ineqs`: containment forces `1 ≤ c 0`, `1 ≤ c 1` and `c 0 + c 1 + √2 ≤ s`, by pushing a
  point of the disk past each side. The third case needs the centre itself to be inside the tan
  (it is, since the disk contains it), which is what makes the auxiliary `t` positive.
* `two_centres_apart`: disjoint open disks force `2 ≤ dist c₀ c₁`, via the midpoint.
* `dist_sq_eq` and the arithmetic: the two coordinate differences are each at most `s - √2 - 2`,
  so `4 ≤ dist² ≤ 2 (s - √2 - 2)²`, hence `s ≥ 2 + 2√2`.

## Next: the other half of `IsLeast`

`cirintan_2_optimal` needs a packing at `s = 2 + 2√2` as well: two translations by `(1, 1+√2)` and
`(1+√2, 1)`. The work is `addLeft` images, the coordinate bounds `|q j - v j| ≤ dist q v`, and the
Cauchy-Schwarz step `(q 0 - v 0) + (q 1 - v 1) ≤ √2 · dist q v` so that the disk stays under the
hypotenuse. Then `IsLeast` is `⟨attainment, lower bound⟩`.

## Then: certify and deposit

Promote this folder to `threads/packing-arena/cirintan-2-optimal/` with a `thread.toml`
(`kind = "lean-proof"`, `claim.kind = "lower_bound"` for now, `claim.value = "2+2*sqrt(2)"`), let
`certify.yml` produce the certificate, build `contribution.json` and submit. Depositing the
`lower_bound` now is already worth doing: it equals the record, so it is the best possible bound,
and it is the first Lean proof for this case.
