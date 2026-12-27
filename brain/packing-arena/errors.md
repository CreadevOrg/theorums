# errors

* I claimed the cross, L-tromino and T-tetromino at `n = 2` would be width arguments. They are not: a
  single unit disk already fits in a cross of side `sqrt 2`. I corrected it in `strategy.md` before
  writing any Lean, which is the only reason it cost nothing.
* I planned the pentagon as "ten sectors of trigonometry" when the honest route was the support
  function and a ten-pair check. The plan was wrong, the arithmetic was right.
* I rebuilt `sweep.lean` twice from assembled pieces after a botched Python edit, when patching the
  last green file would have been one call.
* I hand-minted a task key with an `L` in the nonce; the store validator rejected it. Mint keys with
  a nonce from the unambiguous alphabet, or let `creadev-tasks add` mint them.
* I treated "the arena says `trivial`" as "the value is provable cheaply". `cirinhex/2` was trivial
  and still needed the erosion method; `triinsqu` is not trivial and has no proof in the literature.
