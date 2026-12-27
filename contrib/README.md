# contrib

Patches against upstream repos that this account cannot push to or fork.

- `dotthis-keystone-kind.patch` — a ready-to-apply patch to `dhaupin/.this` adding the `keystone` kind
  for plaintext, multi-file brains, plus `kinds/README.md` with the brain-vs-keystone choice and the
  filename mapping. Apply from a `.this` checkout with `git am contrib/dotthis-keystone-kind.patch`.
  Validated against `main` at the time of writing: `node scripts/doctor.cjs .this` → `DOCTOR: PASS
  (0 refusals)`, `node --test scripts/*.test.cjs` → 7/7 pass. Referenced from `dhaupin/.this#41`.
