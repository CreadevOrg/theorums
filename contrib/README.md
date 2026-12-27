# contrib

Patches against upstream repos that this account cannot push to or fork.

- `dotthis-keystone-kind.patch` — a ready-to-apply patch to `dhaupin/.this` adding the `keystone` kind
  for plaintext, multi-file brains, plus `kinds/README.md` with the brain-vs-keystone choice and the
  filename mapping. Apply from a `.this` checkout with `git am contrib/dotthis-keystone-kind.patch`.
  Validated against `main` at the time of writing: `node scripts/doctor.cjs .this` → `DOCTOR: PASS
  (0 refusals)`, `node --test scripts/*.test.cjs` → 7/7 pass. Referenced from `dhaupin/.this#41`.

**Superseded:** access to `dhaupin/.this` was granted, so the change is now PR
https://github.com/dhaupin/.this/pull/42 on branch `agent-openhands/keystone-kind` (from `e8f209c`),
opened against `main` and retitled as an `adoption:` report in #41. The patch stays as the archival
copy — identical content, one commit, applies with `git am`.
