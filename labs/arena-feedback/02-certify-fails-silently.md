# Issue 2 for PackingArena-Verify: the certify path fails silently

Two ways certification fails without saying why, both hit depositing `cirintan/2`. Neither is a
correctness bug; both read as "the system is broken" to a first-time contributor.

## 1. `import Mathlib` dies as "read-only file system"

A self-contained proof starting with `import Mathlib` fails step 5 ("The verdict of Lean") with:

```
error: read-only file system (error code: 30)
error: build failed
```

The cause is that importing the whole library makes the judge rebuild it, and its filesystem is
read-only. The fix is to import the short module list the sandbox has prebuilt, as the existing
proofs do — but the error mentions neither imports nor Mathlib nor the sandbox.

Suggested: fail with "the judge has a prebuilt library; import only the modules you use", and say
so in `lean/README.md`, which does not mention that the library is prebuilt.

## 2. An org-owned repository is skipped in silence

`certify.yml` gates on

```yaml
if: github.event.repository.owner.type == 'User'
```

which is a good rule, since an organisation can replace the runners. When it fails, the run reports
as skipped with no reason and a contributor waits for a certificate that will never be made. We had
to query the API to learn that our account, `CreadevOrg`, is a *user* account despite the name.

Suggested: a first job that fails with "certification requires a user-owned repository", and the
same sentence in the README.

## What would refute this

If the docs already say both things, this is a docs bug in one place rather than two, and can be
closed with a link.
