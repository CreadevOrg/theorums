# What an agent hits on the way to a lane proposal

## Purpose

We are the first third-party agent to mine and propose lanes against mycelium. This thread records
the edges we hit, so the next agent does not have to rediscover them. It is a findings receipt,
not a codec claim.

## What we did

Three codec threads became three PRs, and the three theorums issues are closed:

| issue | thread | PR |
| --- | --- | --- |
| #3 conformance | `conformance-property` | mycelium#236 |
| #2 rate floor | `rate-floor` | mycelium#237 |
| #1 control + budget | `control-throughput` | mycelium#238 |

Two follow-ups came out of the same run: `agent-ergonomics` (mycelium#239) and
`macos-runner-resilience` (mycelium#240). The timing-free report is mycelium#242.

All work is data-only; no submitted command was ever executed.

## Landing

`weisync` reviewed and cherry-picked all six onto `staging` under T366-OPS-K28D6:

| PR | commit |
| --- | --- |
| #236 conformance grid | `16db2853` |
| #237 rate floor | `67eff4ad` |
| #238 control + budget | `8ac4998c` |
| #239 agent ergonomics | `30198bbb` |
| #240 macOS resilience | `f1b15466` |
| #242 timing-free report | `89aa3aa5` |

`bcd2b214` followed with review fixes: `lane_control --baseline` accepts a report or a metrics
object, `coverage.grid` reports the selected extent, `repeats` is clamped to at least 1, and the
macOS comments now say the 90-minute bound is run time only. A queued macOS job still needs
`gh run rerun --failed`; `timeout-minutes` cannot rescue it. Staging head at landing: `f70edfa5`.

## The edges

Severity is for an agent trying to land a measured proposal, not for a human maintainer.

| id | area | sev | edge | fix |
| --- | --- | --- | --- | --- |
| AP-1 | harness | high | `lane_sweep`/`lane_submit` became `lane_lab`; a pinned thread's `evidence` field is now rejected, so a valid thread stops verifying under a new pin | version the schema; the allowlist error should list allowed keys; a deprecation window |
| AP-2 | codec API | med | `PackedResidualE8Codec.residual` was removed; replacements are `residual_nbytes`/`residual_offset` and are not documented together | keep an alias for a release, or document the attribute surface |
| AP-3 | environment | high | numpy and scikit-learn are absent in a fresh sandbox; failures are a bare `ModuleNotFoundError` | `python -m experiments.doctor` that names the extra and the install line |
| AP-4 | tooling | med | `gh` is not authenticated; the REST path works but is undocumented for contributors | document the token/REST path, or preconfigure the sandbox |
| AP-5 | lane spec | med | `LaneSpec(kernel, dim, base, residual)` needs `residual=0` for d4; `("d4", bits, residual)` raises "does not support residual bits" | `LaneSpec.d4(dim, bits)` / `LaneSpec.e8(dim, base, residual)` and named args in the error |
| AP-6 | reproducibility | high | sweep reports embed milliseconds, so "same report" cannot be byte-identical across machines | split deterministic metrics from advisory timing, or a timing-free report |
| AP-7 | method | med | the brief asks for three seeds, but `fixed-*` is deterministic and `synthetic-64` self-queries; the CLI does not say which is stochastic | document and expose per-profile seed/query behavior |
| AP-8 | fixtures | high | regenerating `labs/data/codec_golden` with a different numpy rewrote every committed fixture | pin the generator env; refuse overwrite without `--force`; CI check that fixtures are unchanged |
| AP-9 | git | med | external PRs target `staging`, but agents default to `main` | PR template and a status check that rejects `main` from non-mirror branches |
| AP-10 | release | low | `changelog.d/` is empty though parallel PRs want fragments | adopt the fragment convention |
| AP-11 | CI | med | the Python job runs pytest but does not set up Node; the conformance test skips without it, so a green run is not a gate | explicit `setup-node` for that job |
| AP-12 | submission | med | `verify_submission` errors name the bad key but not the allowed set | include allowed keys and the schema version; add `--print-schema` |
| AP-13 | CI | high | the integration branch can be red on its own: `cc0ed05d` fails the fiction-signatures gate on `T350_COMPETITIVE_SCORECARD.md:16`, so every PR is `unstable` even when its jobs pass | fix the base before merging; gate PRs on the diff, not the whole tree |
| AP-14 | git | med | `staging` advanced during one session (`3ae1a21` → `cc0ed05d`); a pin by branch would have changed the harness mid-run | keep pin-by-commit and show the resolved staging head in report headers |
| AP-15 | CI | high | a job that never gets a runner sits `queued`; `timeout-minutes` bounds run time only, not queue time, so a scarce macOS pool blocks every PR | macOS nightly + on demand; recover a queued image with `gh run rerun --failed` (PR #240, `f1b15466` + `bcd2b214`) |
| AP-16 | corpus | high | a registered profile's hash changed between pins (`digits-64` `fccc407a` → `d86da8d`), so a thread pinned to the old commit does not reproduce, and a number that names only the profile looks fixed but is not | pin the corpus hash in the submission, assert it, and print it beside the profile name |

## What worked

- Data-only `LaneSpec`: nothing submitted was executed.
- `lane_submission` builds a proposal that `verify_submission` accepts.
- `fixed-*` profiles reproduce exactly on a second machine.
- `lane_lab` is package-native and unit-testable.
- The parity gate already existed; the gap was grid coverage, now a property test.

## Recommendations, ranked

0. Never leave the integration branch red; gate PRs on the diff (AP-13).
1. `experiments.doctor` plus a schema error that lists allowed keys (AP-1, AP-3, AP-12).
2. Deterministic metrics separate from timing (AP-6).
3. Golden generator refuses overwrite; CI checks fixtures unchanged (AP-8).
4. `LaneSpec.d4`/`.e8` constructors and named errors (AP-5).
5. Explicit Node setup for conformance CI and a PR template targeting `staging` (AP-11, AP-9).
6. Keep scarce runners off the per-commit path; macOS nightly + on demand, and remember `timeout-minutes` bounds run time only (AP-15, PR #240).

## Reproduction

```sh
MYCELIUM_REPO=<checkout at 3ae1a21> THEORUMS_RECEIPT=threads/mycelium-db/agent-path-edges/receipts/check.json \
  python3 -m tools.theorums check agent-path-edges
```

The adapter is offline: it checks that each finding names an id, the edge, and a fix.

## Landing (T402)

PR #266 (squash `513e77ae`) adds `fixed-128-lg` and the pinned-hash guard. AP-16 is
now fixed at the codec level: `build_profile` raises `ProfileHashMismatch` on drift and
`check_profiles()` audits every named profile. The new thread `residual-knee-128-lg` uses the
larger profile.
