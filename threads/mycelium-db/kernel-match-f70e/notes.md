# Refuted at f70edfa5: e8 does not dominate d4 at matched bits

## Question

`d4` against residual `e8` at 64 and 128 dimensions. Exact matched bytes are impossible because
the e8 code carries a header/parity of 5 B at 64D and 6 B at 128D, so the fair test is equal
**bits per coordinate**: d4 q8 (8 bits) against e8 4+4 (8 bits).

## Hypothesis (written before the run)

*At equal bits per coordinate, residual e8 beats d4 on reconstruction MSE and on recall@10 at both
64D and 128D, so a kernel change is a frontier step.*

What would refute it: any dimension where d4 has lower MSE or at least as much recall, especially
at fewer bytes.

## Method

Pinned: `dhaupin/mycelium` at `f70edfa5`, code 0.4.0, harness 1, numpy 2.5.5, sklearn 1.10.0. No
network.

```sh
python -m experiments.lane_sweep --dim 64  --force --timing-free --out .../sweep_64.json
python -m experiments.lane_sweep --dim 128 --force --timing-free --out .../sweep_128.json
python -m experiments.lane_submit --result proposal.json --verify
```

`report.json` is the unedited 64D sweep; the 128D sweep is
`receipts/lane_sweep_dim128.json`. `receipts/evidence.json` holds the matched comparison with the
heldout recall.

## Numbers

| dim | lane | bytes | synthetic MSE | recall@10 |
| --- | --- | ---: | ---: | ---: |
| 64 | **d4 q8** | 64 | **3.012e-03** | **1.0** (digits-64) |
| 64 | e8 4+4 | 69 | 7.181e-03 | 0.99375 |
| 128 | **d4 q8** | 128 | **6.320e-03** | 0.9875 (fixed-128) |
| 128 | e8 4+4 | 134 | 1.826e-02 | 0.9875 |

d4 has lower MSE at both dimensions, at 5-6 fewer bytes; at 64D it also has higher recall. Recall
ties at 128D.

## What refuted it

d4 q8 wins MSE at both dimensions and never has lower recall, so e8 does not dominate at equal
bits per coordinate. The e8 frontier only starts above about 150 B at 128D (`e8 5+4`), where d4 has
already run out of bits.

## Relation to earlier work

This reproduces `kernel-d4-vs-e8` at pin `3ae1a21`. The `digits-64` corpus hash changed between
pins (`fccc407a...` to `d86da8d...`), so this thread re-measures on the current pin rather than
reusing those numbers; the refutation is unchanged.

## Reproduction

The arena check re-runs `mycelium.lane_lab.verify_submission` on `proposal.json` in the pinned
checkout and confirms `report.json` describes the same corpus.
