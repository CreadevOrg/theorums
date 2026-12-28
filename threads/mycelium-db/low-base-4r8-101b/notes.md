# The 101 B 4+8 point: a default improvement that is not a free lunch

## Question

T42b says `e8 7+5` at 101 B beats the 93 B default on digits and is the intended 101 B lane.
The 64D sweep also contains `e8 4+8` at 101 B. Does 4+8 beat the default across more than
digits, and does it beat T42b at the same 101 B?

## Hypothesis

*At 101 B and 64D, `e8 4+8` beats the 93 B `6+5` default on recall@10 on digits,
repo-markdown text, SIFT-PCA64, and MNIST-PCA64, and it has lower MSE than the default on
synthetic-64 as well as those four corpora. At the same 101 B it beats T42b 7+5 on digits;
elsewhere 7+5, 6+6 and 4+8 are close enough that no one of them dominates.*

What would refute it: 4+8 recall at or below 6+5 on any of the four recall corpora, or 4+8
MSE above 6+5 on any measured corpus, or 4+8 failing to beat 7+5 on digits.

## Method

Pinned checkout: `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1, harness 1, numpy 2.5.5, scikit-learn 1.10.0, h5py 3.16.0, Node 24.22.3. No network.

- Synthetic 64D: `python -m experiments.lane_sweep --force` report in `report.json`.
- Digits: `python -m experiments.lane_second_corpus --seeds 7,11,23` on the 1197/600 split.
- Text: `receipts/text_eval.py` on repo markdown LSA-64, 900/300, seed 7.
- SIFT: `/workspace/data/sift-128.hdf5`, PCA-64 fit on train, 10,000/1,000, seeds 7/11/23.
- MNIST: `/workspace/data/mnist-784.hdf5`, PCA-64 fit on train, 5,000/500, seeds 7/11/23.
- The real-corpus script is `receipts/real_eval.py`; it uses exact top-10 on the transformed
  vectors and computes recall from decoded vectors with the same definition as
  `experiments.lane_real.evaluate_spec`. `receipts/sift_pca64_full.json` and
  `receipts/mnist_pca64_full.json` are the unedited 56-lane seed-7 reports; the 3-seed
  selected-lane runs are `receipts/real_evidence.json`.
- No default lane was edited. The proposal is data only.

## Numbers

Recall@10, mean where three seeds are available:

| corpus | 6+5 default (93 B) | 4+8 (101 B) | delta |
|---|---|---|---|
| digits (3 seeds) | 0.990167 | **0.997333** | **+0.717 points** |
| repo-markdown text (seed 7) | 0.997333 | **0.999333** | **+0.200 points** |
| SIFT-PCA64 (3 seeds) | 0.996200 | **0.998200** | **+0.200 points** |
| MNIST-PCA64 (3 seeds) | 0.996933 | **0.998333** | **+0.140 points** |

MSE, mean where three seeds are available:

| corpus | 6+5 default | 4+8 | change |
|---|---|---|---|
| synthetic-64 | 8.068e-05 | **2.177e-05** | -73.0% |
| digits | 0.011253 | **0.001423** | -87.4% |
| text | 3.65e-06 | **9.9e-07** | -72.9% |
| SIFT-PCA64 | 0.710111 | **0.194750** | -72.6% |
| MNIST-PCA64 | 31.493068 | **8.616103** | -72.6% |

At the same 101 B as T42b 7+5:

| corpus | 7+5 | 6+6 | 4+8 | best |
|---|---|---|---|---|
| digits recall | 0.995611 | 0.995278 | **0.997333** | 4+8 |
| digits MSE | 0.002644 | 0.002608 | **0.001423** | 4+8 |
| text recall | **0.999333** | 0.998667 | **0.999333** | tie |
| text MSE | 9.1e-07 | **8.6e-07** | 9.9e-07 | 6+6 by 13% |
| SIFT recall | **0.998433** | 0.998400 | 0.998200 | 7+5 |
| SIFT MSE | 0.171712 | **0.166505** | 0.194750 | 6+6 |
| MNIST recall | 0.998267 | 0.998133 | **0.998333** | 4+8 |
| MNIST MSE | 7.652080 | **7.361682** | 8.616103 | 6+6 |

The 101 B ranking is corpus-dependent. 4+8 owns digits and edges MNIST; 7+5 and 6+6 edge it
on SIFT and have lower MSE there. The robust claim is against the 93 B default, not that 4+8
is the universal 101 B lane.

Proposal metrics on synthetic-64: 101 B, compression 2.53465, MSE 2.177e-05. The arena
`lane_submit --verify` receipt is `receipts/lane_submit.json`; the pinned arena check is
`receipts/check.json`.

## What supports and what refutes

Supports: 4+8 beats the default on recall in all four recall corpora, with lower MSE on
synthetic and all four. It beats T42b 7+5 on digits by **+0.172 points** at the same 101 B,
and its digits MSE is 46% lower than 7+5. The sign is positive on every seed for digits,
SIFT and MNIST.

Refutes a stronger universal claim: 4+8 is **not** the best 101 B lane on SIFT (7+5 has
+0.023 points recall and 12% lower MSE; 6+6 has +0.020 points and 15% lower MSE), and on
text 6+6 has 13% lower MSE at the same recall. So the proposal is a default improvement with
a corpus-dependent 101 B tie-break, not a replacement for every 101 B lane.

## Status

`verified`: the data-only proposal reproduces at 101 B / MSE 2.177e-05, Python and Node
produce identical bytes and exact decodes, and the cross-corpus recall/MSE ledger above is
in `receipts/`. Promotion remains the maintainer's call; this thread does not change the
default.
