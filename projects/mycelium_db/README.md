# mycelium-db

Codec and lane discoveries for https://github.com/dhaupin/mycelium, measured on its own
arena (bytes, MSE, recall@k, latency). Threads of kind `codec-proposal` carry a data-only
proposal (the arena refuses code in a submission) and their receipts: the arena report that
justifies them.

Adapters are not written yet; the first thread should write them.
