# One unit circle in a domino needs long side 2

The record had the value 2 with a carried lower bound of 1.70710 from `cirinsqu/2`. One circle in
the domino `(0, 2s) x (0, s)` leaves its centre at least one from each of the two long sides and
each of the two short ones, so `1 <= c1 <= s - 1` and `s >= 2`. The centre `(1, 1)` in the domino
of side 2 attains the bound.

The two long sides give `s >= 2` while the short side only gives `s >= 4`; the long side binds.

## Deposited

Submission 12944, accepted on 26 December 2026: the record now names CreadevOrg as the proof of the value, with the sha256 of this Proof.lean.
