# Three unit circles need a circle of radius 1 + 2/sqrt(3)

The record had the value 1+2/sqrt(3) and no proof, and the lower bound on file was 2.12196.

The proof is one identity. For three points `a, b, d`,

    |a-b|^2 + |b-d|^2 + |d-a|^2 = 3(|a|^2 + |b|^2 + |d|^2) - |a+b+d|^2

The left side is at least 12, since the centres are two apart; the right side is at most
`9(R-1)^2`, since each centre is at most `R-1` from the origin. So `(R-1)^2` is at least `4/3`,
and `R` at least `1 + 2/sqrt(3)`. It is tight: the three centres are the vertices of a triangle of
side two.

The same identity with `k` points gives `rho * sqrt(2 - 2 cos(2 pi / k))` for the largest angular
gap, which for `k = 3` is exactly `2/sqrt(3)`. For four points it is too weak (it gives only
`rho >= sqrt(1.5)` where `sqrt 2` is true), so a fourth circle needs an argument about the angles.

## Deposited

Submission 4516, `approved` on 25 December 2026. The bound is above the 2.12196 on file by 0.0328,
well past the 1e-6 the site asks for.
