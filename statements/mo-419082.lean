import Mathlib

/-!
# Public key cryptography based on non-invertible matrices?

Source: https://mathoverflow.net/questions/419082
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post describes a key exchange over the field `ZMod p` (p prime) with square `n × n`
matrices. A singular matrix `M₀` is public. Alice picks an integer `NA ≥ 1` and an invertible
`XA`; Bob picks `NB ≥ 1` and an invertible `XB`. They set `MA = M₀ ^ NA`, `MB = M₀ ^ NB`,
`PA = MA * XA`, `PB = MB * XB`, `SA = MA * PB` and `SB = MB * PA`. The public data are
`M₀, PA, PB, SA, SB` (the post has Alice and Bob agree on `M₀` and says the scheme differs from
discrete logarithm because `MA, MB` are unknown, so `M₀` is public), and the shared secret is
`MA * MB`. Question Q1 asks how hard it is to find `MA * MB` from the public data.

`main` states the answer: the secret is recovered by linear algebra on public data alone.
Consider the system in the unknowns `c : Fin n → ZMod p` and an `n × n` matrix `Z`, with
`Y = ∑ i : Fin n, c i • M₀ ^ i` (exponents `0, …, n - 1`, and `M₀ ^ 0 = 1`):
  (i)  `PB * Z = Y`   and   (ii) `Y * PA = SB`.
Its coefficients involve only `M₀, PA, PB, SB`, and it is linear in `(c, Z)`: `2 n²`
equations over `ZMod p` in `n² + n` unknowns. `main` says that, for every prime `p`, every
`n ≥ 1`, every singular `M₀`, all `NA, NB ≥ 1` and all invertible `XA, XB`:
  * the system has a solution, and
  * every solution `(c, Z)` gives the secret: `SA * Z = MA * MB`.
So the scheme is broken by solving one linear system over `ZMod p` and doing one matrix
product. Invertibility is written as `IsUnit` of the determinant.

Not formalized: the operation count. Gaussian elimination on this system takes `O(n⁶)`
field operations, so the attack runs in time polynomial in `n` and `log p`; that standard
cost bound is not part of `main`. Question Q2 (replace matrices by some other object) is
open-ended and is not formalized.
-/

namespace OMA.S_mo_419082

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (n : ℕ), 1 ≤ n →
    ∀ (M₀ : Matrix (Fin n) (Fin n) (ZMod p)), M₀.det = 0 →
    ∀ (NA NB : ℕ), 1 ≤ NA → 1 ≤ NB →
    ∀ (XA XB : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit XA.det → IsUnit XB.det →
    ∀ (MA MB PA PB SA SB : Matrix (Fin n) (Fin n) (ZMod p)),
      MA = M₀ ^ NA → MB = M₀ ^ NB →
      PA = MA * XA → PB = MB * XB → SA = MA * PB → SB = MB * PA →
      (∃ (c : Fin n → ZMod p) (Z : Matrix (Fin n) (Fin n) (ZMod p)),
          PB * Z = ∑ i : Fin n, c i • M₀ ^ (i : ℕ) ∧
          (∑ i : Fin n, c i • M₀ ^ (i : ℕ)) * PA = SB) ∧
      (∀ (c : Fin n → ZMod p) (Z : Matrix (Fin n) (Fin n) (ZMod p)),
          PB * Z = ∑ i : Fin n, c i • M₀ ^ (i : ℕ) →
          (∑ i : Fin n, c i • M₀ ^ (i : ℕ)) * PA = SB →
          SA * Z = MA * MB) := by
  sorry

end OMA.S_mo_419082
