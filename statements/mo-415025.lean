import Mathlib

/-!
# Evaluating $\sum_{n=0}^\infty n^k n!$ in p-adics, and its connection to the summation of divergent series

Source: https://mathoverflow.net/questions/415025
Credit: @zaileron

The post observes that in the p-adics `∑_{n ≥ 1} n * n! = -1` and asks how to evaluate
`∑_{n ≥ 0} n^k * n!` for general `k`. `main` states the evaluation: for every `k` there are
integers `a` and `b`, not depending on the prime `p`, such that
`∑_{n ≥ 0} n^k * n! = a + b * ∑_{n ≥ 0} n!` in `ℤ_p`, for every prime `p`.
For `k = 1` this is the post's identity (`a = -1`, `b = 0`); for `k = 0` it is `a = 0`, `b = 1`.

Conventions:
* Sums are unconditional sums (`HasSum`) in `ℤ_[p]`, indexed from `n = 0`; `0 ^ 0 = 1`.
* `∑' n, (n ! : ℤ_[p])` is the p-adic sum of the factorials, the one constant the evaluation
  is expressed in.
* The integers `a`, `b` are chosen before the prime: the same pair works for all `p`.

The post's second, open-ended question (how these values relate to the summation of the
divergent real series) is not formalized.
-/

namespace OMA.S_mo_415025

theorem main :
    ∀ k : ℕ, ∃ a b : ℤ, ∀ (p : ℕ) [Fact p.Prime],
      HasSum (fun n : ℕ => (n : ℤ_[p]) ^ k * (n.factorial : ℤ_[p]))
        ((a : ℤ_[p]) + (b : ℤ_[p]) * ∑' n : ℕ, (n.factorial : ℤ_[p])) := by
  sorry

end OMA.S_mo_415025
