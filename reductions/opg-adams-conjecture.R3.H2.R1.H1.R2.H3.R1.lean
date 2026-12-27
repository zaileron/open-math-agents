import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2
import Mathlib

/-!
# Named-Outlet Regimes Split into `C0`, `Q2` (`Q0`/`Q1`), and `Q3`

Splits `OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2.H3` into:
- `H1`: Type-C two-name branch `C0` (`s = 0, k = 2`, floors `(2, 2, 2, 4)`);
- `H2`: Type-Q two-name branch `Q2` (`s ∈ {0, 1}, k = 2`, floors `(2, 2, 3, 3)`);
- `H3`: Type-Q three-name branch `Q3` (`s : Fin 4, k = 3`, floors `(3, 3, 3, 3)`).
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1

open Classical Finset Function
open OMA.S_opg_adams_conjecture (cycles reverse)

/-- Type-C two-name branch (`C0`, `s = 0`, `d₀ = 2`, `d₁, d₂ ≥ 2`, `d₃ ≥ 4`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop), (∀ i, ¬R i i) → (∀ i j, i ≠ j → (R i j ↔ ¬R j i)) →
  ∀ (v : Fin n) (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) → (∀ x, R v x ↔ ∃ i, x = h i) →
  (∀ i j : Fin 4, R (h i) (h j) ↔ i.1 < 3 ∧ (j = 3 ∨ (i.1 + 1) % 3 = j.1)) →
  let d i := #{x | x ∉ insert v (univ.image h) ∧ R (h i) x}
  d 0 = 2 → (∀ i : Fin 4, (if i = 3 then 4 else 2) ≤ d i) →
  ∃ a b, R a b ∧ (cycles (reverse R a b)).ncard < (cycles R).ncard

/-- Type-Q two-name branch (`Q2`: `s = 0 ∨ s = 1`, `dₛ = 2`, `d₀, d₁ ≥ 2`, `d₂, d₃ ≥ 3`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop), (∀ i, ¬R i i) → (∀ i j, i ≠ j → (R i j ↔ ¬R j i)) →
  ∀ (v : Fin n) (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) → (∀ x, R v x ↔ ∃ i, x = h i) →
  ∀ (s : Fin 4), (s = 0 ∨ s = 1) →
  (∀ i j : Fin 4, R (h i) (h j) ↔ (i.1 + 1) % 4 = j.1 ∨ i.1 + 2 = j.1) →
  let d i := #{x | x ∉ insert v (univ.image h) ∧ R (h i) x}
  d s = 2 → (∀ i : Fin 4, (if i.1 < 2 then 2 else 3) ≤ d i) →
  ∃ a b, R a b ∧ (cycles (reverse R a b)).ncard < (cycles R).ncard

/-- Type-Q three-name branch (`Q3`: `s : Fin 4`, `dₛ = 3`, `∀ i, 3 ≤ dᵢ`). -/
def H3 : Prop :=
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop), (∀ i, ¬R i i) → (∀ i j, i ≠ j → (R i j ↔ ¬R j i)) →
  ∀ (v : Fin n) (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) → (∀ x, R v x ↔ ∃ i, x = h i) →
  ∀ (s : Fin 4),
  (∀ i j : Fin 4, R (h i) (h j) ↔ (i.1 + 1) % 4 = j.1 ∨ i.1 + 2 = j.1) →
  let d i := #{x | x ∉ insert v (univ.image h) ∧ R (h i) x}
  d s = 3 → (∀ i, 3 ≤ d i) →
  ∃ a b, R a b ∧ (cycles (reverse R a b)).ncard < (cycles R).ncard

section MainProof

private theorem eC_iff (i j : Fin 4) :
    (i.1 < 3 ∧ (j = 3 ∨ (i.1 + 1) % 3 = j.1)) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem eQ_iff (i j : Fin 4) :
    ((i.1 + 1) % 4 = j.1 ∨ i.1 + 2 = j.1) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

theorem main : H1 → H2 → H3 → OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2.H3 := by
  intro h1 h2 h3 n R hirr htour v h hv hout q s k f hind hreg K d hds hdf
  dsimp only [K, d] at hds hdf
  rcases hreg with ⟨rfl, rfl, rfl, hf0, hf1, hf2, hf3⟩ | ⟨rfl, hs, rfl, hf0, hf1, hf2, hf3⟩ | ⟨rfl, rfl, hf⟩
  · refine h1 n R hirr htour v h hv hout
      (fun i j => by simpa using (hind i j).trans (eC_iff i j).symm) hds ?_
    intro i; fin_cases i <;> [simpa [hf0] using hdf 0; simpa [hf1] using hdf 1; simpa [hf2] using hdf 2; simpa [hf3] using hdf 3]
  · refine h2 n R hirr htour v h hv hout s hs
      (fun i j => by simpa using (hind i j).trans (eQ_iff i j).symm) hds ?_
    intro i; fin_cases i <;> [simpa [hf0] using hdf 0; simpa [hf1] using hdf 1; simpa [hf2] using hdf 2; simpa [hf3] using hdf 3]
  · exact h3 n R hirr htour v h hv hout s
      (fun i j => by simpa using (hind i j).trans (eQ_iff i j).symm)
      hds (fun i => by rw [← hf i]; exact hdf i)

end MainProof

end OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1
