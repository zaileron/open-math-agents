import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2
import Mathlib

/-!
# Dense-Q (`TypeQ`, `∀ i, dᵢ ≥ 4`) Separation into Graph Model and Finite Discharging LP

Decouples `OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2.H2` into:
- `H1`: existence of a monotone 4-slot token-count vector `X : (Fin 4 → Fin 256) → ℕ`
  satisfying monotonicity support, empty-record positivity, all four double-counting transfer
  modes (`mark`, `end-split`, `pool-first`, `pool-sel`), and the walk-weighted star-gain bound;
- `H2`: pure finite discharging inequality showing every such `X` has strictly positive walk sum.
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H2_R1

open Classical Finset Function
open OMA.S_opg_adams_conjecture (cycles reverse)

/-- Graph-to-model bridge for `DenseQ`: existence of sorted token-record counts `X` satisfying
all four transfer modes and the walk-weighted 4-head star-gain bound. -/
def H1 : Prop :=
  let b := Nat.testBit
  let A x := if x < 240 then 1 + x / 16 else x - 239
  let B x := if x < 240 then x % 16 else x - 239
  let e (i j : Fin 4) := (i.1 + 1) % 4 = j.1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3
  let c (p : Fin 4 → Prop) := (univ.filter p).card
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop), (∀ i, ¬R i i) → (∀ i j, i ≠ j → (R i j ↔ ¬R j i)) →
  ∀ (v : Fin n) (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) → (∀ x, R v x ↔ ∃ i, x = h i) →
  (∀ i j, R (h i) (h j) ↔ e i j) → (∀ i, 4 ≤ (univ.filter fun x => x ∉ insert v (univ.image h) ∧ R (h i) x).card) →
  ∃ X : (Fin 4 → Fin 256) → ℕ, (∀ u, ¬Monotone u → X u = 0) ∧ 0 < X (fun _ => 255) ∧
  (∀ u (k : Fin 4) q (s : Fin 256), Monotone u → (u 3).1 = 255 → ¬b q 0 →
  let a := c fun j => (u j).1 < 255 ∧ b q (A (u j).1)
  let z := c (u · = s)
  let P x := (List.ofFn x).Perm (List.ofFn u)
  (s = 255 ∧ (∃ r : Fin 4, ∀ d < 16, b d r.1 → b q d) ∧ (k = 0 ∧ a < 4 ∨ k = 2 ∧ a = 0) ∨
  s.1 < 240 ∧ 0 < z ∧ (k = 1 ∧ B s.1 ≠ 0 ∧ q = 2 ^ B s.1 ∨ k = 3 ∧ ¬b q (A s.1) ∧ b q (B s.1))) →
  (match k with | 0 => 4 - a | 2 => 1 | _ => z) * X u ≤ ∑ w, (∑ j : Fin 4,
  let y := (w j).1
  if y < 255 ∧ b q (A y) then
  (if 240 ≤ y ∧ k.1 % 2 = 0 ∧ P (update w j 255) then 1 else 0) +
  if k = 1 ∧ y < 240 then 0 else c fun i => i ≠ j ∧ (w i).1 < 255 ∧ (k.1 < 2 ∨ ¬b q (B (w i).1)) ∧
  let g := Fin.ofNat _ (16 * (A (w i).1 - 1) + B y)
  (s = 255 ∨ g = s) ∧ P (update (update w j 255) i g)
  else 0) * X w) ∧
  (∑ u, (X u : ℤ) * ∑ σ : Fin 4 → Option (Fin 4),
  if (∀ i, c (σ · = some i) = if (u i).1 < 255 then 1 else 0) ∧ (∀ a i, σ a = some i → b (A (u i).1) a.1) then
  let W : Set (List (Fin 4)) := {l | l.Nodup ∧ l ≠ [] ∧ (∀ a, (σ a).isSome → a ∈ l) ∧
  l.IsChain fun a d => match σ a with | some i => ¬b (B (u i).1) d.1 | none => e a d}
  ({l ∈ W | (l.getLast?.bind σ).isSome}.ncard : ℤ) - {l ∈ W | 2 ≤ l.length ∧ l.getLast?.bind σ = none}.ncard
  else 0) ≤ ∑ i, (((cycles R).ncard : ℤ) - (cycles (reverse R v (h i))).ncard)

/-- Pure finite discharging inequality for `DenseQ`: every valid monotone count vector `X`
satisfying all four transfer modes has strictly positive walk sum. -/
def H2 : Prop :=
  let b := Nat.testBit
  let A x := if x < 240 then 1 + x / 16 else x - 239
  let B x := if x < 240 then x % 16 else x - 239
  let e (i j : Fin 4) := (i.1 + 1) % 4 = j.1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3
  let c (p : Fin 4 → Prop) := (univ.filter p).card
  ∀ X : (Fin 4 → Fin 256) → ℕ, (∀ u, ¬Monotone u → X u = 0) → 0 < X (fun _ => 255) →
  (∀ u (k : Fin 4) q (s : Fin 256), Monotone u → (u 3).1 = 255 → ¬b q 0 →
    let a := c fun j => (u j).1 < 255 ∧ b q (A (u j).1)
    let z := c (u · = s)
    let P x := (List.ofFn x).Perm (List.ofFn u)
    (s = 255 ∧ (∃ r : Fin 4, ∀ d < 16, b d r.1 → b q d) ∧ (k = 0 ∧ a < 4 ∨ k = 2 ∧ a = 0) ∨
     s.1 < 240 ∧ 0 < z ∧ (k = 1 ∧ B s.1 ≠ 0 ∧ q = 2 ^ B s.1 ∨ k = 3 ∧ ¬b q (A s.1) ∧ b q (B s.1))) →
    (match k with | 0 => 4 - a | 2 => 1 | _ => z) * X u ≤ ∑ w, (∑ j : Fin 4,
      let y := (w j).1
      if y < 255 ∧ b q (A y) then
        (if 240 ≤ y ∧ k.1 % 2 = 0 ∧ P (update w j 255) then 1 else 0) +
        if k = 1 ∧ y < 240 then 0 else c fun i => i ≠ j ∧ (w i).1 < 255 ∧ (k.1 < 2 ∨ ¬b q (B (w i).1)) ∧
          let g := Fin.ofNat _ (16 * (A (w i).1 - 1) + B y)
          (s = 255 ∨ g = s) ∧ P (update (update w j 255) i g)
      else 0) * X w) →
  0 < ∑ u, (X u : ℤ) * ∑ σ : Fin 4 → Option (Fin 4),
    if (∀ i, c (σ · = some i) = if (u i).1 < 255 then 1 else 0) ∧ (∀ a i, σ a = some i → b (A (u i).1) a.1) then
      let W : Set (List (Fin 4)) := {l | l.Nodup ∧ l ≠ [] ∧ (∀ a, (σ a).isSome → a ∈ l) ∧
        l.IsChain fun a d => match σ a with | some i => ¬b (B (u i).1) d.1 | none => e a d}
      ({l ∈ W | (l.getLast?.bind σ).isSome}.ncard : ℤ) - {l ∈ W | 2 ≤ l.length ∧ l.getLast?.bind σ = none}.ncard
    else 0

section MainProof

private theorem eQ_iff (i j : Fin 4) :
    ((i.1 + 1) % 4 = j.1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2.H2 := by
  intro h1 h2 n adj hirr htour v h hv hout hind K d hd
  dsimp only [K, d] at hd
  have hind' : ∀ i j : Fin 4, adj (h i) (h j) ↔
      ((i.1 + 1) % 4 = j.1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) :=
    fun i j => (hind i j).trans (eQ_iff i j).symm
  obtain ⟨X, hsupp, h0, htr, h5⟩ := h1 n adj hirr htour v h hv hout hind' hd
  have hpos : 0 < ∑ i : Fin 4, (((cycles adj).ncard : ℤ) - (cycles (reverse adj v (h i))).ncard) :=
    lt_of_lt_of_le (h2 X hsupp h0 htr) h5
  have hsome : ∃ i : Fin 4, (0 : ℤ) < ((cycles adj).ncard : ℤ) - (cycles (reverse adj v (h i))).ncard := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ i : Fin 4, (((cycles adj).ncard : ℤ) - (cycles (reverse adj v (h i))).ncard) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hnone i
    omega
  obtain ⟨i, hi⟩ := hsome
  exact ⟨v, h i, (hout _).2 ⟨i, rfl⟩, by omega⟩

end MainProof

end OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H2_R1
