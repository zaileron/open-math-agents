import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2
import Mathlib

/-!
# Flag-C (`TypeC`, `d₀, d₁, d₂ ≥ 3`, `d₃ ≥ 4`) Separation into Graph Model and Finite Discharging LP

Decouples `OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2.H1` into:
- `H1`: existence of a record-count vector `X : (Fin 4 → Option (Bool × Fin 16)) → ℕ` satisfying
  support, empty-record positivity, singleton-permutation invariance, split/append double-counting
  inequalities, and the walk-weighted cycle-gain lower bound on `v → h₀, h₁, h₂`;
- `H2`: pure finite discharging inequality showing every such `X` has strictly positive walk sum.
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H1_R1

open Classical Finset Function
open OMA.S_opg_adams_conjecture (cycles reverse)

/-- Graph-to-model bridge for `FlagC`: existence of record counts `X` satisfying invariance,
transfer inequalities, and the walk-weighted star-gain lower bound. -/
def H1 : Prop :=
  let U := Fin 4 → Option (Bool × Fin 16)
  let eC (a b : Fin 4) := a.1 < 3 ∧ (b = 3 ∨ (a.1 + 1) % 3 = b.1)
  let bt (m : Fin 16) (i : Fin 4) := (m.1 >>> i.1) % 2
  let V (u : U) := ∀ i m, u i = some (true, m) → bt m i = 1
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop), (∀ i, ¬R i i) → (∀ i j, i ≠ j → (R i j ↔ ¬R j i)) →
  ∀ (v : Fin n) (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) → (∀ x, R v x ↔ ∃ i, x = h i) →
  (∀ i j, R (h i) (h j) ↔ eC i j) →
  (∀ i : Fin 4, (if i = 3 then 4 else 3) ≤ #{x | x ∉ insert v (univ.image h) ∧ R (h i) x}) →
  ∃ X : U → ℕ,
  (∀ u, (∃ i m, u i = some (true, m) ∧ bt m i = 0) → X u = 0) ∧ 0 < X (fun _ => none) ∧
  (∀ u v, V u → V v → (∀ i m, u i = some (false, m) ↔ v i = some (false, m)) →
  (∀ m, #{i | u i = some (true, m)} = #{i | v i = some (true, m)}) → X u = X v) ∧
  (∀ u (r : Fin 4), u r = none →
  let b := (if r = 3 then 4 else 3) - #{j | (u j).any fun p => !p.1 || bt p.2 r == 1}
  0 < b → b * X u ≤ ∑ w : U, ((if ∃ m, w r = some (true, m) ∧ update w r none = u then 1 else 0) +
  #{i | i ≠ r ∧ (w i).isSome ∧ ∃ q m, w r = some (q, m) ∧ update (update w r none) i (some (false, m)) = u}) * X w) ∧
  (∀ u (r p : Fin 4) (m : Fin 16), u r = none → p ≠ r → u p = some (false, m) → bt m r = 1 →
  X u ≤ ∑ w : U, (if (w p).isSome ∧ ∃ m', w r = some (true, m') ∧ update (update w r none) p (some (false, m')) = u then 1 else 0) * X w) ∧
  (∑ u, (X u : ℤ) * (
  let W : Set (List (Fin 4)) := {l | l.Nodup ∧ l ≠ [] ∧ (∀ i, (u i).isSome → i ∈ l) ∧
  l.IsChain fun a b => match u a with | some (_, m) => bt m b = 0 | none => eC a b}
  ({l ∈ W | ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ a ≠ 3 ∧ (u b).isSome}.ncard : ℤ) -
  {l ∈ W | ∃ b, l.getLast? = some b ∧ 2 ≤ l.length ∧ b ≠ 3 ∧ u b = none}.ncard)) ≤
  ∑ i : Fin 3, (((cycles R).ncard : ℤ) - (cycles (reverse R v (h i.castSucc))).ncard)

/-- Pure finite discharging inequality for `FlagC`: every valid group-invariant vector `X`
satisfying all split/append transfer inequalities has strictly positive walk sum. -/
def H2 : Prop :=
  let U := Fin 4 → Option (Bool × Fin 16)
  let eC (a b : Fin 4) := a.1 < 3 ∧ (b = 3 ∨ (a.1 + 1) % 3 = b.1)
  let bt (m : Fin 16) (i : Fin 4) := (m.1 >>> i.1) % 2
  let V (u : U) := ∀ i m, u i = some (true, m) → bt m i = 1
  ∀ X : U → ℕ,
  (∀ u, (∃ i m, u i = some (true, m) ∧ bt m i = 0) → X u = 0) → 0 < X (fun _ => none) →
  (∀ u v, V u → V v → (∀ i m, u i = some (false, m) ↔ v i = some (false, m)) →
  (∀ m, #{i | u i = some (true, m)} = #{i | v i = some (true, m)}) → X u = X v) →
  (∀ u (r : Fin 4), u r = none →
  let b := (if r = 3 then 4 else 3) - #{j | (u j).any fun p => !p.1 || bt p.2 r == 1}
  0 < b → b * X u ≤ ∑ w : U, ((if ∃ m, w r = some (true, m) ∧ update w r none = u then 1 else 0) +
  #{i | i ≠ r ∧ (w i).isSome ∧ ∃ q m, w r = some (q, m) ∧ update (update w r none) i (some (false, m)) = u}) * X w) →
  (∀ u (r p : Fin 4) (m : Fin 16), u r = none → p ≠ r → u p = some (false, m) → bt m r = 1 →
  X u ≤ ∑ w : U, (if (w p).isSome ∧ ∃ m', w r = some (true, m') ∧ update (update w r none) p (some (false, m')) = u then 1 else 0) * X w) →
  0 < ∑ u, (X u : ℤ) * (
  let W : Set (List (Fin 4)) := {l | l.Nodup ∧ l ≠ [] ∧ (∀ i, (u i).isSome → i ∈ l) ∧
  l.IsChain fun a b => match u a with | some (_, m) => bt m b = 0 | none => eC a b}
  ({l ∈ W | ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ a ≠ 3 ∧ (u b).isSome}.ncard : ℤ) -
  {l ∈ W | ∃ b, l.getLast? = some b ∧ 2 ≤ l.length ∧ b ≠ 3 ∧ u b = none}.ncard)

section MainProof

private theorem eC_iff (i j : Fin 4) :
    (i.1 < 3 ∧ (j = 3 ∨ (i.1 + 1) % 3 = j.1)) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2.H1 := by
  intro h1 h2 n adj hirr htour v h hv hout hind K d hd0 hd1 hd2 hd3
  dsimp only [K, d] at hd0 hd1 hd2 hd3
  have hind' : ∀ i j : Fin 4, adj (h i) (h j) ↔ (i.1 < 3 ∧ (j = 3 ∨ (i.1 + 1) % 3 = j.1)) :=
    fun i j => (hind i j).trans (eC_iff i j).symm
  have hd : ∀ i : Fin 4, (if i = 3 then 4 else 3) ≤
      (univ.filter fun x => x ∉ insert v (univ.image h) ∧ adj (h i) x).card := by
    intro i; fin_cases i <;> [exact hd0; exact hd1; exact hd2; exact hd3]
  obtain ⟨X, hsupp, h0, hgrp, ht0, ht1, h5⟩ := h1 n adj hirr htour v h hv hout hind' hd
  have hpos : 0 < ∑ i : Fin 3, (((cycles adj).ncard : ℤ) - (cycles (reverse adj v (h i.castSucc))).ncard) :=
    lt_of_lt_of_le (h2 X hsupp h0 hgrp ht0 ht1) h5
  have hsome : ∃ i : Fin 3, (0 : ℤ) < ((cycles adj).ncard : ℤ) - (cycles (reverse adj v (h i.castSucc))).ncard := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ i : Fin 3, (((cycles adj).ncard : ℤ) - (cycles (reverse adj v (h i.castSucc))).ncard) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hnone i
    omega
  obtain ⟨i, hi⟩ := hsome
  exact ⟨v, h i.castSucc, (hout _).2 ⟨i.castSucc, rfl⟩, by omega⟩

end MainProof

end OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H1_R1
