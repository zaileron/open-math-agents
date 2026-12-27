import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H2_R1
import Mathlib

/-!
# Split `Q2` Finite LP (`s ∈ {0, 1}`) into `Q0` (`s = 0`, 36 pairs) and `Q1` (`s = 1`, 36 pairs)
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H2_R1_H4_R1

open Classical Finset Function Fin.NatCast

/-- Finite LP discharging for `Q0` (`s = 0`, 36 column pairs). -/
def H1 : Prop :=
let b := Nat.testBit
let e5 (x y : Fin 5) := y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)
∀ cs : Fin 2 → ℕ, (∀ a, cs a < 16 ∧ b (cs a) 0) → Monotone cs →
let cE (e : ℕ) := if e ≤ 16 then e - 1 else cs ↑(e - 17)
let okP (j : Fin 6) (r : Fin 5) := j.1 ≠ 2 ∧ r.1 < 4 ∧ if j.1 < 2 then b (cs ↑j.1) r.1 else j.1 = 2 + r.1
∃ w : Fin 5 → ℕ → ℕ, (∀ x y, !e5 x y → w x y.1 = 0) ∧ (∀ r j, ¬okP j r → w r (5 + j.1) = 0) ∧
∀ X : (Fin 6 → Fin 19) → ℕ,
(∀ u, (u ↑2 ≠ 0 ∨ 4 < #{j | u j ≠ 0} ∨ ∃ i, let x := (u i).1; x ≠ 0 ∧ (x ≤ 16 ∧ b (x - 1) 0 ∨
17 ≤ x ∧ ((∃ j, j ≠ i ∧ u i = u j) ∨ x ≠ 17 + i.1 ∧ u ↑(x - 17) ≠ 0))) → X u = 0) → 0 < X 0 →
(∀ u j, j.1 ≠ 2 → u j = 0 → #{i | u i ≠ 0} < 4 →
let d := if j.1 < 2 then 1 else (if j.1 - 2 < 2 then 2 else 3) - #{a | b (cs a) (j.1 - 2)} - #{m | 2 ≤ m.1 ∧ u m ≠ 0}
0 < d → d * X u ≤ ∑ v, ((if update v j 0 = u ∧ let x := (v j).1
(if j.1 < 2 then x = 17 + j.1 else x ≤ 16 ∧ b (x - 1) (j.1 - 2)) then 1 else 0) +
#{p | p ≠ j ∧ v p ≠ 0 ∧ v j ≠ 0 ∧ update (update v j 0) p (v j) = u}) * X v) →
0 < ∑ u, (X u : ℤ) * ∑ σ : Fin 5 → Fin 7,
if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
let g r := (u ↑((σ r).1 - 1)).1
let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !b (cE (g p.1)) p.2.1
(∑ l ∈ ((univ : Finset {l : List _ // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
| [] => ∑ p ∈ L.toFinset, (w p.1 (if σ p.1 = 0 then p.2.1 else 4 + (σ p.1).1) : ℤ)
| [p] => -(w p.2 (if σ p.1 = 0 then p.1.1 else if g p.1 ≤ 16 then 7 + p.2.1 else g p.1 - 12) : ℤ)
| _ => 0) +
∑ r, let m := (σ r).1; if 0 < m ∧ m ≤ 2 ∧ u = update (0 : Fin 6 → Fin 19) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0 else 0

/-- Finite LP discharging for `Q1` (`s = 1`, 36 column pairs). -/
def H2 : Prop :=
let b := Nat.testBit
let e5 (x y : Fin 5) := y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)
∀ cs : Fin 2 → ℕ, (∀ a, cs a < 16 ∧ b (cs a) 1) → Monotone cs →
let cE (e : ℕ) := if e ≤ 16 then e - 1 else cs ↑(e - 17)
let okP (j : Fin 6) (r : Fin 5) := j.1 ≠ 3 ∧ r.1 < 4 ∧ if j.1 < 2 then b (cs ↑j.1) r.1 else j.1 = 2 + r.1
∃ w : Fin 5 → ℕ → ℕ, (∀ x y, !e5 x y → w x y.1 = 0) ∧ (∀ r j, ¬okP j r → w r (5 + j.1) = 0) ∧
∀ X : (Fin 6 → Fin 19) → ℕ,
(∀ u, (u ↑3 ≠ 0 ∨ 4 < #{j | u j ≠ 0} ∨ ∃ i, let x := (u i).1; x ≠ 0 ∧ (x ≤ 16 ∧ b (x - 1) 1 ∨
17 ≤ x ∧ ((∃ j, j ≠ i ∧ u i = u j) ∨ x ≠ 17 + i.1 ∧ u ↑(x - 17) ≠ 0))) → X u = 0) → 0 < X 0 →
(∀ u j, j.1 ≠ 3 → u j = 0 → #{i | u i ≠ 0} < 4 →
let d := if j.1 < 2 then 1 else (if j.1 - 2 < 2 then 2 else 3) - #{a | b (cs a) (j.1 - 2)} - #{m | 2 ≤ m.1 ∧ u m ≠ 0}
0 < d → d * X u ≤ ∑ v, ((if update v j 0 = u ∧ let x := (v j).1
(if j.1 < 2 then x = 17 + j.1 else x ≤ 16 ∧ b (x - 1) (j.1 - 2)) then 1 else 0) +
#{p | p ≠ j ∧ v p ≠ 0 ∧ v j ≠ 0 ∧ update (update v j 0) p (v j) = u}) * X v) →
0 < ∑ u, (X u : ℤ) * ∑ σ : Fin 5 → Fin 7,
if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
let g r := (u ↑((σ r).1 - 1)).1
let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !b (cE (g p.1)) p.2.1
(∑ l ∈ ((univ : Finset {l : List _ // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
| [] => ∑ p ∈ L.toFinset, (w p.1 (if σ p.1 = 0 then p.2.1 else 4 + (σ p.1).1) : ℤ)
| [p] => -(w p.2 (if σ p.1 = 0 then p.1.1 else if g p.1 ≤ 16 then 7 + p.2.1 else g p.1 - 12) : ℤ)
| _ => 0) +
∑ r, let m := (σ r).1; if 0 < m ∧ m ≤ 2 ∧ u = update (0 : Fin 6 → Fin 19) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0 else 0

section MainProof

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H2_R1.H4 := by
  intro h1 h2 s cs hs hcs hmono
  rcases hs with rfl | rfl
  · exact h1 cs hcs hmono
  · exact h2 cs hcs hmono

end MainProof

end OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H2_R1_H4_R1
