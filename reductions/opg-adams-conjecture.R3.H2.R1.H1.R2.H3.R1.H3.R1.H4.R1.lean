import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1
import Mathlib

/-!
# Split `Q3` Finite LP (`s : Fin 4`) into `Q3_0`, `Q3_1`, `Q3_2`, `Q3_3` (`120` triples each)
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1

open Classical Finset Function Fin.NatCast

/-- Finite LP discharging for `Q3_0` (`s = 0`, 120 column triples). -/
def H1 : Prop :=
let b := Nat.testBit
let e5 (x y : Fin 5) := y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)
∀ cs : Fin 3 → ℕ, (∀ a, cs a < 16 ∧ b (cs a) 0) → Monotone cs →
let cE (e : ℕ) := if e ≤ 16 then e - 1 else cs ↑(e - 17)
let okP (j : Fin 7) (r : Fin 5) := j.1 ≠ 3 ∧ r.1 < 4 ∧ if j.1 < 3 then b (cs ↑j.1) r.1 else j.1 = 3 + r.1
∃ w : Fin 5 → ℕ → ℕ, (∀ x y, !e5 x y → w x y.1 = 0) ∧ (∀ r j, ¬okP j r → w r (5 + j.1) = 0) ∧
∀ X : (Fin 7 → Fin 20) → ℕ,
(∀ u, (u ↑3 ≠ 0 ∨ 4 < #{j | u j ≠ 0} ∨ ∃ i, let x := (u i).1; x ≠ 0 ∧ (x ≤ 16 ∧ b (x - 1) 0 ∨
17 ≤ x ∧ ((∃ j, j ≠ i ∧ u i = u j) ∨ x ≠ 17 + i.1 ∧ u ↑(x - 17) ≠ 0))) → X u = 0) → 0 < X 0 →
(∀ u j, j.1 ≠ 3 → u j = 0 → #{i | u i ≠ 0} < 4 →
let d := if j.1 < 3 then 1 else 3 - #{a | b (cs a) (j.1 - 3)} - #{m | 3 ≤ m.1 ∧ u m ≠ 0}
0 < d → d * X u ≤ ∑ v, ((if update v j 0 = u ∧ let x := (v j).1
(if j.1 < 3 then x = 17 + j.1 else x ≤ 16 ∧ b (x - 1) (j.1 - 3)) then 1 else 0) +
#{p | p ≠ j ∧ v p ≠ 0 ∧ v j ≠ 0 ∧ update (update v j 0) p (v j) = u}) * X v) →
(∀ u j, 17 ≤ (u j).1 → (u j).1 ≠ 17 + j.1 →
X u ≤ ∑ v, (if v j ≠ 0 ∧ v j ≠ u j ∧ update v j (u j) = u then 1 else 0) * X v) →
0 < ∑ u, (X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
let g r := (u ↑((σ r).1 - 1)).1
let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !b (cE (g p.1)) p.2.1
(∑ l ∈ ((univ : Finset {l : List _ // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
| [] => ∑ p ∈ L.toFinset, (w p.1 (if σ p.1 = 0 then p.2.1 else 4 + (σ p.1).1) : ℤ)
| [p] => -(w p.2 (if σ p.1 = 0 then p.1.1 else if g p.1 ≤ 16 then 8 + p.2.1 else g p.1 - 12) : ℤ)
| _ => 0) +
∑ r, let m := (σ r).1; if 0 < m ∧ m ≤ 3 ∧ u = update (0 : Fin 7 → Fin 20) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0 else 0

/-- Finite LP discharging for `Q3_1` (`s = 1`, 120 column triples). -/
def H2 : Prop :=
let b := Nat.testBit
let e5 (x y : Fin 5) := y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)
∀ cs : Fin 3 → ℕ, (∀ a, cs a < 16 ∧ b (cs a) 1) → Monotone cs →
let cE (e : ℕ) := if e ≤ 16 then e - 1 else cs ↑(e - 17)
let okP (j : Fin 7) (r : Fin 5) := j.1 ≠ 4 ∧ r.1 < 4 ∧ if j.1 < 3 then b (cs ↑j.1) r.1 else j.1 = 3 + r.1
∃ w : Fin 5 → ℕ → ℕ, (∀ x y, !e5 x y → w x y.1 = 0) ∧ (∀ r j, ¬okP j r → w r (5 + j.1) = 0) ∧
∀ X : (Fin 7 → Fin 20) → ℕ,
(∀ u, (u ↑4 ≠ 0 ∨ 4 < #{j | u j ≠ 0} ∨ ∃ i, let x := (u i).1; x ≠ 0 ∧ (x ≤ 16 ∧ b (x - 1) 1 ∨
17 ≤ x ∧ ((∃ j, j ≠ i ∧ u i = u j) ∨ x ≠ 17 + i.1 ∧ u ↑(x - 17) ≠ 0))) → X u = 0) → 0 < X 0 →
(∀ u j, j.1 ≠ 4 → u j = 0 → #{i | u i ≠ 0} < 4 →
let d := if j.1 < 3 then 1 else 3 - #{a | b (cs a) (j.1 - 3)} - #{m | 3 ≤ m.1 ∧ u m ≠ 0}
0 < d → d * X u ≤ ∑ v, ((if update v j 0 = u ∧ let x := (v j).1
(if j.1 < 3 then x = 17 + j.1 else x ≤ 16 ∧ b (x - 1) (j.1 - 3)) then 1 else 0) +
#{p | p ≠ j ∧ v p ≠ 0 ∧ v j ≠ 0 ∧ update (update v j 0) p (v j) = u}) * X v) →
(∀ u j, 17 ≤ (u j).1 → (u j).1 ≠ 17 + j.1 →
X u ≤ ∑ v, (if v j ≠ 0 ∧ v j ≠ u j ∧ update v j (u j) = u then 1 else 0) * X v) →
0 < ∑ u, (X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
let g r := (u ↑((σ r).1 - 1)).1
let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !b (cE (g p.1)) p.2.1
(∑ l ∈ ((univ : Finset {l : List _ // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
| [] => ∑ p ∈ L.toFinset, (w p.1 (if σ p.1 = 0 then p.2.1 else 4 + (σ p.1).1) : ℤ)
| [p] => -(w p.2 (if σ p.1 = 0 then p.1.1 else if g p.1 ≤ 16 then 8 + p.2.1 else g p.1 - 12) : ℤ)
| _ => 0) +
∑ r, let m := (σ r).1; if 0 < m ∧ m ≤ 3 ∧ u = update (0 : Fin 7 → Fin 20) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0 else 0

/-- Finite LP discharging for `Q3_2` (`s = 2`, 120 column triples). -/
def H3 : Prop :=
let b := Nat.testBit
let e5 (x y : Fin 5) := y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)
∀ cs : Fin 3 → ℕ, (∀ a, cs a < 16 ∧ b (cs a) 2) → Monotone cs →
let cE (e : ℕ) := if e ≤ 16 then e - 1 else cs ↑(e - 17)
let okP (j : Fin 7) (r : Fin 5) := j.1 ≠ 5 ∧ r.1 < 4 ∧ if j.1 < 3 then b (cs ↑j.1) r.1 else j.1 = 3 + r.1
∃ w : Fin 5 → ℕ → ℕ, (∀ x y, !e5 x y → w x y.1 = 0) ∧ (∀ r j, ¬okP j r → w r (5 + j.1) = 0) ∧
∀ X : (Fin 7 → Fin 20) → ℕ,
(∀ u, (u ↑5 ≠ 0 ∨ 4 < #{j | u j ≠ 0} ∨ ∃ i, let x := (u i).1; x ≠ 0 ∧ (x ≤ 16 ∧ b (x - 1) 2 ∨
17 ≤ x ∧ ((∃ j, j ≠ i ∧ u i = u j) ∨ x ≠ 17 + i.1 ∧ u ↑(x - 17) ≠ 0))) → X u = 0) → 0 < X 0 →
(∀ u j, j.1 ≠ 5 → u j = 0 → #{i | u i ≠ 0} < 4 →
let d := if j.1 < 3 then 1 else 3 - #{a | b (cs a) (j.1 - 3)} - #{m | 3 ≤ m.1 ∧ u m ≠ 0}
0 < d → d * X u ≤ ∑ v, ((if update v j 0 = u ∧ let x := (v j).1
(if j.1 < 3 then x = 17 + j.1 else x ≤ 16 ∧ b (x - 1) (j.1 - 3)) then 1 else 0) +
#{p | p ≠ j ∧ v p ≠ 0 ∧ v j ≠ 0 ∧ update (update v j 0) p (v j) = u}) * X v) →
(∀ u j, 17 ≤ (u j).1 → (u j).1 ≠ 17 + j.1 →
X u ≤ ∑ v, (if v j ≠ 0 ∧ v j ≠ u j ∧ update v j (u j) = u then 1 else 0) * X v) →
0 < ∑ u, (X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
let g r := (u ↑((σ r).1 - 1)).1
let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !b (cE (g p.1)) p.2.1
(∑ l ∈ ((univ : Finset {l : List _ // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
| [] => ∑ p ∈ L.toFinset, (w p.1 (if σ p.1 = 0 then p.2.1 else 4 + (σ p.1).1) : ℤ)
| [p] => -(w p.2 (if σ p.1 = 0 then p.1.1 else if g p.1 ≤ 16 then 8 + p.2.1 else g p.1 - 12) : ℤ)
| _ => 0) +
∑ r, let m := (σ r).1; if 0 < m ∧ m ≤ 3 ∧ u = update (0 : Fin 7 → Fin 20) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0 else 0

/-- Finite LP discharging for `Q3_3` (`s = 3`, 120 column triples). -/
def H4 : Prop :=
let b := Nat.testBit
let e5 (x y : Fin 5) := y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)
∀ cs : Fin 3 → ℕ, (∀ a, cs a < 16 ∧ b (cs a) 3) → Monotone cs →
let cE (e : ℕ) := if e ≤ 16 then e - 1 else cs ↑(e - 17)
let okP (j : Fin 7) (r : Fin 5) := j.1 ≠ 6 ∧ r.1 < 4 ∧ if j.1 < 3 then b (cs ↑j.1) r.1 else j.1 = 3 + r.1
∃ w : Fin 5 → ℕ → ℕ, (∀ x y, !e5 x y → w x y.1 = 0) ∧ (∀ r j, ¬okP j r → w r (5 + j.1) = 0) ∧
∀ X : (Fin 7 → Fin 20) → ℕ,
(∀ u, (u ↑6 ≠ 0 ∨ 4 < #{j | u j ≠ 0} ∨ ∃ i, let x := (u i).1; x ≠ 0 ∧ (x ≤ 16 ∧ b (x - 1) 3 ∨
17 ≤ x ∧ ((∃ j, j ≠ i ∧ u i = u j) ∨ x ≠ 17 + i.1 ∧ u ↑(x - 17) ≠ 0))) → X u = 0) → 0 < X 0 →
(∀ u j, j.1 ≠ 6 → u j = 0 → #{i | u i ≠ 0} < 4 →
let d := if j.1 < 3 then 1 else 3 - #{a | b (cs a) (j.1 - 3)} - #{m | 3 ≤ m.1 ∧ u m ≠ 0}
0 < d → d * X u ≤ ∑ v, ((if update v j 0 = u ∧ let x := (v j).1
(if j.1 < 3 then x = 17 + j.1 else x ≤ 16 ∧ b (x - 1) (j.1 - 3)) then 1 else 0) +
#{p | p ≠ j ∧ v p ≠ 0 ∧ v j ≠ 0 ∧ update (update v j 0) p (v j) = u}) * X v) →
(∀ u j, 17 ≤ (u j).1 → (u j).1 ≠ 17 + j.1 →
X u ≤ ∑ v, (if v j ≠ 0 ∧ v j ≠ u j ∧ update v j (u j) = u then 1 else 0) * X v) →
0 < ∑ u, (X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
let g r := (u ↑((σ r).1 - 1)).1
let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !b (cE (g p.1)) p.2.1
(∑ l ∈ ((univ : Finset {l : List _ // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
| [] => ∑ p ∈ L.toFinset, (w p.1 (if σ p.1 = 0 then p.2.1 else 4 + (σ p.1).1) : ℤ)
| [p] => -(w p.2 (if σ p.1 = 0 then p.1.1 else if g p.1 ≤ 16 then 8 + p.2.1 else g p.1 - 12) : ℤ)
| _ => 0) +
∑ r, let m := (σ r).1; if 0 < m ∧ m ≤ 3 ∧ u = update (0 : Fin 7 → Fin 20) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0 else 0

section MainProof

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 s cs hcs hmono
  fin_cases s
  · exact h1 cs hcs hmono
  · exact h2 cs hcs hmono
  · exact h3 cs hcs hmono
  · exact h4 cs hcs hmono

end MainProof

end OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1
