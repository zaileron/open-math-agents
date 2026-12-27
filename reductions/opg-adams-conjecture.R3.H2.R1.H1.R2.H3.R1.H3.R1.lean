import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1
import Mathlib

/-!
# Three-Name Type-Q (`Q3`, `s : Fin 4`, floors `(3, 3, 3, 3)`) Separation into Graph Bounds and Finite LP

Decouples `OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1.H3` into:
- `H1`: graph-side geometric support, empty positivity, and transfer inequalities (`h6`);
- `H2`: graph-side core-arc gain bound (`h5` on the 10 core arcs of `{h₀, h₁, h₂, h₃, v}`);
- `H3`: graph-side boundary-class pair-arc gain bound (`h5` on named and ordinary pair classes);
- `H4`: pure finite LP discharging over all valid column multisets for `Q3`.
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1

open Classical Finset Function Fin.NatCast
open OMA.S_opg_adams_conjecture (cycles reverse)

/-- Graph-side transfer inequalities (`h6`), geometric support, and empty positivity for `Q3`. -/
def H1 : Prop :=
  let b := Nat.testBit
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop), (∀ i, ¬R i i) → (∀ i j, i ≠ j → (R i j ↔ ¬R j i)) →
  ∀ (v : Fin n) (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) → (∀ x, R v x ↔ ∃ i, x = h i) →
  ∀ (s : Fin 4) (nm : Fin 3 ↪ Fin n), (∀ i j : Fin 4, R (h i) (h j) ↔ (i.1 + 1) % 4 = j.1 ∨ i.1 + 2 = j.1) →
  let K := insert v (univ.image h)
  let col x := ∑ i : Fin 4, if R (h i) x then 2 ^ i.1 else 0
  let cs a := col (nm a)
  (∀ x, (x ∉ K ∧ R (h s) x) ↔ ∃ a, x = nm a) → Monotone cs → (∀ i, 3 ≤ #{x | x ∉ K ∧ R (h i) x}) →
  let enc z := if hx : ∃ a, z = nm a then 17 + (choose hx).1 else 1 + col z
  let X (u : Fin 7 → Fin 20) : ℕ := {r : Fin 7 → List (Fin n) | #{j | r j ≠ []} ≤ 4 ∧
  (∀ i j, i ≠ j → (r i).Disjoint (r j)) ∧ ∀ j, if u j = 0 then r j = [] else (r j).Nodup ∧ (∀ x ∈ r j, x ∉ K) ∧ (r j).IsChain R ∧
  (∃ x ∈ (r j).head?, if j.1 < 3 then x = nm ↑j.1 else R (h ↑(j.1 - 3)) x ∧ ∀ a, x ≠ nm a) ∧
  ∃ z ∈ (r j).getLast?, enc z = (u j).1}.ncard
  (∀ u, (u ↑(3 + s.1) ≠ 0 ∨ 4 < #{j | u j ≠ 0} ∨ ∃ i, let x := (u i).1; x ≠ 0 ∧ (x ≤ 16 ∧ b (x - 1) s.1 ∨
  17 ≤ x ∧ ((∃ j, j ≠ i ∧ u i = u j) ∨ x ≠ 17 + i.1 ∧ u ↑(x - 17) ≠ 0))) → X u = 0) ∧ 0 < X 0 ∧
  (∀ u j, j.1 ≠ 3 + s.1 → u j = 0 → #{i | u i ≠ 0} < 4 →
  let d := if j.1 < 3 then 1 else (3) - #{a | b (cs a) (j.1 - 3)} - #{m | 3 ≤ m.1 ∧ u m ≠ 0}
  0 < d → d * X u ≤ ∑ w, ((if update w j 0 = u ∧ let x := (w j).1
  (if j.1 < 3 then x = 17 + j.1 else x ≤ 16 ∧ b (x - 1) (j.1 - 3)) then 1 else 0) +
  #{p | p ≠ j ∧ w p ≠ 0 ∧ w j ≠ 0 ∧ update (update w j 0) p (w j) = u}) * X w) ∧
  (∀ u j, 17 ≤ (u j).1 → (u j).1 ≠ 17 + j.1 →
  X u ≤ ∑ w, (if w j ≠ 0 ∧ w j ≠ u j ∧ update w j (u j) = u then 1 else 0) * X w)

/-- Graph-side core-arc gain bound (`h5` on the 10 core arcs) for `Q3`. -/
def H2 : Prop :=
  let b := Nat.testBit
  let e5 (x y : Fin 5) := y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop), (∀ i, ¬R i i) → (∀ i j, i ≠ j → (R i j ↔ ¬R j i)) →
  ∀ (v : Fin n) (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) → (∀ x, R v x ↔ ∃ i, x = h i) →
  ∀ (s : Fin 4) (nm : Fin 3 ↪ Fin n), (∀ i j, R (h i) (h j) ↔ e5 i.castSucc j.castSucc) →
  let K := insert v (univ.image h)
  let col x := ∑ i : Fin 4, if R (h i) x then 2 ^ i.1 else 0
  let cs a := col (nm a)
  (∀ x, (x ∉ K ∧ R (h s) x) ↔ ∃ a, x = nm a) → Monotone cs →
  let enc z := if hx : ∃ a, z = nm a then 17 + (choose hx).1 else 1 + col z
  let cE (e : ℕ) := if e ≤ 16 then e - 1 else cs ↑(e - 17)
  let okP (j : Fin 7) (r : Fin 5) := j.1 ≠ 3 + s.1 ∧ r.1 < 4 ∧ if j.1 < 3 then b (cs ↑j.1) r.1 else j.1 = 3 + r.1
  let X (u : Fin 7 → Fin 20) : ℕ := {r : Fin 7 → List (Fin n) | #{j | r j ≠ []} ≤ 4 ∧
  (∀ i j, i ≠ j → (r i).Disjoint (r j)) ∧ ∀ j, if u j = 0 then r j = [] else (r j).Nodup ∧ (∀ x ∈ r j, x ∉ K) ∧ (r j).IsChain R ∧
  (∃ x ∈ (r j).head?, if j.1 < 3 then x = nm ↑j.1 else R (h ↑(j.1 - 3)) x ∧ ∀ a, x ≠ nm a) ∧
  ∃ z ∈ (r j).getLast?, enc z = (u j).1}.ncard
  let v5 (x : Fin 5) := if x = 4 then v else h ↑x.1
  ∀ x y : Fin 5, e5 x y →
  (∑ u, (X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
  if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
  let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !b (cE (u ↑((σ p.1).1 - 1)).1) p.2.1
  ∑ l ∈ ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
  let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
  | [] => if (x, y) ∈ L ∧ σ x = 0 then 1 else 0
  | [p] => if p = (y, x) ∧ σ y = 0 then -1 else 0
  | _ => 0 else 0) ≤ ((cycles R).ncard : ℤ) - (cycles (reverse R (v5 x) (v5 y))).ncard

/-- Graph-side pair-arc boundary-class gain bound (`h5` on pair classes) for `Q3`. -/
def H3 : Prop :=
let b := Nat.testBit
let e5 (x y : Fin 5) := y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)
∀ (n : ℕ) (R : Fin n → Fin n → Prop), (∀ i, ¬R i i) → (∀ i j, i ≠ j → (R i j ↔ ¬R j i)) →
∀ v (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) → (∀ x, R v x ↔ ∃ i, x = h i) →
∀ (s : Fin 4) (nm : Fin 3 ↪ Fin n), (∀ i j, R (h i) (h j) ↔ e5 i.castSucc j.castSucc) →
let K := insert v (univ.image h)
let col x := ∑ i : Fin 4, if R (h i) x then 2 ^ i.1 else 0
let cs a := col (nm a)
(∀ x, x ∉ K ∧ R (h s) x ↔ ∃ a, x = nm a) → Monotone cs →
let enc z := if hx : ∃ a, z = nm a then 17 + (choose hx).1 else 1 + col z
let cE (e : ℕ) := if e ≤ 16 then e - 1 else cs ↑(e - 17)
let okP (j : Fin 7) (r : Fin 5) := j.1 ≠ 3 + s.1 ∧ r.1 < 4 ∧ if j.1 < 3 then b (cs ↑j.1) r.1 else j.1 = 3 + r.1
let el (j : Fin 7) x := x ∉ K ∧ if j.1 < 3 then x = nm ↑j.1 else R (h ↑(j.1 - 3)) x ∧ ∀ a, x ≠ nm a
let X (u : Fin 7 → Fin 20) := {r : Fin 7 → List (Fin n) | #{j | r j ≠ []} ≤ 4 ∧
(∀ i j, i ≠ j → (r i).Disjoint (r j)) ∧ ∀ j, let q := r j; if u j = 0 then q = [] else q.Nodup ∧ (∀ x ∈ q, x ∉ K) ∧ q.IsChain R ∧
(∃ x ∈ q.head?, el j x) ∧ ∃ z ∈ q.getLast?, enc z = (u j).1}.ncard
∀ j r, okP j r →
(∑ u, (X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
if (∀ i, #{t | σ t = i.succ} = if u i ≠ 0 then 1 else 0) ∧ (∀ t i, σ t = i.succ → okP i t) then
let g t := (u ↑((σ t).1 - 1)).1
let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !b (cE (g p.1)) p.2.1
(∑ l ∈ ((univ : Finset {l : List _ // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ ∀ t, σ t ≠ 0 → t ∈ l,
match (l.zip (l.rotate 1)).filter (!ok ·) with
| [] => if σ r = j.succ then 1 else 0
| [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0
| _ => 0) + if j.1 < 3 ∧ u = update (0 : Fin 7 → Fin 20) j ↑(17 + j.1) ∧ σ r = j.succ then 1 else 0 else 0) ≤
∑ x ∈ univ.filter (el j), (((cycles R).ncard : ℤ) - (cycles (reverse R (h ↑r.1) x)).ncard)

/-- Pure finite LP discharging inequality across all `Q3` column multisets. -/
def H4 : Prop :=
let b := Nat.testBit
let e5 (x y : Fin 5) := y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)
∀ (s : Fin 4) (cs : Fin 3 → ℕ), (∀ a, cs a < 16 ∧ b (cs a) s.1) → Monotone cs →
let cE (e : ℕ) := if e ≤ 16 then e - 1 else cs ↑(e - 17)
let okP (j : Fin 7) (r : Fin 5) := j.1 ≠ 3 + s.1 ∧ r.1 < 4 ∧ if j.1 < 3 then b (cs ↑j.1) r.1 else j.1 = 3 + r.1
∃ w : Fin 5 → ℕ → ℕ, (∀ x y, !e5 x y → w x y.1 = 0) ∧ (∀ r j, ¬okP j r → w r (5 + j.1) = 0) ∧
∀ X : (Fin 7 → Fin 20) → ℕ,
(∀ u, (u ↑(3 + s.1) ≠ 0 ∨ 4 < #{j | u j ≠ 0} ∨ ∃ i, let x := (u i).1; x ≠ 0 ∧ (x ≤ 16 ∧ b (x - 1) s.1 ∨
17 ≤ x ∧ ((∃ j, j ≠ i ∧ u i = u j) ∨ x ≠ 17 + i.1 ∧ u ↑(x - 17) ≠ 0))) → X u = 0) → 0 < X 0 →
(∀ u j, j.1 ≠ 3 + s.1 → u j = 0 → #{i | u i ≠ 0} < 4 →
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

private theorem e5_cast_iff (i j : Fin 4) :
    ((i.1 + 1) % 4 = j.1 ∨ i.1 + 2 = j.1) ↔ (j.castSucc != 4 && (i.castSucc == 4 || (i.castSucc.1 + 1) % 4 == j.castSucc.1 || i.castSucc.1 + 2 == j.castSucc.1)) = true := by
  fin_cases i <;> fin_cases j <;> decide

private theorem col_lt_16 {n : ℕ} (R : Fin n → Fin n → Prop) (h : Fin 4 ↪ Fin n) (x : Fin n) :
    (∑ i : Fin 4, if R (h i) x then 2 ^ i.1 else 0) < 16 := by
  have h3 : (3 : Fin 4).1 = 3 := rfl
  rw [Fin.sum_univ_four]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]; split_ifs <;> decide

private theorem col_testBit_iff {n : ℕ} (R : Fin n → Fin n → Prop) (h : Fin 4 ↪ Fin n) (x : Fin n) (i : Fin 4) :
    Nat.testBit (∑ m : Fin 4, if R (h m) x then 2 ^ m.1 else 0) i.1 = true ↔ R (h i) x := by
  rw [Fin.sum_univ_four]
  fin_cases i <;> by_cases h0 : R (h 0) x <;> by_cases h1 : R (h 1) x <;>
    by_cases h2 : R (h 2) x <;> by_cases h3 : R (h 3) x <;> simp [h0, h1, h2, h3] <;> decide

private theorem mem_zip_rotate_fst_unique {α : Type*} {l : List α} (hnd : l.Nodup) (hne : l ≠ [])
    {a : α} (ha : a ∈ l) : ∃! b : α, (a, b) ∈ l.zip (l.rotate 1) := by
  have hlen : l.length = (l.rotate 1).length := by simp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  refine ⟨(l.rotate 1)[i]'(hlen ▸ hi), ?_, ?_⟩
  · dsimp only
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  · intro b hb
    rw [List.mem_iff_getElem] at hb
    obtain ⟨j, hj, heq⟩ := hb
    simp only [List.length_zip, hlen, min_self] at hj
    simp only [List.getElem_zip, Prod.mk.injEq] at heq
    have hij : j = i := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnd)
      (a₁ := ⟨j, hlen ▸ hj⟩) (a₂ := ⟨i, hi⟩) (by simpa using heq.1))
    subst hij
    exact heq.2.symm

private theorem pull_sum {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → β → ℤ) (f : γ → α → β → ℤ) :
    (∑ x ∈ A, ∑ y ∈ B, a x y * ∑ l ∈ C, f l x y) = ∑ l ∈ C, ∑ x ∈ A, ∑ y ∈ B, a x y * f l x y := by
  symm
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]

private theorem factor_sum {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ) (c : ℤ)
    (a : α → β → ℤ) (f : γ → α → β → ℤ) :
    (∑ x ∈ A, ∑ y ∈ B, a x y * (c * ∑ l ∈ C, f l x y)) =
      c * ∑ l ∈ C, ∑ x ∈ A, ∑ y ∈ B, a x y * f l x y := by
  rw [← pull_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem exists_sorted_nm {n : ℕ} (R : Fin n → Fin n → Prop) (v : Fin n) (h : Fin 4 ↪ Fin n)
    (s : Fin 4) (hds : #{x | x ∉ insert v (univ.image h) ∧ R (h s) x} = 3) :
    let K := insert v (univ.image h)
    let col x := ∑ i : Fin 4, if R (h i) x then 2 ^ i.1 else 0
    ∃ nm : Fin 3 ↪ Fin n, (∀ x, (x ∉ K ∧ R (h s) x) ↔ ∃ a, x = nm a) ∧ Monotone (fun a => col (nm a)) := by
  intro K col
  let S : Finset (Fin n) := univ.filter fun x => x ∉ K ∧ R (h s) x
  let r : Fin n → Fin n → Prop := fun x y => col x < col y ∨ col x = col y ∧ x.1 ≤ y.1
  haveI : IsTrans (Fin n) r := ⟨fun a b c hab hbc => by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, le_trans h1' h2'⟩⟩
  haveI : Std.Total r := ⟨fun a b => by
    by_cases hlt : col a < col b
    · exact Or.inl (Or.inl hlt)
    · by_cases heq : col a = col b
      · rcases le_total a.1 b.1 with hle | hle
        · exact Or.inl (Or.inr ⟨heq, hle⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)
      · exact Or.inr (Or.inl (by omega))⟩
  haveI : Std.Antisymm r := ⟨fun a b hab hba => by
    rcases hab with h1 | ⟨_, h1'⟩ <;> rcases hba with h2 | ⟨_, h2'⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · omega
    · omega
    · exact Fin.ext (le_antisymm h1' h2')⟩
  let sorted := S.sort r
  have hlen : sorted.length = 3 := (Finset.length_sort r).trans hds
  have hnd : sorted.Nodup := S.sort_nodup r
  let nm : Fin 3 ↪ Fin n :=
    ⟨fun a => sorted[a.1]'(by rw [hlen]; exact a.2), fun a b hab => by
      have hinj := List.nodup_iff_injective_getElem.1 hnd
      have hfin := hinj (a₁ := ⟨a.1, by rw [hlen]; exact a.2⟩) (a₂ := ⟨b.1, by rw [hlen]; exact b.2⟩) hab
      exact Fin.ext (Fin.mk.inj hfin)⟩
  refine ⟨nm, fun x => ?_, fun a b hab => ?_⟩
  · constructor
    · intro hx
      have hmem : x ∈ sorted := (Finset.mem_sort r).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      have hmem : nm a ∈ sorted := List.getElem_mem (by rw [hlen]; exact a.2)
      exact (Finset.mem_filter.1 ((Finset.mem_sort r).1 hmem)).2
  · by_cases heq : a = b
    · subst heq; exact le_refl _
    · have hlt : a.1 < b.1 := lt_of_le_of_ne hab (fun e => heq (Fin.ext e))
      have hpw := S.pairwise_sort r
      have hr := List.pairwise_iff_getElem.1 hpw a.1 b.1 (by rw [hlen]; exact a.2) (by rw [hlen]; exact b.2) hlt
      rcases hr with h1 | ⟨h1, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4 n R hirr htour v h hv hout s hind d hds hdf
  dsimp only [d] at hds hdf
  let K := insert v (univ.image h)
  let col x := ∑ i : Fin 4, if R (h i) x then 2 ^ i.1 else 0
  obtain ⟨nm, hnm_out, hmono⟩ := exists_sorted_nm R v h s hds
  let cs a := col (nm a)
  have hcs_valid : ∀ a, cs a < 16 ∧ Nat.testBit (cs a) s.1 = true := fun a =>
    ⟨col_lt_16 R h (nm a), (col_testBit_iff R h (nm a) s).2 ((hnm_out (nm a)).2 ⟨a, rfl⟩).2⟩
  have hind5 : ∀ i j : Fin 4, R (h i) (h j) ↔ (j.castSucc != 4 && (i.castSucc == 4 || (i.castSucc.1 + 1) % 4 == j.castSucc.1 || i.castSucc.1 + 2 == j.castSucc.1)) = true :=
    fun i j => (hind i j).trans (e5_cast_iff i j)
  obtain ⟨hsupp, hX0, hop0, hop2⟩ := h1 n R hirr htour v h hv hout s nm hind hnm_out hmono hdf
  obtain ⟨w, hwC, hwP, hpos_fn⟩ := h4 s cs hcs_valid hmono
  let enc z := if hx : ∃ a, z = nm a then 17 + (choose hx).1 else 1 + col z
  let el (j : Fin 7) x := x ∉ K ∧ if j.1 < 3 then x = nm ↑j.1 else R (h ↑(j.1 - 3)) x ∧ ∀ a, x ≠ nm a
  let X (u : Fin 7 → Fin 20) : ℕ := {r : Fin 7 → List (Fin n) | #{j | r j ≠ []} ≤ 4 ∧
    (∀ i j, i ≠ j → (r i).Disjoint (r j)) ∧ ∀ j, if u j = 0 then r j = [] else (r j).Nodup ∧ (∀ x ∈ r j, x ∉ K) ∧ (r j).IsChain R ∧
    (∃ x ∈ (r j).head?, if j.1 < 3 then x = nm ↑j.1 else R (h ↑(j.1 - 3)) x ∧ ∀ a, x ≠ nm a) ∧
    ∃ z ∈ (r j).getLast?, enc z = (u j).1}.ncard
  have hpos := hpos_fn X hsupp hX0 hop0 hop2
  let e5 (x y : Fin 5) := y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)
  let cE (e : ℕ) := if e ≤ 16 then e - 1 else cs ↑(e - 17)
  let okP (j : Fin 7) (r : Fin 5) := j.1 ≠ 3 + s.1 ∧ r.1 < 4 ∧ if j.1 < 3 then Nat.testBit (cs ↑j.1) r.1 else j.1 = 3 + r.1
  let v5 (x : Fin 5) := if x = 4 then v else h ↑x.1
  have hX_el : X = fun u : Fin 7 → Fin 20 => {r : Fin 7 → List (Fin n) | #{j | r j ≠ []} ≤ 4 ∧
      (∀ i j, i ≠ j → (r i).Disjoint (r j)) ∧ ∀ j, if u j = 0 then r j = [] else (r j).Nodup ∧ (∀ x ∈ r j, x ∉ K) ∧ (r j).IsChain R ∧
      (∃ x ∈ (r j).head?, el j x) ∧ ∃ z ∈ (r j).getLast?, enc z = (u j).1}.ncard := by
    funext u; dsimp only [X]; apply congrArg Set.ncard; ext r; simp only [Set.mem_setOf_eq, el]
    constructor <;> rintro ⟨h1r, h2r, h3r⟩ <;> refine ⟨h1r, h2r, fun j => ?_⟩
    · have hj := h3r j
      by_cases hu : u j = 0
      · rw [if_pos hu] at hj ⊢; exact hj
      · rw [if_neg hu] at hj ⊢
        rcases hj with ⟨a1, a2, a3, ⟨x, hxh, hxe⟩, a5⟩
        exact ⟨a1, a2, a3, ⟨x, hxh, a2 x (List.mem_of_head? hxh), hxe⟩, a5⟩
    · have hj := h3r j
      by_cases hu : u j = 0
      · rw [if_pos hu] at hj ⊢; exact hj
      · rw [if_neg hu] at hj ⊢
        rcases hj with ⟨a1, a2, a3, ⟨x, hxh, _, hxe⟩, a5⟩
        exact ⟨a1, a2, a3, ⟨x, hxh, hxe⟩, a5⟩
  have hcore_le : ∀ x y : Fin 5, e5 x y = true →
      (∑ u, (X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
        if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
          let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !Nat.testBit (cE (u ↑((σ p.1).1 - 1)).1) p.2.1
          ∑ l ∈ ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
            let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
            | [] => if (x, y) ∈ L ∧ σ x = 0 then 1 else 0
            | [p] => if p = (y, x) ∧ σ y = 0 then -1 else 0
            | _ => 0
        else 0) ≤ ((cycles R).ncard : ℤ) - (cycles (reverse R (v5 x) (v5 y))).ncard :=
    fun x y hxy => h2 n R hirr htour v h hv hout s nm hind5 hnm_out hmono x y hxy
  have hpair_le : ∀ j (r : Fin 5), okP j r →
      (∑ u, (X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
        if (∀ i, #{t | σ t = i.succ} = if u i ≠ 0 then 1 else 0) ∧ (∀ t i, σ t = i.succ → okP i t) then
          let g t := (u ↑((σ t).1 - 1)).1
          let ok (p : Fin 5 × Fin 5) := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !Nat.testBit (cE (g p.1)) p.2.1
          (∑ l ∈ ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ ∀ t, σ t ≠ 0 → t ∈ l,
            match (l.zip (l.rotate 1)).filter (!ok ·) with
            | [] => if σ r = j.succ then 1 else 0
            | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0
            | _ => 0) + if j.1 < 3 ∧ u = update (0 : Fin 7 → Fin 20) j ↑(17 + j.1) ∧ σ r = j.succ then 1 else 0
        else 0) ≤
      ∑ x ∈ univ.filter (el j), (((cycles R).ncard : ℤ) - (cycles (reverse R (h ↑r.1) x)).ncard) := by
    intro j r hok
    rw [hX_el]; exact h3 n R hirr htour v h hv hout s nm hind5 hnm_out hmono j r hok
  have hdecomp : ∀ u, (X u : ℤ) * (∑ σ : Fin 5 → Fin 8,
      if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
        let g r := (u ↑((σ r).1 - 1)).1
        let ok (p : Fin 5 × Fin 5) := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !Nat.testBit (cE (g p.1)) p.2.1
        (∑ l ∈ ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
          let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
          | [] => ∑ p ∈ L.toFinset, (w p.1 (if σ p.1 = 0 then p.2.1 else 4 + (σ p.1).1) : ℤ)
          | [p] => -(w p.2 (if σ p.1 = 0 then p.1.1 else if g p.1 ≤ 16 then 8 + p.2.1 else g p.1 - 12) : ℤ)
          | _ => 0) +
        ∑ r, let m := (σ r).1; if 0 < m ∧ m ≤ 3 ∧ u = update (0 : Fin 7 → Fin 20) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0
      else 0) =
      (∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * ((X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
        if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
          let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !Nat.testBit (cE (u ↑((σ p.1).1 - 1)).1) p.2.1
          ∑ l ∈ ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
            let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
            | [] => if (x, y) ∈ L ∧ σ x = 0 then 1 else 0
            | [p] => if p = (y, x) ∧ σ y = 0 then -1 else 0
            | _ => 0
        else 0)) +
      (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) * ((X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
        if (∀ i, #{t | σ t = i.succ} = if u i ≠ 0 then 1 else 0) ∧ (∀ t i, σ t = i.succ → okP i t) then
          let g t := (u ↑((σ t).1 - 1)).1
          let ok (p : Fin 5 × Fin 5) := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !Nat.testBit (cE (g p.1)) p.2.1
          (∑ l ∈ ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ ∀ t, σ t ≠ 0 → t ∈ l,
            match (l.zip (l.rotate 1)).filter (!ok ·) with
            | [] => if σ r = j.succ then 1 else 0
            | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0
            | _ => 0) + if j.1 < 3 ∧ u = update (0 : Fin 7 → Fin 20) j ↑(17 + j.1) ∧ σ r = j.succ then 1 else 0
        else 0)) := by
    intro u
    by_cases hXu : X u = 0
    · simp [hXu]
    have hfactor : ∀ (fC : Fin 5 → Fin 5 → (Fin 5 → Fin 8) → ℤ) (fP : Fin 7 → Fin 5 → (Fin 5 → Fin 8) → ℤ),
        (∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * ((X u : ℤ) * ∑ σ, fC x y σ)) +
        (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) * ((X u : ℤ) * ∑ σ, fP j r σ)) =
        (X u : ℤ) * ∑ σ : Fin 5 → Fin 8,
          ((∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * fC x y σ) +
           (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) * fP j r σ)) := by
      intro fC fP
      rw [Finset.sum_add_distrib, mul_add]
      exact congrArg₂ (· + ·) (factor_sum _ _ _ _ _ fun σ x y => fC x y σ) (factor_sum _ _ _ _ _ fun σ j r => fP j r σ)
    rw [hfactor]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : (∀ j : Fin 7, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r)
    · simp only [if_pos hσ]
      let g r := (u ↑((σ r).1 - 1)).1
      let ok (p : Fin 5 × Fin 5) := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !Nat.testBit (cE (g p.1)) p.2.1
      let W1 := ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l
      let W2 := ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ ∀ r, σ r ≠ 0 → r ∈ l
      have hfix : (∑ r : Fin 5, let m := (σ r).1; if 0 < m ∧ m ≤ 3 ∧ u = update (0 : Fin 7 → Fin 20) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0) =
          ∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) * (if j.1 < 3 ∧ u = update (0 : Fin 7 → Fin 20) j ↑(17 + j.1) ∧ σ r = j.succ then 1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        cases hsr : σ r using Fin.cases with
        | zero =>
          symm
          refine (Finset.sum_eq_zero fun j _ => ?_).trans ?_
          · rw [if_neg (fun hh => Fin.succ_ne_zero j hh.2.2.symm), mul_zero]
          · simp
        | succ j0 =>
          have hsum_j : (∑ j : Fin 7, (w r (5 + j.1) : ℤ) * (if j.1 < 3 ∧ u = update (0 : Fin 7 → Fin 20) j ↑(17 + j.1) ∧ j0.succ = j.succ then 1 else 0)) =
              if j0.1 < 3 ∧ u = update (0 : Fin 7 → Fin 20) j0 ↑(17 + j0.1) then (w r (5 + j0.1) : ℤ) else 0 := by
            rw [Finset.sum_eq_single j0]
            · simp
            · intro j _ hne; simp [Fin.succ_inj.not.2 hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_j]
          have hcast : (↑((j0.succ : Fin 8).1 - 1) : Fin 7) = j0 := by
            apply Fin.ext; simp [Nat.mod_eq_of_lt j0.2]
          have h16 : (16 + (j0.succ : Fin 8).1 : ℕ) = 17 + j0.1 := by rw [Fin.val_succ]; omega
          have h4' : 4 + (j0.succ : Fin 8).1 = 5 + j0.1 := by rw [Fin.val_succ]; omega
          have hpos_j : 0 < (j0.succ : Fin 8).1 := by rw [Fin.val_succ]; omega
          have hle_j : (j0.succ : Fin 8).1 ≤ 3 ↔ j0.1 < 3 := by rw [Fin.val_succ]; omega
          dsimp only
          rw [hcast, h16, h4']
          exact if_congr ⟨fun hh => ⟨hle_j.1 hh.2.1, hh.2.2⟩, fun hh => ⟨hpos_j, hle_j.2 hh.1, hh.2⟩⟩ rfl rfl
      change (∑ l ∈ W1, match (l.zip (l.rotate 1)).filter (!ok ·) with
            | [] => ∑ p ∈ (l.zip (l.rotate 1)).toFinset, (w p.1 (if σ p.1 = 0 then p.2.1 else 4 + (σ p.1).1) : ℤ)
            | [p] => -(w p.2 (if σ p.1 = 0 then p.1.1 else if g p.1 ≤ 16 then 8 + p.2.1 else g p.1 - 12) : ℤ)
            | _ => 0) +
          (∑ r : Fin 5, let m := (σ r).1; if 0 < m ∧ m ≤ 3 ∧ u = update (0 : Fin 7 → Fin 20) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0) =
          (∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * ∑ l ∈ W1,
            let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
            | [] => if (x, y) ∈ L ∧ σ x = 0 then 1 else 0
            | [p] => if p = (y, x) ∧ σ y = 0 then -1 else 0
            | _ => 0) +
          (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) *
            ((∑ l ∈ W2, match (l.zip (l.rotate 1)).filter (!ok ·) with
              | [] => if σ r = j.succ then 1 else 0
              | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0
              | _ => 0) + if j.1 < 3 ∧ u = update (0 : Fin 7 → Fin 20) j ↑(17 + j.1) ∧ σ r = j.succ then 1 else 0))
      by_cases hu0 : u = 0
      · have hσ0 : ∀ r : Fin 5, σ r = 0 := fun r => by
          cases hsr : σ r using Fin.cases with
          | zero => rfl
          | succ j =>
            have hc := hσ.1 j
            rw [hu0] at hc
            simp only [Pi.zero_apply, ne_eq, not_true_eq_false, ↓reduceIte] at hc
            have hmem : r ∈ univ.filter (fun t => σ t = j.succ) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hsr⟩
            exact absurd (Finset.card_pos.2 ⟨r, hmem⟩) (by omega)
        have hpair_zero : (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) *
            ((∑ l ∈ W2, match (l.zip (l.rotate 1)).filter (!ok ·) with
              | [] => if σ r = j.succ then 1 else 0
              | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0
              | _ => 0) + if j.1 < 3 ∧ u = update (0 : Fin 7 → Fin 20) j ↑(17 + j.1) ∧ σ r = j.succ then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_
          have hne : σ r ≠ j.succ := by rw [hσ0 r]; exact Fin.succ_ne_zero j |>.symm
          have hsum0 : (∑ l ∈ W2, match (l.zip (l.rotate 1)).filter (!ok ·) with
              | [] => if σ r = j.succ then 1 else 0
              | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0
              | _ => 0) = 0 := by
            refine Finset.sum_eq_zero fun l _ => ?_
            cases (l.zip (l.rotate 1)).filter (!ok ·) with
            | nil => simp [hne]
            | cons p ps => cases ps with | nil => simp [hσ0 p.1] | cons _ _ => rfl
          rw [hsum0, if_neg (fun hh => hne hh.2.2), add_zero, mul_zero]
        have hfix0 : (∑ r : Fin 5, let m := (σ r).1; if 0 < m ∧ m ≤ 3 ∧ u = update (0 : Fin 7 → Fin 20) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [hσ0 r]
        rw [hpair_zero, hfix0, add_zero, add_zero]
        have hpull : (∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * ∑ l ∈ W1,
            let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
            | [] => if (x, y) ∈ L ∧ σ x = 0 then 1 else 0
            | [p] => if p = (y, x) ∧ σ y = 0 then -1 else 0
            | _ => 0) =
            ∑ l ∈ W1, ∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * (
            let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
            | [] => if (x, y) ∈ L ∧ σ x = 0 then 1 else 0
            | [p] => if p = (y, x) ∧ σ y = 0 then -1 else 0
            | _ => 0) := by
          exact pull_sum _ _ _ _ _
        rw [hpull]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only
        cases hf : (l.zip (l.rotate 1)).filter (!ok ·) with
        | nil =>
          simp only [hσ0, ↓reduceIte, mul_ite, mul_one, mul_zero]
          have hsum_xy : (∑ x : Fin 5, ∑ y : Fin 5, if (x, y) ∈ l.zip (l.rotate 1) then (w x y.1 : ℤ) else 0) =
              ∑ p ∈ (l.zip (l.rotate 1)).toFinset, (w p.1 p.2.1 : ℤ) := by
            rw [← Finset.sum_product', ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext ⟨a, b⟩; simp
          simpa [hσ0] using hsum_xy.symm
        | cons p ps =>
          cases ps with
          | nil =>
            simp only [hσ0, ↓reduceIte]
            rw [Finset.sum_eq_single p.2]
            · rw [Finset.sum_eq_single p.1]
              · simp
              · intro y _ hne; simp [Prod.ext_iff, hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x _ hne; refine Finset.sum_eq_zero fun y _ => by simp [Prod.ext_iff, hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          | cons _ _ => simp
      · have hW_eq : W1 = W2 := by ext l; simp [W1, W2, hu0]
        rw [hW_eq, hfix]
        have hsplit_pair : (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) *
            ((∑ l ∈ W2, match (l.zip (l.rotate 1)).filter (!ok ·) with
              | [] => if σ r = j.succ then 1 else 0
              | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0
              | _ => 0) + if j.1 < 3 ∧ u = update (0 : Fin 7 → Fin 20) j ↑(17 + j.1) ∧ σ r = j.succ then 1 else 0)) =
            (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) *
              ∑ l ∈ W2, match (l.zip (l.rotate 1)).filter (!ok ·) with
              | [] => if σ r = j.succ then 1 else 0
              | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0
              | _ => 0) +
            (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) *
              if j.1 < 3 ∧ u = update (0 : Fin 7 → Fin 20) j ↑(17 + j.1) ∧ σ r = j.succ then 1 else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hsplit_pair, ← add_assoc]
        congr 1
        have hpullC : (∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * ∑ l ∈ W2,
            let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
            | [] => if (x, y) ∈ L ∧ σ x = 0 then 1 else 0
            | [p] => if p = (y, x) ∧ σ y = 0 then -1 else 0
            | _ => 0) =
            ∑ l ∈ W2, ∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * (
            let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
            | [] => if (x, y) ∈ L ∧ σ x = 0 then 1 else 0
            | [p] => if p = (y, x) ∧ σ y = 0 then -1 else 0
            | _ => 0) := by
          exact pull_sum _ _ _ _ _
        have hpullP : (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) * ∑ l ∈ W2,
            match (l.zip (l.rotate 1)).filter (!ok ·) with
            | [] => if σ r = j.succ then 1 else 0
            | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0
            | _ => 0) =
            ∑ l ∈ W2, ∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) * (
            match (l.zip (l.rotate 1)).filter (!ok ·) with
            | [] => if σ r = j.succ then 1 else 0
            | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0
            | _ => 0) := by
          exact pull_sum _ _ _ _ _
        rw [hpullC, hpullP, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlW : l.Nodup ∧ l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ ∀ r, σ r ≠ 0 → r ∈ l := by
          simp only [W2, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop, exists_eq_right] at hl
          exact hl
        dsimp only
        cases hf : (l.zip (l.rotate 1)).filter (!ok ·) with
        | nil =>
          have hcore_l : (∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * (if (x, y) ∈ l.zip (l.rotate 1) ∧ σ x = 0 then 1 else 0)) =
              ∑ p ∈ (l.zip (l.rotate 1)).toFinset, if σ p.1 = 0 then (w p.1 p.2.1 : ℤ) else 0 := by
            simp only [mul_ite, mul_one, mul_zero]
            rw [← Finset.sum_product']
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext p; simp
          have hpair_l : (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) * (if σ r = j.succ then 1 else 0)) =
              ∑ p ∈ (l.zip (l.rotate 1)).toFinset, if σ p.1 = 0 then 0 else (w p.1 (4 + (σ p.1).1) : ℤ) := by
            rw [Finset.sum_comm]
            have h1 : (∑ r : Fin 5, ∑ j : Fin 7, (w r (5 + j.1) : ℤ) * (if σ r = j.succ then 1 else 0)) =
                ∑ r : Fin 5, if σ r = 0 then 0 else (w r (4 + (σ r).1) : ℤ) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              cases hsr : σ r using Fin.cases with
              | zero =>
                rw [if_pos rfl]
                exact Finset.sum_eq_zero fun j _ => by rw [if_neg (Fin.succ_ne_zero j).symm, mul_zero]
              | succ j0 =>
                rw [Finset.sum_eq_single j0]
                · simp [hsr, show 5 + j0.1 = 4 + (j0.1 + 1) by omega]
                · intro j _ hne; simp [Fin.succ_inj.not.2 hne.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1]
            have h2 : (∑ p ∈ (l.zip (l.rotate 1)).toFinset, if σ p.1 = 0 then 0 else (w p.1 (4 + (σ p.1).1) : ℤ)) =
                ∑ r ∈ l.toFinset, if σ r = 0 then 0 else (w r (4 + (σ r).1) : ℤ) := by
              refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro p hp; rw [List.mem_toFinset] at hp ⊢; exact (List.of_mem_zip hp).1
              · intro p₁ hp₁ p₂ hp₂ heq
                rw [List.mem_toFinset] at hp₁ hp₂
                have huniq := mem_zip_rotate_fst_unique hlW.1 hlW.2.1 (List.of_mem_zip hp₁).1
                exact Prod.ext heq (huniq.unique hp₁ (heq ▸ hp₂))
              · intro r hr
                rw [List.mem_toFinset] at hr
                obtain ⟨b, hb, _⟩ := mem_zip_rotate_fst_unique hlW.1 hlW.2.1 hr
                exact ⟨(r, b), List.mem_toFinset.2 hb, rfl⟩
            rw [h2]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun r _ hnot => ?_
            by_cases hsr : σ r = 0
            · simp [hsr]
            · exact absurd (List.mem_toFinset.2 (hlW.2.2.2 r hsr)) hnot
          rw [hcore_l, hpair_l, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
        | cons p ps =>
          cases ps with
          | nil =>
            by_cases hsp : σ p.1 = 0
            · have hC : (∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * (if p = (y, x) ∧ σ y = 0 then -1 else 0)) =
                  -(w p.2 p.1.1 : ℤ) := by
                rw [Finset.sum_eq_single p.2]
                · rw [Finset.sum_eq_single p.1]
                  · simp [hsp]
                  · intro y _ hne; simp [Prod.ext_iff, hne.symm]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro x _ hne; refine Finset.sum_eq_zero fun y _ => by simp [Prod.ext_iff, hne.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hP : (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) *
                  (if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0)) = 0 := by
                simp [hsp]
              refine Eq.trans ?_ (congrArg₂ (· + ·) hC hP).symm
              dsimp only
              rw [if_pos hsp, add_zero]
            · have hC : (∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * (if p = (y, x) ∧ σ y = 0 then -1 else 0)) = 0 := by
                refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
                by_cases he : p = (y, x)
                · rw [he] at hsp; simp [hsp]
                · simp [he]
              have hnok : ok p = false := by
                have hp_mem : p ∈ (l.zip (l.rotate 1)).filter (!ok ·) := by rw [hf]; simp
                simpa using (List.mem_filter.1 hp_mem).2
              have hp2_lt4 : p.2.1 < 4 := by
                dsimp only [ok] at hnok
                rw [if_neg hsp] at hnok
                have : p.2 ≠ 4 := by intro e; rw [e] at hnok; simp at hnok
                omega
              have hgp_lt : g p.1 < 20 := (u ↑((σ p.1).1 - 1)).2
              let jval : ℕ := if g p.1 ≤ 16 then 3 + p.2.1 else g p.1 - 17
              have hjval_lt : jval < 7 := by dsimp [jval]; split_ifs <;> omega
              let jf : Fin 7 := ⟨jval, hjval_lt⟩
              have h5j : 5 + jf.1 = if g p.1 ≤ 16 then 8 + p.2.1 else g p.1 - 12 := by
                dsimp [jf, jval]; split_ifs <;> omega
              have hP : (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) *
                  (if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 3 + r.1 else g p.1 - 17) then -1 else 0)) =
                  -(w p.2 (if g p.1 ≤ 16 then 8 + p.2.1 else g p.1 - 12) : ℤ) := by
                rw [Finset.sum_eq_single jf]
                · rw [Finset.sum_eq_single p.2]
                  · simp [hsp, jf, jval, h5j]
                  · intro r _ hne; simp [hne.symm]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro j _ hne
                  refine Finset.sum_eq_zero fun r _ => ?_
                  by_cases hr : p.2 = r
                  · subst hr; have : j.1 ≠ jval := fun e => hne (Fin.ext e); simp [jval, this]
                  · simp [hr]
                · intro h; exact absurd (Finset.mem_univ _) h
              refine Eq.trans ?_ (congrArg₂ (· + ·) hC hP).symm
              dsimp only
              rw [if_neg hsp, zero_add]
          | cons _ _ => simp
    · simp only [if_neg hσ, mul_zero, Finset.sum_const_zero, add_zero]
  have hsum_decomp : (∑ u, (X u : ℤ) * (∑ σ : Fin 5 → Fin 8,
      if (∀ j, #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧ (∀ r j, σ r = j.succ → okP j r) then
        let g r := (u ↑((σ r).1 - 1)).1
        let ok (p : Fin 5 × Fin 5) := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !Nat.testBit (cE (g p.1)) p.2.1
        (∑ l ∈ ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l,
          let L := l.zip (l.rotate 1); match L.filter (!ok ·) with
          | [] => ∑ p ∈ L.toFinset, (w p.1 (if σ p.1 = 0 then p.2.1 else 4 + (σ p.1).1) : ℤ)
          | [p] => -(w p.2 (if σ p.1 = 0 then p.1.1 else if g p.1 ≤ 16 then 8 + p.2.1 else g p.1 - 12) : ℤ)
          | _ => 0) +
        ∑ r, let m := (σ r).1; if 0 < m ∧ m ≤ 3 ∧ u = update (0 : Fin 7 → Fin 20) ↑(m - 1) ↑(16 + m) then (w r (4 + m) : ℤ) else 0
      else 0)) ≤
      (∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) * (((cycles R).ncard : ℤ) - (cycles (reverse R (v5 x) (v5 y))).ncard)) +
      (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) *
        ∑ x ∈ univ.filter (el j), (((cycles R).ncard : ℤ) - (cycles (reverse R (h ↑r.1) x)).ncard)) := by
    rw [Finset.sum_congr rfl fun u _ => hdecomp u, Finset.sum_add_distrib]
    apply add_le_add
    · rw [Finset.sum_comm]; refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.mul_sum]
      by_cases hxy : e5 x y = true
      · exact mul_le_mul_of_nonneg_left (hcore_le x y hxy) (Int.natCast_nonneg _)
      · have h0 := hwC x y (by change (!e5 x y) = true; rw [Bool.eq_false_iff.2 hxy]; rfl); simp [h0]
    · rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun r _ => ?_
      rw [← Finset.mul_sum]
      by_cases hok : okP j r
      · exact mul_le_mul_of_nonneg_left (hpair_le j r hok) (Int.natCast_nonneg _)
      · have h0 := hwP r j hok; simp [h0]
  have hgain_pos := lt_of_lt_of_le hpos hsum_decomp
  by_contra hno
  push Not at hno
  have hleC : (∑ x : Fin 5, ∑ y : Fin 5, (w x y.1 : ℤ) *
      (((cycles R).ncard : ℤ) - (cycles (reverse R (v5 x) (v5 y))).ncard)) ≤ 0 := by
    refine Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => ?_
    by_cases hxy : e5 x y = true
    · have hR : R (v5 x) (v5 y) := by
        dsimp only [v5, e5] at hxy ⊢
        by_cases hx4 : x = 4
        · subst hx4
          have hy4 : y ≠ 4 := by intro e; subst e; simp at hxy
          rw [if_pos rfl, if_neg hy4]
          exact (hout _).2 ⟨↑y.1, rfl⟩
        · have hy4 : y ≠ 4 := by intro e; subst e; simp at hxy
          rw [if_neg hx4, if_neg hy4]
          have hxc : (⟨x.1, by omega⟩ : Fin 4).castSucc = x := Fin.ext rfl
          have hyc : (⟨y.1, by omega⟩ : Fin 4).castSucc = y := Fin.ext rfl
          have hcx : (↑x.1 : Fin 4) = ⟨x.1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          have hcy : (↑y.1 : Fin 4) = ⟨y.1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hcx, hcy, hind5, hxc, hyc]
          exact hxy
      have hge := hno (v5 x) (v5 y) hR
      exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)
    · have h0 := hwC x y (by change (!e5 x y) = true; rw [Bool.eq_false_iff.2 hxy]; rfl); simp [h0]
  have hleP : (∑ j : Fin 7, ∑ r : Fin 5, (w r (5 + j.1) : ℤ) *
      ∑ x ∈ univ.filter (el j), (((cycles R).ncard : ℤ) - (cycles (reverse R (h ↑r.1) x)).ncard)) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun r _ => ?_
    by_cases hok : okP j r
    · refine mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (Finset.sum_nonpos fun x hx => ?_)
      have helx := (Finset.mem_filter.1 hx).2
      have hR : R (h ↑r.1) x := by
        dsimp only [el] at helx
        dsimp only [okP] at hok
        by_cases hjk : j.1 < 3
        · rw [if_pos hjk] at helx hok
          rw [helx.2]
          have hcr : (↑r.1 : Fin 4) = ⟨r.1, hok.2.1⟩ := Fin.ext (Nat.mod_eq_of_lt hok.2.1)
          rw [hcr]
          exact (col_testBit_iff R h (nm ↑j.1) ⟨r.1, hok.2.1⟩).1 hok.2.2
        · rw [if_neg hjk] at helx hok
          have hjr : j.1 = 3 + r.1 := by simpa using hok.2.2
          have hsub : j.1 - 3 = r.1 := by omega
          rw [hsub] at helx
          exact helx.2.1
      have hge := hno (h ↑r.1) x hR
      omega
    · have h0 := hwP r j hok; simp [h0]
  omega

end MainProof

end OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1
