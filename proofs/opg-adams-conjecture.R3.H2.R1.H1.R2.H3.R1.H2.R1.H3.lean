import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H2_R1
import Mathlib

/-! # Named leaf Q2.H3: boundary-class pair-arc gain bound

Cycles through the star core correspond to decorated cyclic core words;
row-by-row comparison of the words before and after a reversal gives the bound. -/

namespace OMA.NG
open OMA.S_opg_adams_conjecture (cycles reverse)

/-! ## Cyclic lists -/
section Lists
variable {α β : Type*}

theorem mem_cyc_iff (l : List α) (p : α × α) : p ∈ l.zip (l.rotate 1) ↔
    ∃ (i : ℕ) (h : i < l.length), p = (l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have h : i < l.length := by simp at hi; omega
    exact ⟨i, h, by simp [List.getElem_rotate]⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨i, by simp [h], by simp [List.getElem_rotate]⟩

theorem cyc_fst_unique {l : List α} (hnd : l.Nodup) {a b c : α}
    (h1 : (a, b) ∈ l.zip (l.rotate 1)) (h2 : (a, c) ∈ l.zip (l.rotate 1)) : b = c := by
  obtain ⟨i, hi, e1⟩ := (mem_cyc_iff _ _).1 h1
  obtain ⟨j, hj, e2⟩ := (mem_cyc_iff _ _).1 h2
  simp only [Prod.mk.injEq] at e1 e2
  have : i = j := (List.Nodup.getElem_inj_iff hnd).1 (e1.1.symm.trans e2.1)
  subst this
  rw [e1.2, e2.2]

theorem cyc_snd_unique {l : List α} (hnd : l.Nodup) {a b c : α}
    (h1 : (b, a) ∈ l.zip (l.rotate 1)) (h2 : (c, a) ∈ l.zip (l.rotate 1)) : b = c := by
  obtain ⟨i, hi, e1⟩ := (mem_cyc_iff _ _).1 h1
  obtain ⟨j, hj, e2⟩ := (mem_cyc_iff _ _).1 h2
  simp only [Prod.mk.injEq] at e1 e2
  have h : (i + 1) % l.length = (j + 1) % l.length :=
    (List.Nodup.getElem_inj_iff hnd).1 (e1.2.symm.trans e2.2)
  have : i = j := by
    rcases Nat.lt_or_ge (i + 1) l.length with h3 | h3 <;>
      rcases Nat.lt_or_ge (j + 1) l.length with h4 | h4
    · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h; omega
    · have h5 : j + 1 = l.length := by omega
      rw [Nat.mod_eq_of_lt h3, h5, Nat.mod_self] at h; omega
    · have h5 : i + 1 = l.length := by omega
      rw [Nat.mod_eq_of_lt h4, h5, Nat.mod_self] at h; omega
    · omega
  subst this
  rw [e1.1, e2.1]

theorem cyc_nodup {l : List α} (hnd : l.Nodup) : (l.zip (l.rotate 1)).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [List.map_fst_zip (by simp)]
  exact hnd

theorem cyc_mem {l : List α} {p : α × α} (h : p ∈ l.zip (l.rotate 1)) : p.1 ∈ l ∧ p.2 ∈ l := by
  obtain ⟨i, hi, rfl⟩ := (mem_cyc_iff _ _).1 h
  exact ⟨List.getElem_mem _, List.getElem_mem _⟩

theorem cyc_fst_exists {l : List α} {a : α} (h : a ∈ l) : ∃ b, (a, b) ∈ l.zip (l.rotate 1) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨_, (mem_cyc_iff _ _).2 ⟨i, hi, rfl⟩⟩

theorem cyc_two {l : List α} (hnd : l.Nodup) {a b : α} (hab : a ≠ b)
    (h1 : (a, b) ∈ l.zip (l.rotate 1)) (h2 : (b, a) ∈ l.zip (l.rotate 1)) : l.length = 2 := by
  obtain ⟨i, hi, e1⟩ := (mem_cyc_iff _ _).1 h1
  obtain ⟨j, hj, e2⟩ := (mem_cyc_iff _ _).1 h2
  simp only [Prod.mk.injEq] at e1 e2
  have h3 : (i + 1) % l.length = j := (List.Nodup.getElem_inj_iff hnd).1 (e1.2.symm.trans e2.1)
  have h4 : (j + 1) % l.length = i := (List.Nodup.getElem_inj_iff hnd).1 (e2.2.symm.trans e1.1)
  have hij : i ≠ j := by rintro rfl; exact hab (e1.1.trans e2.1.symm)
  rcases Nat.lt_or_ge (i + 1) l.length with h5 | h5 <;>
    rcases Nat.lt_or_ge (j + 1) l.length with h6 | h6
  · rw [Nat.mod_eq_of_lt h5] at h3; rw [Nat.mod_eq_of_lt h6] at h4; omega
  · have h7 : j + 1 = l.length := by omega
    rw [Nat.mod_eq_of_lt h5] at h3; rw [h7, Nat.mod_self] at h4; omega
  · have h7 : i + 1 = l.length := by omega
    rw [Nat.mod_eq_of_lt h6] at h4; rw [h7, Nat.mod_self] at h3; omega
  · omega

theorem cyc_rotate (l : List α) (k : ℕ) (p : α × α) :
    p ∈ (l.rotate k).zip ((l.rotate k).rotate 1) ↔ p ∈ l.zip (l.rotate 1) := by
  have h : (l.rotate k).zip ((l.rotate k).rotate 1) = (l.zip (l.rotate 1)).rotate k := by
    unfold List.zip
    rw [List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate, List.rotate_rotate,
      Nat.add_comm]
  rw [h, List.mem_rotate]

theorem eq_of_arcs [DecidableEq α] {l₁ l₂ : List α} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hh : l₁.head? = l₂.head?)
    (he : (l₁.zip (l₁.rotate 1)).toFinset = (l₂.zip (l₂.rotate 1)).toFinset) : l₁ = l₂ := by
  have hm : ∀ p, p ∈ l₁.zip (l₁.rotate 1) ↔ p ∈ l₂.zip (l₂.rotate 1) := fun p => by
    rw [← List.mem_toFinset, he, List.mem_toFinset]
  have hl : l₁.length = l₂.length := by
    have := congrArg Finset.card he
    rw [List.toFinset_card_of_nodup (cyc_nodup h1), List.toFinset_card_of_nodup (cyc_nodup h2)] at this
    simpa using this
  apply List.ext_getElem hl
  intro i
  induction i with
  | zero =>
    intro a b
    rw [List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eq_getElem a,
      List.getElem?_eq_getElem b] at hh
    exact Option.some.inj hh
  | succ i ih =>
    intro a b
    have e := ih (by omega) (by omega)
    have m1 := (hm _).1 ((mem_cyc_iff l₁ _).2 ⟨i, by omega, rfl⟩)
    have m2 := (mem_cyc_iff l₂ _).2 ⟨i, by omega, rfl⟩
    rw [e] at m1
    have := cyc_fst_unique h2 m1 m2
    simpa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] using this

theorem chain_zip (Q : α → α → Prop) (t : List α) : ∀ a b, (∀ p ∈ (a :: t).zip (t ++ [b]), Q p.1 p.2) ↔
    List.IsChain Q (a :: (t ++ [b])) := by
  induction t with
  | nil => intro a b; simp
  | cons c t ih =>
    intro a b
    have := ih c b
    simp only [List.cons_append, List.zip_cons_cons, List.forall_mem_cons, List.isChain_cons_cons]
    rw [← this]

/-- Blocks `V q :: P q`. -/
def bw (V : α → β) (P : α → List β) (l : List α) : List β := l.flatMap fun q => V q :: P q

def lst (V : α → β) (P : α → List β) (q : α) : β := (V q :: P q).getLast (List.cons_ne_nil _ _)

theorem bw_cons (V : α → β) (P : α → List β) (a : α) (l : List α) :
    bw V P (a :: l) = V a :: P a ++ bw V P l := rfl

theorem bw_chain (Q : β → β → Prop) (V : α → β) (P : α → List β) (l : List α) : ∀ a b,
    List.IsChain Q (bw V P (a :: l) ++ [V b]) ↔ (∀ q ∈ a :: l, List.IsChain Q (V q :: P q)) ∧
      ∀ p ∈ (a :: l).zip (l ++ [b]), Q (lst V P p.1) (V p.2) := by
  have hl : ∀ a, (V a :: P a).getLast? = some (lst V P a) := fun a =>
    List.getLast?_eq_some_getLast _
  induction l with
  | nil =>
    intro a b
    rw [bw_cons, List.append_assoc, List.isChain_append, hl]
    simp [bw]
  | cons c l ih =>
    intro a b
    rw [bw_cons, List.append_assoc, List.isChain_append, ih c b, hl]
    simp only [List.cons_append, List.zip_cons_cons, List.forall_mem_cons]
    simp [bw]
    tauto

theorem bw_cyc (Q : β → β → Prop) (V : α → β) (P : α → List β) {l : List α} (hl : l ≠ []) :
    (∀ p ∈ (bw V P l).zip ((bw V P l).rotate 1), Q p.1 p.2) ↔
      (∀ q ∈ l, List.IsChain Q (V q :: P q)) ∧
      ∀ p ∈ l.zip (l.rotate 1), Q (lst V P p.1) (V p.2) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  have h := bw_chain Q V P l a a
  rw [bw_cons, List.cons_append] at h ⊢
  rw [List.rotate_cons_succ, List.rotate_zero, chain_zip Q _ (V a) (V a), ← List.cons_append,
    List.rotate_cons_succ, List.rotate_zero]
  exact h

theorem append_ext_inj {E : β → Prop} : ∀ {p p' r r' : List β}, (∀ x ∈ p, E x) → (∀ x ∈ p', E x) →
    (∀ x ∈ r.head?, ¬E x) → (∀ x ∈ r'.head?, ¬E x) → p ++ r = p' ++ r' → p = p' ∧ r = r'
  | [], [], _, _, _, _, _, _, h => ⟨rfl, h⟩
  | [], x :: p', r, r', _, h2, h3, _, h => by
    simp only [List.nil_append] at h
    exact absurd (h2 x (by simp)) (h3 x (by simp [h]))
  | x :: p, [], r, r', h1, _, _, h4, h => by
    simp only [List.nil_append] at h
    exact absurd (h1 x (by simp)) (h4 x (by simp [← h]))
  | x :: p, y :: p', r, r', h1, h2, h3, h4, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have := append_ext_inj (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz])) h3 h4 h.2
    exact ⟨by rw [h.1, this.1], this.2⟩

theorem bw_head (V : α → β) (P : α → List β) (l : List α) : (bw V P l).head? = l.head?.map V := by
  cases l <;> simp [bw]

theorem bw_inj {E : β → Prop} (V : α → β) (hV : Function.Injective V) (hE : ∀ q, ¬E (V q))
    (P P' : α → List β) (hP : ∀ q, ∀ x ∈ P q, E x) (hP' : ∀ q, ∀ x ∈ P' q, E x) :
    ∀ l l' : List α, bw V P l = bw V P' l' → l = l' ∧ ∀ q ∈ l, P q = P' q
  | [], [], _ => by simp
  | [], a :: l, h => by simp [bw] at h
  | a :: l, [], h => by simp [bw] at h
  | a :: l, b :: l', h => by
    rw [bw_cons, bw_cons, List.cons_append, List.cons_append, List.cons.injEq] at h
    have e := hV h.1
    subst e
    have hh : ∀ (P : α → List β) (l : List α), ∀ x ∈ (bw V P l).head?, ¬E x := by
      intro P l x hx
      rw [bw_head] at hx
      obtain ⟨q, _, rfl⟩ := Option.mem_map.1 hx
      exact hE q
    obtain ⟨h1, h2⟩ := append_ext_inj (hP a) (hP' a) (hh P l) (hh P' l') h.2
    obtain ⟨h3, h4⟩ := bw_inj V hV hE P P' hP hP' l l' h2
    exact ⟨by rw [h3], by simpa [h1] using h4⟩

theorem bw_split (V : α → β) (t : List β) : ∃ (p : List β) (B : List (α × List β)),
    t = p ++ B.flatMap (fun b => V b.1 :: b.2) ∧ (∀ x ∈ p, ∀ i, x ≠ V i) ∧
      ∀ b ∈ B, ∀ x ∈ b.2, ∀ i, x ≠ V i := by
  induction t with
  | nil => exact ⟨[], [], by simp⟩
  | cons x t ih =>
    obtain ⟨p, B, rfl, h1, h2⟩ := ih
    by_cases hx : ∃ i, x = V i
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨[], (i, p) :: B, by simp, by simp, by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h1
        · exact h2 b hb⟩
    · push Not at hx
      exact ⟨x :: p, B, by simp, by simpa using ⟨hx, h1⟩, h2⟩

theorem mem_bw {V : α → β} {P : α → List β} {l : List α} {x : β} :
    x ∈ bw V P l ↔ ∃ q ∈ l, x = V q ∨ x ∈ P q := by simp [bw]

theorem bw_nodup {V : α → β} (hV : Function.Injective V) {P : α → List β} {l : List α} (hl : l.Nodup)
    (h1 : ∀ q ∈ l, (P q).Nodup) (h2 : ∀ q ∈ l, ∀ x ∈ P q, ∀ i, x ≠ V i)
    (h3 : ∀ q ∈ l, ∀ q' ∈ l, q ≠ q' → (P q).Disjoint (P q')) : (bw V P l).Nodup := by
  unfold bw
  rw [List.nodup_flatMap]
  refine ⟨fun q hq => List.nodup_cons.2 ⟨fun h => h2 q hq _ h q rfl, h1 q hq⟩, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hl
  intro a b ha hb hab x hx hx'
  rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hx' with e | hx'
  · exact hab (hV e)
  · exact h2 b hb _ hx' a rfl
  · exact h2 a ha _ hx b e
  · exact h3 a ha b hb hab hx hx'

theorem bw_nodup_inv {V : α → β} {P : α → List β} {l : List α} (hn : (bw V P l).Nodup) :
    (∀ q ∈ l, (P q).Nodup) ∧ ∀ q ∈ l, ∀ q' ∈ l, q ≠ q' → (P q).Disjoint (P q') := by
  unfold bw at hn
  rw [List.nodup_flatMap] at hn
  refine ⟨fun q hq => (List.nodup_cons.1 (hn.1 q hq)).2, fun q hq q' hq' hne x hx hx' => ?_⟩
  have hs : Std.Symm fun a b => (V a :: P a).Disjoint (V b :: P b) := ⟨fun a b h => h.symm⟩
  have hp : List.Pairwise (fun a b => (V a :: P a).Disjoint (V b :: P b)) l := hn.2
  have := hp.forall hq hq' hne
  exact this (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hx')

end Lists

/-! ## Decorated words -/

/-- A rooted core `V` with labelled exterior slots. -/
structure Ctx (n m : ℕ) where
  R : Fin n → Fin n → Prop
  V : Fin 5 → Fin n
  okP : Fin m → Fin 5 → Prop
  el : Fin m → Fin n → Prop
  irr : ∀ i, ¬R i i
  asym : ∀ i j, R i j → ¬R j i
  Vinj : Function.Injective V
  elK : ∀ j x, el j x → ∀ i, x ≠ V i
  slot : ∀ q x, (∀ i, x ≠ V i) → R (V q) x → ∃ j, okP j q ∧ el j x
  slotR : ∀ j q x, okP j q → el j x → R (V q) x
  uniq : ∀ j j' q x, okP j q → okP j' q → el j x → el j' x → j = j'
  sep : ∀ j q q' x x', okP j q → okP j q' → el j x → el j x' → q = q' ∨ x = x'
  four : ∀ j, ¬okP j 4

variable {n m : ℕ}

abbrev NL (n : ℕ) := {l : List (Fin n) // l.Nodup}

def pth (r : Fin m → List (Fin n)) (σ : Fin 5 → Fin (m + 1)) (q : Fin 5) : List (Fin n) :=
  Fin.cases [] r (σ q)

theorem pth_zero {r : Fin m → List (Fin n)} {σ : Fin 5 → Fin (m + 1)} {q : Fin 5} (h : σ q = 0) :
    pth r σ q = [] := by unfold pth; rw [h]; rfl

theorem pth_succ {r : Fin m → List (Fin n)} {σ : Fin 5 → Fin (m + 1)} {q : Fin 5} {j : Fin m}
    (h : σ q = j.succ) : pth r σ q = r j := by unfold pth; rw [h]; rfl

open Classical Finset in
/-- Valid exterior records. -/
def Ctx.Base (C : Ctx n m) (r : Fin m → List (Fin n)) : Prop :=
  #{j | r j ≠ []} ≤ 4 ∧ (∀ i j, i ≠ j → (r i).Disjoint (r j)) ∧
  ∀ j, r j ≠ [] → (r j).Nodup ∧ (∀ x ∈ r j, ∀ i, x ≠ C.V i) ∧ (r j).IsChain C.R ∧ ∃ x ∈ (r j).head?, C.el j x

open Classical Finset in
/-- Slots matched to core vertices. -/
def Ctx.Mt (C : Ctx n m) (r : Fin m → List (Fin n)) (σ : Fin 5 → Fin (m + 1)) : Prop :=
  (∀ j, #{q | σ q = j.succ} = if r j ≠ [] then 1 else 0) ∧ ∀ q j, σ q = j.succ → C.okP j q

/-- Normalised cyclic core words. -/
def Wd (σ : Fin 5 → Fin (m + 1)) (l : List (Fin 5)) : Prop :=
  l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ ∀ q, σ q ≠ 0 → q ∈ l

structure Ctx.Good (C : Ctx n m) (r : Fin m → List (Fin n)) (σ : Fin 5 → Fin (m + 1))
    (l : List (Fin 5)) : Prop where
  base : C.Base r
  mt : C.Mt r σ
  wd : Wd σ l
  nd : l.Nodup

def Ctx.W (C : Ctx n m) (r : Fin m → List (Fin n)) (σ : Fin 5 → Fin (m + 1)) (l : List (Fin 5)) :
    List (Fin n) := bw C.V (pth r σ) l

def Cyc (Q : Fin n → Fin n → Prop) (W : List (Fin n)) : Prop :=
  W.Nodup ∧ 3 ≤ W.length ∧ ∀ p ∈ W.zip (W.rotate 1), Q p.1 p.2

namespace Ctx
variable {C : Ctx n m} {r r' : Fin m → List (Fin n)} {σ σ' : Fin 5 → Fin (m + 1)} {l l' : List (Fin 5)}

theorem Good.ne (h : C.Good r σ l) {q : Fin 5} {j : Fin m} (e : σ q = j.succ) : r j ≠ [] := by
  intro h0
  have := h.mt.1 j
  rw [if_neg (by simpa using h0), Finset.card_eq_zero] at this
  exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ q, e⟩) (by rw [this]; simp)

theorem Good.ex (h : C.Good r σ l) {j : Fin m} (e : r j ≠ []) : ∃ q, σ q = j.succ := by
  have := h.mt.1 j
  rw [if_pos e] at this
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (by rw [this]; exact Nat.one_pos)
  exact ⟨q, (Finset.mem_filter.1 hq).2⟩

theorem Good.inj (h : C.Good r σ l) {j : Fin m} {q q' : Fin 5} (e : σ q = j.succ) (e' : σ q' = j.succ) :
    q = q' := by
  have := h.mt.1 j
  rw [if_pos (h.ne e)] at this
  exact Finset.card_le_one.1 this.le q (by simp [e]) q' (by simp [e'])

theorem Good.pth_ne (h : C.Good r σ l) {q : Fin 5} : pth r σ q ≠ [] ↔ σ q ≠ 0 := by
  constructor
  · intro h1 h2; exact h1 (pth_zero h2)
  · intro h1
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h1
    rw [pth_succ hj.symm]; exact h.ne hj.symm

theorem Good.ext (h : C.Good r σ l) (q : Fin 5) : ∀ x ∈ pth r σ q, ∀ i, x ≠ C.V i := by
  intro x hx
  have h1 := h.pth_ne.1 (List.ne_nil_of_mem hx)
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h1
  rw [pth_succ hj.symm] at hx
  exact (h.base.2.2 j (List.ne_nil_of_mem hx)).2.1 x hx

theorem Good.head (h : C.Good r σ l) {q : Fin 5} {j : Fin m} (e : σ q = j.succ) :
    ∃ x t, r j = x :: t ∧ C.el j x := by
  obtain ⟨x, hx, h2⟩ := (h.base.2.2 j (h.ne e)).2.2.2
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hx
  exact ⟨x, t, ht, h2⟩

theorem Good.nodup (h : C.Good r σ l) : (C.W r σ l).Nodup := by
  apply bw_nodup C.Vinj h.nd
  · intro q _
    by_cases h0 : pth r σ q = []
    · rw [h0]; exact List.nodup_nil
    · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (h.pth_ne.1 h0)
      rw [pth_succ hj.symm]; exact (h.base.2.2 j (h.ne hj.symm)).1
  · exact fun q _ => h.ext q
  · intro q _ q' _ hne x hx hx'
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (h.pth_ne.1 (List.ne_nil_of_mem hx))
    obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.2 (h.pth_ne.1 (List.ne_nil_of_mem hx'))
    rw [pth_succ hj.symm] at hx
    rw [pth_succ hj'.symm] at hx'
    refine h.base.2.1 j j' ?_ hx hx'
    rintro rfl
    exact hne (h.inj hj.symm hj'.symm)

/-- Relations with the same exterior arcs and no new exits from the core. -/
structure Sim (C : Ctx n m) (Q : Fin n → Fin n → Prop) : Prop where
  irr : ∀ i, ¬Q i i
  asym : ∀ i j, Q i j → ¬Q j i
  ext : ∀ x y, (∀ i, x ≠ C.V i) → (∀ i, y ≠ C.V i) → (Q x y ↔ C.R x y)
  exit : ∀ q x, (∀ i, x ≠ C.V i) → Q (C.V q) x → C.R (C.V q) x

theorem Sim.self (C : Ctx n m) : C.Sim C.R := ⟨C.irr, C.asym, fun _ _ _ _ => Iff.rfl, fun _ _ _ h => h⟩

theorem chain_congr {Q Q' : Fin n → Fin n → Prop} {t : List (Fin n)}
    (h : ∀ x ∈ t, ∀ y ∈ t, Q x y → Q' x y) (hc : t.IsChain Q) : t.IsChain Q' := by
  induction t with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [List.isChain_cons_cons] at hc ⊢
      exact ⟨h a (by simp) b (by simp) hc.1,
        ih (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hc.2⟩

theorem Good.cyc_iff (h : C.Good r σ l) {Q : Fin n → Fin n → Prop} (hQ : C.Sim Q) :
    Cyc Q (C.W r σ l) ↔ (∀ q ∈ l, ∀ x ∈ (pth r σ q).head?, Q (C.V q) x) ∧
      ∀ p ∈ l.zip (l.rotate 1), Q (lst C.V (pth r σ) p.1) (C.V p.2) := by
  have key := bw_cyc Q C.V (pth r σ) h.wd.1
  have hc : ∀ q ∈ l, (List.IsChain Q (C.V q :: pth r σ q) ↔ ∀ x ∈ (pth r σ q).head?, Q (C.V q) x) := by
    intro q _
    rw [List.isChain_cons, and_iff_left]
    by_cases h0 : pth r σ q = []
    · rw [h0]; simp
    · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (h.pth_ne.1 h0)
      rw [pth_succ hj.symm]
      have hb := h.base.2.2 j (h.ne hj.symm)
      exact chain_congr (fun x hx y hy => (hQ.ext x y (hb.2.1 x hx) (hb.2.1 y hy)).2) hb.2.2.1
  constructor
  · intro hC
    have := key.1 hC.2.2
    exact ⟨fun q hq => (hc q hq).1 (this.1 q hq), this.2⟩
  · intro hC
    have hz := key.2 ⟨fun q hq => (hc q hq).2 (hC.1 q hq), hC.2⟩
    refine ⟨h.nodup, ?_, hz⟩
    change ∀ p ∈ (C.W r σ l).zip ((C.W r σ l).rotate 1), Q p.1 p.2 at hz
    have hne : C.W r σ l ≠ [] := by
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h.wd.1
      simp [Ctx.W, bw]
    generalize C.W r σ l = W at hz hne
    rcases W with _ | ⟨a, _ | ⟨b, _ | ⟨c, W⟩⟩⟩
    · exact absurd rfl hne
    · exact absurd (hz (a, a) (by simp)) (hQ.irr a)
    · exact absurd (hz (b, a) (by simp)) (hQ.asym _ _ (hz (a, b) (by simp)))
    · simp

theorem Good.start (h : C.Good r σ l) (q : Fin 5) : ∀ x ∈ (pth r σ q).head?, C.R (C.V q) x := by
  intro x hx
  have h0 : pth r σ q ≠ [] := by intro h0; rw [h0] at hx; simp at hx
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (h.pth_ne.1 h0)
  rw [pth_succ hj.symm] at hx
  obtain ⟨y, t, e, hy⟩ := h.head hj.symm
  rw [e] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
  subst hx
  exact C.slotR j q _ (h.mt.2 q j hj.symm) hy

theorem Good.cycR_iff (h : C.Good r σ l) : Cyc C.R (C.W r σ l) ↔
      ∀ p ∈ l.zip (l.rotate 1), C.R (lst C.V (pth r σ) p.1) (C.V p.2) := by
  rw [h.cyc_iff (Sim.self C), and_iff_right]
  exact fun q _ => h.start q

theorem mem_W_V (h : C.Good r σ l) {q : Fin 5} : C.V q ∈ C.W r σ l ↔ q ∈ l := by
  unfold Ctx.W
  rw [mem_bw]
  constructor
  · rintro ⟨q', h1, h2 | h2⟩
    · rwa [C.Vinj h2]
    · exact absurd rfl (h.ext q' _ h2 q)
  · intro h1; exact ⟨q, h1, Or.inl rfl⟩

theorem arcs_inj (h : C.Good r σ l) (h' : C.Good r' σ' l')
    (he : ((C.W r σ l).zip ((C.W r σ l).rotate 1)).toFinset =
      ((C.W r' σ' l').zip ((C.W r' σ' l').rotate 1)).toFinset) : r = r' ∧ σ = σ' ∧ l = l' := by
  have hm : ∀ {r r' : Fin m → List (Fin n)} {σ σ' : Fin 5 → Fin (m + 1)} {l l' : List (Fin 5)},
      ((C.W r σ l).zip ((C.W r σ l).rotate 1)).toFinset =
      ((C.W r' σ' l').zip ((C.W r' σ' l').rotate 1)).toFinset → ∀ x ∈ C.W r σ l, x ∈ C.W r' σ' l' := by
    intro r r' σ σ' l l' he x hx
    obtain ⟨b, hb⟩ := cyc_fst_exists hx
    rw [← List.mem_toFinset, he, List.mem_toFinset] at hb
    exact (cyc_mem hb).1
  have hl : ∀ q, q ∈ l ↔ q ∈ l' := fun q =>
    ⟨fun hq => (mem_W_V h').1 (hm he _ ((mem_W_V h).2 hq)),
     fun hq => (mem_W_V h).1 (hm he.symm _ ((mem_W_V h').2 hq))⟩
  have hhd : l.head? = l'.head? := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h.wd.1
    obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil h'.wd.1
    have h1 := h.wd.2.1 b ((hl b).2 (by simp))
    have h2 := h'.wd.2.1 a ((hl a).1 (by simp))
    simp only [List.headD_cons] at h1 h2
    simp [le_antisymm h1 h2]
  have hW : C.W r σ l = C.W r' σ' l' := by
    refine eq_of_arcs h.nodup h'.nodup ?_ he
    unfold Ctx.W
    rw [bw_head, bw_head, hhd]
  obtain ⟨e1, e2⟩ := bw_inj (E := fun x => ∀ i, x ≠ C.V i) C.V C.Vinj (fun q hq => hq q rfl)
    _ _ h.ext h'.ext l l' hW
  have hσ : σ = σ' := by
    funext q
    by_cases hq : q ∈ l
    · have e := e2 q hq
      by_cases h0 : σ q = 0
      · by_contra hne
        rw [pth_zero h0] at e
        exact h'.pth_ne.2 (fun h1 => hne (h0.trans h1.symm)) e.symm
      · have h1 : σ' q ≠ 0 := h'.pth_ne.1 (by rw [← e]; exact h.pth_ne.2 h0)
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h0
        obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.2 h1
        rw [pth_succ hj.symm, pth_succ hj'.symm] at e
        obtain ⟨x, t, hx, ex⟩ := h.head hj.symm
        obtain ⟨y, t', hy, ey⟩ := h'.head hj'.symm
        rw [hx, hy, List.cons.injEq] at e
        rw [← e.1] at ey
        rw [← hj, ← hj', C.uniq j j' q x (h.mt.2 q j hj.symm) (h'.mt.2 q j' hj'.symm) ex ey]
    · have h0 : σ q = 0 := by by_contra h0; exact hq (h.wd.2.2 q h0)
      have h1 : σ' q = 0 := by by_contra h1; exact hq ((hl q).2 (h'.wd.2.2 q h1))
      rw [h0, h1]
  subst hσ
  refine ⟨?_, rfl, e1⟩
  funext j
  by_cases hj : ∃ q, σ q = j.succ
  · obtain ⟨q, hq⟩ := hj
    have := e2 q (h.wd.2.2 q (by rw [hq]; exact Fin.succ_ne_zero j))
    rwa [pth_succ hq, pth_succ hq] at this
  · have h1 : r j = [] := by by_contra h0; exact hj (h.ex h0)
    have h2 : r' j = [] := by by_contra h0; exact hj (h'.ex h0)
    rw [h1, h2]

end Ctx
end OMA.NG

namespace OMA.NG
open OMA.S_opg_adams_conjecture (cycles reverse)
open Classical Finset

variable {n m : ℕ}

theorem heads_sublist {α β : Type*} (V : α → β) (B : List (α × List β)) :
    (B.map fun b => V b.1).Sublist (B.flatMap fun b => V b.1 :: b.2) := by
  induction B with
  | nil => simp
  | cons b B ih =>
    simp only [List.map_cons, List.flatMap_cons, List.cons_append]
    exact List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right _ _))

theorem bw_of_blocks {α β : Type*} (V : α → β) (P : α → List β) (B : List (α × List β))
    (h : ∀ b ∈ B, P b.1 = b.2) : bw V P (B.map Prod.fst) = B.flatMap fun b => V b.1 :: b.2 := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [List.map_cons, bw_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb), h b (by simp)]
    simp

namespace Ctx

/-- Every cycle through the core is the word of a decorated core word. -/
theorem surj (C : Ctx n m) {Q : Fin n → Fin n → Prop} (hQ : C.Sim Q) {W₀ : List (Fin n)}
    (hc : Cyc Q W₀) (hK : ∃ q, C.V q ∈ W₀) : ∃ r σ l, C.Good r σ l ∧ Cyc Q (C.W r σ l) ∧
      ((C.W r σ l).zip ((C.W r σ l).rotate 1)).toFinset = (W₀.zip (W₀.rotate 1)).toFinset := by
  obtain ⟨q₀, hq₀, hmin⟩ := (univ.filter fun q => C.V q ∈ W₀).exists_min_image id
    (by obtain ⟨q, hq⟩ := hK; exact ⟨q, by simp [hq]⟩)
  have hq₀ : C.V q₀ ∈ W₀ := (mem_filter.1 hq₀).2
  have hmin : ∀ q, C.V q ∈ W₀ → q₀ ≤ q := fun q hq => hmin q (by simp [hq])
  obtain ⟨s, t, hst⟩ := List.append_of_mem hq₀
  have hrot : W₀.rotate s.length = C.V q₀ :: (t ++ s) := by
    rw [hst, List.rotate_append_length_eq]; rfl
  obtain ⟨p, B, hB, hp, hBe⟩ := bw_split C.V (t ++ s)
  have harc : ∀ e, e ∈ (W₀.rotate s.length).zip ((W₀.rotate s.length).rotate 1) ↔
      e ∈ W₀.zip (W₀.rotate 1) := cyc_rotate W₀ s.length
  have hmem : ∀ x, x ∈ W₀.rotate s.length ↔ x ∈ W₀ := fun x => List.mem_rotate
  have hnd₁ : (W₀.rotate s.length).Nodup := List.nodup_rotate.2 hc.1
  have hlen₁ : 3 ≤ (W₀.rotate s.length).length := by rw [List.length_rotate]; exact hc.2.1
  obtain ⟨B', hB'⟩ : ∃ B', B' = (q₀, p) :: B := ⟨_, rfl⟩
  have hWB : W₀.rotate s.length = B'.flatMap fun b => C.V b.1 :: b.2 := by
    rw [hrot, hB, hB']; simp
  have hBe' : ∀ b ∈ B', ∀ x ∈ b.2, ∀ i, x ≠ C.V i := by
    rw [hB']; intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hp
    · exact hBe b hb
  have hln : (B'.map Prod.fst).Nodup := by
    apply List.Nodup.of_map C.V
    rw [List.map_map]
    exact (heads_sublist C.V B').nodup (hWB ▸ hnd₁)
  let P : Fin 5 → List (Fin n) := fun q => if h : ∃ p, (q, p) ∈ B' then choose h else []
  have hP : ∀ b ∈ B', P b.1 = b.2 := by
    intro b hb
    have h : ∃ p, (b.1, p) ∈ B' := ⟨b.2, hb⟩
    have h1 : P b.1 = choose h := dif_pos h
    rw [h1]
    exact congrArg Prod.snd (List.inj_on_of_nodup_map hln (choose_spec h) hb rfl)
  obtain ⟨l, hl⟩ : ∃ l, l = B'.map Prod.fst := ⟨_, rfl⟩
  have hPl : ∀ q, P q ≠ [] → q ∈ l := by
    intro q hq
    by_cases h : ∃ p, (q, p) ∈ B'
    · obtain ⟨p, hp⟩ := h
      rw [hl]; exact List.mem_map.2 ⟨_, hp, rfl⟩
    · exact absurd (dif_neg h) hq
  have hPe : ∀ q, ∀ x ∈ P q, ∀ i, x ≠ C.V i := by
    intro q x hx
    have := hPl q (List.ne_nil_of_mem hx)
    rw [hl] at this
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 this
    rw [hP b hb] at hx
    exact hBe' b hb x hx
  have hW : bw C.V P l = W₀.rotate s.length := by rw [hl, bw_of_blocks C.V P B' hP, hWB]
  rw [← hl] at hln
  have hlne : l ≠ [] := by rw [hl, hB']; simp
  have hhd : l.headD 0 = q₀ := by rw [hl, hB']; rfl
  obtain ⟨hPn, hPd⟩ := bw_nodup_inv (V := C.V) (P := P) (l := l) (by rw [hW]; exact hnd₁)
  have harcQ : ∀ e ∈ (bw C.V P l).zip ((bw C.V P l).rotate 1), Q e.1 e.2 := by
    rw [hW]; exact fun e he => hc.2.2 e ((harc e).1 he)
  have hch := ((bw_cyc Q C.V P hlne).1 harcQ).1
  have hs : ∀ q, P q ≠ [] → ∃ j, C.okP j q ∧ ∃ x ∈ (P q).head?, C.el j x := by
    intro q hq
    have h1 := hch q (hPl q hq)
    obtain ⟨x, t, hx⟩ := List.exists_cons_of_ne_nil hq
    rw [hx, List.isChain_cons_cons] at h1
    have hxe := hPe q x (by rw [hx]; simp)
    obtain ⟨j, h2, h3⟩ := C.slot q x hxe (hQ.exit q x hxe h1.1)
    exact ⟨j, h2, x, by rw [hx]; rfl, h3⟩
  let σ : Fin 5 → Fin (m + 1) := fun q => if h : P q ≠ [] then (choose (hs q h)).succ else 0
  have hσ0 : ∀ q, P q = [] → σ q = 0 := fun q h => dif_neg (not_not.2 h)
  have hσ : ∀ q j, σ q = j.succ → P q ≠ [] ∧ C.okP j q ∧ ∃ x ∈ (P q).head?, C.el j x := by
    intro q j h
    by_cases h0 : P q ≠ []
    · have h1 : σ q = (choose (hs q h0)).succ := dif_pos h0
      rw [h1] at h
      have h2 := choose_spec (hs q h0)
      rw [Fin.succ_injective _ h] at h2
      exact ⟨h0, h2⟩
    · rw [hσ0 q (not_not.1 h0)] at h
      exact absurd h.symm (Fin.succ_ne_zero j)
  have hσn : ∀ q, σ q ≠ 0 → P q ≠ [] := fun q h h0 => h (hσ0 q h0)
  have hinj : ∀ (q q' : Fin 5) (j : Fin m), σ q = j.succ → σ q' = j.succ → q = q' := by
    intro q q' j h h'
    obtain ⟨a1, a2, x, a3, a4⟩ := hσ q j h
    obtain ⟨b1, b2, y, b3, b4⟩ := hσ q' j h'
    by_contra hne
    rcases C.sep j q q' x y a2 b2 a4 b4 with e | e
    · exact hne e
    · subst e
      exact hPd q (hPl q a1) q' (hPl q' b1) hne (List.mem_of_mem_head? a3) (List.mem_of_mem_head? b3)
  let r : Fin m → List (Fin n) := fun j => if h : ∃ q, σ q = j.succ then P (choose h) else []
  have hr : ∀ q j, σ q = j.succ → r j = P q := by
    intro q j h
    have h1 : ∃ q, σ q = j.succ := ⟨q, h⟩
    have h2 : r j = P (choose h1) := dif_pos h1
    rw [h2, hinj _ q j (choose_spec h1) h]
  have hr0 : ∀ j, r j ≠ [] → ∃ q, σ q = j.succ := by
    intro j h
    by_contra h1
    exact h (dif_neg h1)
  have hpth : pth r σ = P := by
    funext q
    by_cases h : σ q = 0
    · rw [pth_zero h]
      by_contra h1
      have h2 : σ q = (choose (hs q (Ne.symm h1))).succ := dif_pos (Ne.symm h1)
      rw [h2] at h
      exact Fin.succ_ne_zero _ h
    · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h
      rw [pth_succ hj.symm, hr q j hj.symm]
  have hWe : C.W r σ l = W₀.rotate s.length := by unfold Ctx.W; rw [hpth, hW]
  refine ⟨r, σ, l, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨hlne, ?_, ?_⟩, hln⟩, ?_, ?_⟩
  · have h1 : (univ.filter fun j => r j ≠ []).image Fin.succ ⊆ (univ.erase (4 : Fin 5)).image σ := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      obtain ⟨q, hq⟩ := hr0 j (mem_filter.1 hj).2
      refine mem_image.2 ⟨q, mem_erase.2 ⟨?_, mem_univ _⟩, hq⟩
      rintro rfl
      exact C.four j (hσ _ j hq).2.1
    have h2 := card_le_card h1
    rw [card_image_of_injective _ (Fin.succ_injective _)] at h2
    exact h2.trans (card_image_le.trans (by simp))
  · intro i j hij x hx hx'
    obtain ⟨q, hq⟩ := hr0 i (List.ne_nil_of_mem hx)
    obtain ⟨q', hq'⟩ := hr0 j (List.ne_nil_of_mem hx')
    rw [hr q i hq] at hx
    rw [hr q' j hq'] at hx'
    have hne : q ≠ q' := by rintro rfl; exact hij (Fin.succ_injective _ (hq.symm.trans hq'))
    exact hPd q (hPl q (hσ q i hq).1) q' (hPl q' (hσ q' j hq').1) hne hx hx'
  · intro j hj
    obtain ⟨q, hq⟩ := hr0 j hj
    obtain ⟨a1, a2, a3⟩ := hσ q j hq
    rw [hr q j hq]
    refine ⟨hPn q (hPl q a1), hPe q, ?_, a3⟩
    exact chain_congr (fun x hx y hy => (hQ.ext x y (hPe q x hx) (hPe q y hy)).1)
      (List.isChain_cons.1 (hch q (hPl q a1))).2
  · intro j
    by_cases hj : r j = []
    · rw [if_neg (not_not.2 hj), card_eq_zero, filter_eq_empty_iff]
      intro q _ hq
      exact (hσ q j hq).1 (by rw [← hr q j hq, hj])
    · rw [if_pos hj, card_eq_one]
      obtain ⟨q, hq⟩ := hr0 j hj
      refine ⟨q, ?_⟩
      ext q'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => hinj _ _ j h hq, fun h => h ▸ hq⟩
  · exact fun q j h => (hσ q j h).2.1
  · intro z hz
    rw [hhd]
    refine hmin z ((hmem _).1 ?_)
    rw [← hW]
    exact mem_bw.2 ⟨z, hz, Or.inl rfl⟩
  · exact fun q h => hPl q (hσn q h)
  · rw [hWe]
    exact ⟨hnd₁, hlen₁, fun e he => hc.2.2 e ((harc e).1 he)⟩
  · rw [hWe]
    ext e
    rw [List.mem_toFinset, List.mem_toFinset, harc]

def outS (C : Ctx n m) (Q : Fin n → Fin n → Prop) : Set (Finset (Fin n × Fin n)) :=
  {A | A ∈ cycles Q ∧ ∀ p ∈ A, ∀ i, p.1 ≠ C.V i}

theorem out_sub (C : Ctx n m) {Q Q' : Fin n → Fin n → Prop} (h : C.Sim Q) (h' : C.Sim Q') :
    C.outS Q ⊆ C.outS Q' := by
  rintro A ⟨⟨l, h1, h2, h3, rfl⟩, h4⟩
  have h5 : ∀ x ∈ l, ∀ i, x ≠ C.V i := by
    intro x hx
    obtain ⟨b, hb⟩ := cyc_fst_exists hx
    exact h4 _ (List.mem_toFinset.2 hb)
  refine ⟨⟨l, h1, h2, fun p hp => ?_, rfl⟩, h4⟩
  have hm := cyc_mem hp
  exact (h'.ext _ _ (h5 _ hm.1) (h5 _ hm.2)).2 ((h.ext _ _ (h5 _ hm.1) (h5 _ hm.2)).1 (h3 p hp))

noncomputable def iv (P : Prop) : ℤ := if P then 1 else 0

theorem count (C : Ctx n m) {Q : Fin n → Fin n → Prop} (hQ : C.Sim Q) :
    ((cycles Q).ncard : ℤ) = (C.outS C.R).ncard +
      ∑ ρ : Fin m → NL n, ∑ σ : Fin 5 → Fin (m + 1), ∑ l : {l : List (Fin 5) // l.Nodup},
        iv (C.Good (fun j => (ρ j).1) σ l.1 ∧ Cyc Q (C.W (fun j => (ρ j).1) σ l.1)) := by
  let T := (Fin m → NL n) × (Fin 5 → Fin (m + 1)) × {l : List (Fin 5) // l.Nodup}
  let w : T → List (Fin n) := fun t => C.W (fun j => (t.1 j).1) t.2.1 t.2.2.1
  let G : Finset T := univ.filter fun t =>
    C.Good (fun j => (t.1 j).1) t.2.1 t.2.2.1 ∧ Cyc Q (w t)
  let f : T → Finset (Fin n × Fin n) := fun t => ((w t).zip ((w t).rotate 1)).toFinset
  have hun : cycles Q = C.outS Q ∪ f '' (G : Set T) := by
    ext A
    constructor
    · intro hA
      by_cases ho : ∀ p ∈ A, ∀ i, p.1 ≠ C.V i
      · exact Or.inl ⟨hA, ho⟩
      · right
        push Not at ho
        obtain ⟨p, hp, i, hi⟩ := ho
        obtain ⟨W, h1, h2, h3, rfl⟩ := hA
        obtain ⟨r, σ, l, hg, hc, he⟩ := C.surj hQ (W₀ := W) ⟨h1, h2, h3⟩
          ⟨i, by rw [← hi]; exact (cyc_mem (List.mem_toFinset.1 hp)).1⟩
        have hrn : ∀ j, (r j).Nodup := by
          intro j
          by_cases h0 : r j = []
          · rw [h0]; exact List.nodup_nil
          · exact (hg.base.2.2 j h0).1
        exact ⟨(fun j => ⟨r j, hrn j⟩, σ, ⟨l, hg.nd⟩),
          mem_coe.2 (mem_filter.2 ⟨mem_univ _, hg, hc⟩), he⟩
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact h.1
      · have := (mem_filter.1 (mem_coe.1 ht)).2.2
        exact ⟨w t, this.1, this.2.1, this.2.2, rfl⟩
  have hdis : Disjoint (C.outS Q) (f '' (G : Set T)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, h1⟩ ⟨t, ht, rfl⟩
    have hg := (mem_filter.1 (mem_coe.1 ht)).2.1
    obtain ⟨a, l', hl'⟩ := List.exists_cons_of_ne_nil hg.wd.1
    have : C.V a ∈ w t := (mem_W_V hg).2 (by rw [hl']; simp)
    obtain ⟨b, hb⟩ := cyc_fst_exists this
    exact h1 _ (List.mem_toFinset.2 hb) a rfl
  have hinj : Set.InjOn f (G : Set T) := by
    intro t ht t' ht' he
    obtain ⟨h1, h2, h3⟩ := arcs_inj (mem_filter.1 (mem_coe.1 ht)).2.1 (mem_filter.1 (mem_coe.1 ht')).2.1 he
    refine Prod.ext ?_ (Prod.ext h2 (Subtype.ext h3))
    funext j
    exact Subtype.ext (congrFun h1 j)
  rw [hun, Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _), hinj.ncard_image,
    Set.ncard_coe_finset, Set.Subset.antisymm (C.out_sub hQ (Sim.self C)) (C.out_sub (Sim.self C) hQ)]
  push_cast
  congr 1
  rw [card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ρ _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun l _ => by
    unfold iv; congr

theorem sum_words {D : List (Fin 5) → Prop} [DecidablePred D] [DecidableEq (List (Fin 5))]
    (F : List (Fin 5) → ℤ) :
    ∑ l ∈ ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter D, F l =
      ∑ l : {l : List (Fin 5) // l.Nodup}, if D l.1 then F l.1 else 0 := by
  rw [sum_filter, sum_image fun a _ b _ h => Subtype.ext h]

theorem iv_nonneg (P : Prop) : 0 ≤ iv P := by unfold iv; split_ifs <;> simp
theorem iv_le (P : Prop) : iv P ≤ 1 := by unfold iv; split_ifs <;> simp
theorem iv_pos {P : Prop} (h : P) : iv P = 1 := if_pos h
theorem iv_neg {P : Prop} (h : ¬P) : iv P = 0 := if_neg h

/-- Row-by-row comparison of end-type counts with reversal gains. -/
theorem main_le (C : Ctx n m) {U : Type*} [Fintype U] (VV : U → (Fin m → List (Fin n)) → Prop)
    (uo : (Fin m → List (Fin n)) → U) (hV : ∀ u r, VV u r ↔ C.Base r ∧ u = uo r)
    (Cnd : U → (Fin 5 → Fin (m + 1)) → Prop) [∀ u σ, Decidable (Cnd u σ)]
    (hC : ∀ r σ, C.Base r → (Cnd (uo r) σ ↔ C.Mt r σ))
    (G : U → (Fin 5 → Fin (m + 1)) → ℤ) (Z : Finset (Fin n)) (Qz : Fin n → Fin n → Fin n → Prop)
    (hQ : ∀ z ∈ Z, C.Sim (Qz z))
    (hG : ∀ r σ, C.Base r → C.Mt r σ → G (uo r) σ ≤ ∑ l : {l : List (Fin 5) // l.Nodup},
      if Wd σ l.1 then ∑ z ∈ Z, (iv (Cyc C.R (C.W r σ l.1)) - iv (Cyc (Qz z) (C.W r σ l.1))) else 0) :
    ∑ u, (({r | VV u r}.ncard : ℕ) : ℤ) * ∑ σ, (if Cnd u σ then G u σ else 0) ≤
      ∑ z ∈ Z, (((cycles C.R).ncard : ℤ) - (cycles (Qz z)).ncard) := by
  have h1 : ∀ u, (({r | VV u r}.ncard : ℕ) : ℤ) =
      ∑ ρ : Fin m → NL n, if C.Base (fun j => (ρ j).1) ∧ u = uo (fun j => (ρ j).1) then 1 else 0 := by
    intro u
    let g : (Fin m → NL n) → Fin m → List (Fin n) := fun ρ j => (ρ j).1
    have h2 : {r | VV u r} = g '' ((univ.filter fun ρ => C.Base (g ρ) ∧ u = uo (g ρ) :
        Finset (Fin m → NL n)) : Set (Fin m → NL n)) := by
      ext r
      simp only [Set.mem_ofPred_eq, hV, Set.mem_image, coe_filter, mem_univ, true_and]
      constructor
      · intro h
        have hrn : ∀ j, (r j).Nodup := by
          intro j
          by_cases h0 : r j = []
          · rw [h0]; exact List.nodup_nil
          · exact (h.1.2.2 j h0).1
        exact ⟨fun j => ⟨r j, hrn j⟩, h, rfl⟩
      · rintro ⟨ρ, h, rfl⟩; exact h
    rw [h2, Set.ncard_image_of_injective _ (fun a b h => funext fun j => Subtype.ext (congrFun h j)),
      Set.ncard_coe_finset, card_filter]
    push_cast
    rfl
  have h3 : ∑ u, (({r | VV u r}.ncard : ℕ) : ℤ) * ∑ σ, (if Cnd u σ then G u σ else 0) =
      ∑ ρ : Fin m → NL n, if C.Base (fun j => (ρ j).1) then
        ∑ σ, (if Cnd (uo fun j => (ρ j).1) σ then G (uo fun j => (ρ j).1) σ else 0) else 0 := by
    simp only [h1, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    by_cases hb : C.Base (fun j => (ρ j).1)
    · simp [hb]
    · simp [hb]
  rw [h3]
  have h4 : ∀ z ∈ Z, (((cycles C.R).ncard : ℤ) - (cycles (Qz z)).ncard) =
      ∑ ρ : Fin m → NL n, ∑ σ : Fin 5 → Fin (m + 1), ∑ l : {l : List (Fin 5) // l.Nodup},
        (iv (C.Good (fun j => (ρ j).1) σ l.1 ∧ Cyc C.R (C.W (fun j => (ρ j).1) σ l.1)) -
          iv (C.Good (fun j => (ρ j).1) σ l.1 ∧ Cyc (Qz z) (C.W (fun j => (ρ j).1) σ l.1))) := by
    intro z hz
    rw [C.count (Sim.self C), C.count (hQ z hz)]
    simp only [sum_sub_distrib]
    ring
  rw [sum_congr rfl h4, sum_comm]
  refine sum_le_sum fun ρ _ => ?_
  rw [sum_comm]
  by_cases hb : C.Base (fun j => (ρ j).1)
  · rw [if_pos hb]
    refine sum_le_sum fun σ _ => ?_
    rw [sum_comm]
    by_cases hm : C.Mt (fun j => (ρ j).1) σ
    · rw [if_pos ((hC _ _ hb).2 hm)]
      refine (hG _ _ hb hm).trans (le_of_eq (sum_congr rfl fun l _ => ?_))
      by_cases hw : Wd σ l.1
      · have hg : C.Good (fun j => (ρ j).1) σ l.1 := ⟨hb, hm, hw, l.2⟩
        simp [hw, hg]
      · have hg : ¬C.Good (fun j => (ρ j).1) σ l.1 := fun h => hw h.wd
        simp [hw, hg]
    · rw [if_neg fun h => hm ((hC _ _ hb).1 h)]
      have hg : ∀ l, ¬C.Good (fun j => (ρ j).1) σ l := fun l h => hm h.mt
      simp [hg]
  · rw [if_neg hb]
    have hg : ∀ σ l, ¬C.Good (fun j => (ρ j).1) σ l := fun σ l h => hb h.base
    simp [hg]

end Ctx
end OMA.NG

namespace OMA.NG
open OMA.S_opg_adams_conjecture (cycles reverse)
open Classical Finset
namespace Ctx
variable {n m : ℕ} {C : Ctx n m} {r : Fin m → List (Fin n)} {σ : Fin 5 → Fin (m + 1)} {l : List (Fin 5)}

/-- Last vertex of the block of `q`. -/
def en (C : Ctx n m) (r : Fin m → List (Fin n)) (σ : Fin 5 → Fin (m + 1)) (q : Fin 5) : Fin n :=
  lst C.V (pth r σ) q

theorem en_zero {q : Fin 5} (h : σ q = 0) : C.en r σ q = C.V q := by
  unfold en lst; simp [pth_zero h]

theorem en_succ {q : Fin 5} {j : Fin m} (h : σ q = j.succ) (hj : r j ≠ []) :
    C.en r σ q = (r j).getLast hj := by
  unfold en lst; simp only [pth_succ h]; exact List.getLast_cons hj

theorem Good.en_ext (h : C.Good r σ l) {q : Fin 5} (hq : σ q ≠ 0) : ∀ i, C.en r σ q ≠ C.V i := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hq
  rw [en_succ hj.symm (h.ne hj.symm)]
  exact (h.base.2.2 j (h.ne hj.symm)).2.1 _ (List.getLast_mem _)

theorem Good.cyc_iff' (h : C.Good r σ l) {Q : Fin n → Fin n → Prop} (hQ : C.Sim Q) :
    Cyc Q (C.W r σ l) ↔ (∀ q ∈ l, ∀ x ∈ (pth r σ q).head?, Q (C.V q) x) ∧
      ∀ p ∈ l.zip (l.rotate 1), Q (C.en r σ p.1) (C.V p.2) := h.cyc_iff hQ

theorem Good.head_ext (h : C.Good r σ l) {q : Fin 5} {x : Fin n} (hx : x ∈ (pth r σ q).head?) :
    ∀ i, x ≠ C.V i := h.ext q x (List.mem_of_mem_head? hx)

/-! ### Core arcs -/

theorem sim_core (C : Ctx n m) {x y : Fin 5} (hxy : C.R (C.V x) (C.V y)) :
    C.Sim (reverse C.R (C.V x) (C.V y)) where
  irr i := by
    rintro (h | ⟨h1, h2⟩)
    · exact C.irr i h.1
    · rw [← h1, ← h2] at hxy; exact C.irr i hxy
  asym i j := by
    rintro (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
    · exact C.asym _ _ h.1 h'.1
    · exact h.2 ⟨h2', h1'⟩
    · exact h'.2 ⟨h2, h1⟩
    · rw [← h2, h1'] at hxy; exact C.irr _ hxy
  ext a b ha hb := by
    constructor
    · rintro (h | h)
      · exact h.1
      · exact absurd h.1 (ha y)
    · exact fun h => Or.inl ⟨h, fun e => ha x e.1⟩
  exit q a ha := by
    rintro (h | h)
    · exact h.1
    · exact absurd h.2 (ha x)

theorem two_mem {a b c : Fin 5} (hl : l.length = 2) (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) :
    c = a ∨ c = b := by
  obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all

theorem core_pt (h : C.Good r σ l) {x y : Fin 5} (hxy : C.R (C.V x) (C.V y))
    (ok : Fin 5 × Fin 5 → Bool) (hok : ∀ p, ok p = true ↔ C.R (C.en r σ p.1) (C.V p.2))
    (hc : (∃ q, σ q ≠ 0) ∨ 3 ≤ l.length) (F : List (Fin 5 × Fin 5) → ℤ)
    (h0 : F [] = if (x, y) ∈ l.zip (l.rotate 1) ∧ σ x = 0 then 1 else 0)
    (h1 : ∀ p, F [p] = if p = (y, x) ∧ σ y = 0 then -1 else 0) (h2 : ∀ a b t, F (a :: b :: t) = 0) :
    F ((l.zip (l.rotate 1)).filter (!ok ·)) =
      iv (Cyc C.R (C.W r σ l)) - iv (Cyc (reverse C.R (C.V x) (C.V y)) (C.W r σ l)) := by
  have hne : x ≠ y := by rintro rfl; exact C.irr _ hxy
  have hS := C.sim_core hxy
  have hrev : ∀ p : Fin 5 × Fin 5, reverse C.R (C.V x) (C.V y) (C.en r σ p.1) (C.V p.2) ↔
      (C.R (C.en r σ p.1) (C.V p.2) ∧ ¬(σ p.1 = 0 ∧ p = (x, y))) ∨ (σ p.1 = 0 ∧ p = (y, x)) := by
    rintro ⟨a, b⟩
    by_cases ha : σ a = 0
    · simp only [en_zero ha, reverse, C.Vinj.eq_iff, Prod.mk.injEq, ha, true_and]
    · have := h.en_ext ha
      simp [reverse, this, ha]
  have hcQ : Cyc (reverse C.R (C.V x) (C.V y)) (C.W r σ l) ↔ ∀ p ∈ l.zip (l.rotate 1),
      (C.R (C.en r σ p.1) (C.V p.2) ∧ ¬(σ p.1 = 0 ∧ p = (x, y))) ∨ (σ p.1 = 0 ∧ p = (y, x)) := by
    rw [h.cyc_iff' hS, and_iff_right]
    · exact forall₂_congr fun p _ => hrev p
    · exact fun q _ z hz => Or.inl ⟨h.start q z hz, fun e => h.head_ext hz y e.2⟩
  have hcR : Cyc C.R (C.W r σ l) ↔ ∀ p ∈ l.zip (l.rotate 1), C.R (C.en r σ p.1) (C.V p.2) := h.cycR_iff
  have hbad : ∀ p, p ∈ (l.zip (l.rotate 1)).filter (!ok ·) ↔
      p ∈ l.zip (l.rotate 1) ∧ ¬C.R (C.en r σ p.1) (C.V p.2) := by
    intro p; rw [List.mem_filter, ← hok]; simp
  have hnd : ((l.zip (l.rotate 1)).filter (!ok ·)).Nodup := (cyc_nodup h.nd).filter _
  generalize (l.zip (l.rotate 1)).filter (!ok ·) = M at hbad hnd
  rcases M with _ | ⟨p, _ | ⟨p', t⟩⟩
  · have hall : ∀ p ∈ l.zip (l.rotate 1), C.R (C.en r σ p.1) (C.V p.2) := by
      intro p hp; by_contra hn; simpa using (hbad p).2 ⟨hp, hn⟩
    rw [h0, iv_pos (hcR.2 hall)]
    by_cases hx : (x, y) ∈ l.zip (l.rotate 1) ∧ σ x = 0
    · rw [if_pos hx, iv_neg]
      · rfl
      · intro hQ
        rcases hcQ.1 hQ _ hx.1 with e | e
        · exact e.2 ⟨hx.2, rfl⟩
        · exact hne (Prod.ext_iff.1 e.2).1
    · rw [if_neg hx, iv_pos]
      · rfl
      · refine hcQ.2 fun p hp => Or.inl ⟨hall p hp, ?_⟩
        rintro ⟨e1, rfl⟩
        exact hx ⟨hp, e1⟩
  · have hp := (hbad p).1 (by simp)
    rw [h1, iv_neg fun hR => hp.2 (hcR.1 hR p hp.1)]
    by_cases hx : p = (y, x) ∧ σ y = 0
    · rw [if_pos hx, iv_pos]
      · rfl
      · obtain ⟨rfl, hy⟩ := hx
        refine hcQ.2 fun p' hp' => ?_
        by_cases e : p' = (y, x)
        · subst e; exact Or.inr ⟨hy, rfl⟩
        · left
          constructor
          · by_contra hn
            exact e (by simpa using (hbad p').2 ⟨hp', hn⟩)
          · rintro ⟨e1, rfl⟩
            have hlen := cyc_two h.nd hne hp' hp.1
            rcases hc with ⟨q, hq⟩ | hc
            · rcases two_mem hlen hne (cyc_mem hp').1 (cyc_mem hp').2 (h.wd.2.2 q hq) with rfl | rfl
              · exact hq e1
              · exact hq hy
            · omega
    · rw [if_neg hx, iv_neg]
      · rfl
      · intro hQ
        rcases hcQ.1 hQ p hp.1 with e | e
        · exact hp.2 e.1
        · refine hx ⟨e.2, ?_⟩
          have := e.1
          rwa [e.2] at this
  · have hp := (hbad p).1 (by simp)
    have hp' := (hbad p').1 (by simp)
    rw [h2, iv_neg fun hR => hp.2 (hcR.1 hR p hp.1), iv_neg]
    · rfl
    · intro hQ
      have e1 := ((hcQ.1 hQ p hp.1).resolve_left fun e => hp.2 e.1).2
      have e2 := ((hcQ.1 hQ p' hp'.1).resolve_left fun e => hp'.2 e.1).2
      rw [e1, e2] at hnd
      simp at hnd

/-- Words without exterior runs. -/
theorem core_pt_short (h : C.Good r σ l) (hc : ¬((∃ q, σ q ≠ 0) ∨ 3 ≤ l.length))
    (Q : Fin n → Fin n → Prop) : ¬Cyc Q (C.W r σ l) := by
  push Not at hc
  intro hQ
  have hl : ∀ l : List (Fin 5), (bw C.V (pth r σ) l).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [bw_cons, pth_zero (hc.1 a)]; simp [ih]
  have := hQ.2.1
  unfold Ctx.W at this
  rw [hl] at this
  omega

/-! ### Boundary arcs -/

theorem sim_pair (C : Ctx n m) {a : Fin 5} {z : Fin n} (hz : ∀ i, z ≠ C.V i) (haz : C.R (C.V a) z) :
    C.Sim (reverse C.R (C.V a) z) where
  irr i := by
    rintro (h | ⟨h1, h2⟩)
    · exact C.irr i h.1
    · exact hz a (h1.symm.trans h2)
  asym i j := by
    rintro (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
    · exact C.asym _ _ h.1 h'.1
    · exact h.2 ⟨h2', h1'⟩
    · exact h'.2 ⟨h2, h1⟩
    · exact hz a (h1.symm.trans h2')
  ext x b ha hb := by
    constructor
    · rintro (h | h)
      · exact h.1
      · exact absurd h.2 (hb a)
    · exact fun h => Or.inl ⟨h, fun e => ha a e.1⟩
  exit q x hx := by
    rintro (h | h)
    · exact h.1
    · exact absurd h.1.symm (hz q)

theorem pair_pt (h : C.Good r σ l) {j : Fin m} {a : Fin 5} (hja : C.okP j a) (Z : Finset (Fin n))
    (hZ : ∀ z, z ∈ Z ↔ C.el j z)
    (ok : Fin 5 × Fin 5 → Bool) (hok : ∀ p, ok p = true ↔ C.R (C.en r σ p.1) (C.V p.2))
    (F : List (Fin 5 × Fin 5) → ℤ) (K : Fin 5 × Fin 5 → Prop) (fx : Prop)
    (h0 : F [] = if σ a = j.succ then 1 else 0)
    (h1 : ∀ p, F [p] = if K p then -1 else 0) (h2 : ∀ a b t, F (a :: b :: t) = 0)
    (hK : ∀ p, σ p.1 ≠ 0 → p.2 = a → C.el j (C.en r σ p.1) → K p)
    (hfx : fx → ∃ z, σ a = j.succ ∧ r j = [z]) :
    F ((l.zip (l.rotate 1)).filter (!ok ·)) + iv (l = [a] ∧ fx) ≤
      ∑ z ∈ Z, (iv (Cyc C.R (C.W r σ l)) - iv (Cyc (reverse C.R (C.V a) z) (C.W r σ l))) := by
  have hZe : ∀ z ∈ Z, (∀ i, z ≠ C.V i) ∧ C.R (C.V a) z := fun z hz =>
    ⟨C.elK j z ((hZ z).1 hz), C.slotR j a z hja ((hZ z).1 hz)⟩
  have hcQ : ∀ z ∈ Z, (Cyc (reverse C.R (C.V a) z) (C.W r σ l) ↔
      (∀ q ∈ l, ∀ x ∈ (pth r σ q).head?, ¬(q = a ∧ x = z)) ∧ ∀ p ∈ l.zip (l.rotate 1),
      C.R (C.en r σ p.1) (C.V p.2) ∨ (C.en r σ p.1 = z ∧ p.2 = a)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hZe z hz
    rw [h.cyc_iff' (C.sim_pair hz1 hz2)]
    refine and_congr (forall₂_congr fun q _ => forall₂_congr fun x hx => ?_)
      (forall₂_congr fun p _ => ?_)
    · constructor
      · rintro (e | e)
        · rintro ⟨rfl, rfl⟩; exact e.2 ⟨rfl, rfl⟩
        · exact absurd e.1.symm (hz1 q)
      · exact fun e => Or.inl ⟨h.start q x hx, fun e' => e ⟨C.Vinj e'.1, e'.2⟩⟩
    · unfold reverse
      rw [C.Vinj.eq_iff]
      have : ¬(C.V p.2 = z) := fun e => hz1 _ e.symm
      simp [this]
  have hcR : Cyc C.R (C.W r σ l) ↔ ∀ p ∈ l.zip (l.rotate 1), C.R (C.en r σ p.1) (C.V p.2) := h.cycR_iff
  have hbad : ∀ p, p ∈ (l.zip (l.rotate 1)).filter (!ok ·) ↔
      p ∈ l.zip (l.rotate 1) ∧ ¬C.R (C.en r σ p.1) (C.V p.2) := by
    intro p; rw [List.mem_filter, ← hok]; simp
  have hnd : ((l.zip (l.rotate 1)).filter (!ok ·)).Nodup := (cyc_nodup h.nd).filter _
  have hen : fx → ∃ z, σ a = j.succ ∧ C.en r σ a = z ∧ C.el j z ∧ C.W r σ [a] = [C.V a, z] := by
    intro hf
    obtain ⟨z, e1, e2⟩ := hfx hf
    refine ⟨z, e1, ?_, ?_, ?_⟩
    · rw [en_succ e1 (h.ne e1)]; simp [e2]
    · obtain ⟨x, t, e3, e4⟩ := h.head e1
      rw [e2, List.cons.injEq] at e3
      rwa [e3.1]
    · simp [Ctx.W, bw, pth_succ e1, e2]
  have hfb : l = [a] ∧ fx → (a, a) ∈ l.zip (l.rotate 1) ∧ ¬C.R (C.en r σ a) (C.V a) := by
    rintro ⟨rfl, hf⟩
    obtain ⟨z, e1, e2, e3, _⟩ := hen hf
    exact ⟨by simp, by rw [e2]; exact C.asym _ _ (C.slotR j a z hja e3)⟩
  generalize (l.zip (l.rotate 1)).filter (!ok ·) = M at hbad hnd
  rcases M with _ | ⟨p, _ | ⟨p', t⟩⟩
  · have hall : ∀ p ∈ l.zip (l.rotate 1), C.R (C.en r σ p.1) (C.V p.2) := by
      intro p hp; by_contra hn; simpa using (hbad p).2 ⟨hp, hn⟩
    rw [h0, iv_pos (hcR.2 hall), iv_neg (fun hf => (hfb hf).2 (hall _ (hfb hf).1)), add_zero]
    have hnn : ∀ z ∈ Z, 0 ≤ 1 - iv (Cyc (reverse C.R (C.V a) z) (C.W r σ l)) :=
      fun z _ => sub_nonneg.2 (iv_le _)
    by_cases hs : σ a = j.succ
    · rw [if_pos hs]
      obtain ⟨x, t, e1, e2⟩ := h.head hs
      have hx := (hZ x).2 e2
      refine le_trans ?_ (single_le_sum hnn hx)
      rw [iv_neg]
      · simp
      · intro hQ
        refine ((hcQ x hx).1 hQ).1 a (h.wd.2.2 a (by rw [hs]; exact Fin.succ_ne_zero j)) x ?_ ⟨rfl, rfl⟩
        rw [pth_succ hs, e1]; rfl
    · rw [if_neg hs]; exact sum_nonneg hnn
  · have hp := (hbad p).1 (by simp)
    rw [h1, iv_neg fun hR => hp.2 (hcR.1 hR p hp.1)]
    by_cases hex : ∃ z ∈ Z, Cyc (reverse C.R (C.V a) z) (C.W r σ l)
    · have hz : ∀ z ∈ Z, Cyc (reverse C.R (C.V a) z) (C.W r σ l) → C.en r σ p.1 = z ∧ p.2 = a :=
        fun z hz hQ => (((hcQ z hz).1 hQ).2 p hp.1).resolve_left hp.2
      obtain ⟨z, hzZ, hQ⟩ := hex
      obtain ⟨e1, e2⟩ := hz z hzZ hQ
      have hs : σ p.1 ≠ 0 := fun hs => (hZe z hzZ).1 p.1 (by rw [← e1, en_zero hs])
      rw [if_pos (hK p hs e2 (by rw [e1]; exact (hZ z).1 hzZ)), iv_neg]
      · have : ∀ z' ∈ Z, (if z = z' then (-1 : ℤ) else 0) ≤
            0 - iv (Cyc (reverse C.R (C.V a) z') (C.W r σ l)) := by
          intro z' hz'
          split_ifs with e
          · have := iv_le (Cyc (reverse C.R (C.V a) z') (C.W r σ l)); omega
          · rw [iv_neg fun hQ' => e (e1.symm.trans (hz z' hz' hQ').1)]; rfl
        refine le_trans ?_ (sum_le_sum this)
        rw [sum_ite_eq, if_pos hzZ]; rfl
      · rintro ⟨rfl, hf⟩
        obtain ⟨_, _, _, _, e4⟩ := hen hf
        have := hQ.2.1
        rw [e4] at this
        simp at this
    · push Not at hex
      rw [sum_eq_zero fun z hz => by rw [iv_neg (hex z hz)]; rfl]
      by_cases hf : l = [a] ∧ fx
      · have hpa : p = (a, a) := by
          have := hp.1
          rw [hf.1] at this
          simpa using this
        obtain ⟨z, e1, e2, e3, _⟩ := hen hf.2
        rw [iv_pos hf, if_pos (hK p (by rw [hpa, e1]; exact Fin.succ_ne_zero j) (by rw [hpa])
          (by rw [hpa, e2]; exact e3))]
        rfl
      · rw [iv_neg hf]; split_ifs <;> simp
  · have hp := (hbad p).1 (by simp)
    have hp' := (hbad p').1 (by simp)
    have hne : p ≠ p' := by rintro rfl; simp at hnd
    rw [h2, iv_neg fun hR => hp.2 (hcR.1 hR p hp.1), iv_neg, sum_eq_zero]
    · rfl
    · intro z hz
      rw [iv_neg]
      · rfl
      · intro hQ
        have e1 := ((((hcQ z hz).1 hQ).2 p hp.1).resolve_left hp.2).2
        have e2 := ((((hcQ z hz).1 hQ).2 p' hp'.1).resolve_left hp'.2).2
        obtain ⟨p1, p2⟩ := p
        obtain ⟨p1', p2'⟩ := p'
        simp only at e1 e2
        subst e1 e2
        exact hne (by rw [cyc_snd_unique h.nd hp.1 hp'.1])
    · rintro ⟨rfl, _⟩
      have a1 := hp.1
      have a2 := hp'.1
      simp at a1 a2
      exact hne (a1.trans a2.symm)

theorem fix_le {a : Fin 5} (fx : Prop) [Decidable fx] (D : List (Fin 5) → Prop)
    [DecidablePred D] (hD : fx → D [a]) : (if fx then (1 : ℤ) else 0) ≤
      ∑ l : {l : List (Fin 5) // l.Nodup}, if D l.1 then iv (l.1 = [a] ∧ fx) else 0 := by
  have hn : ∀ l ∈ (univ : Finset {l : List (Fin 5) // l.Nodup}),
      0 ≤ if D l.1 then iv (l.1 = [a] ∧ fx) else 0 := fun l _ => by
    split_ifs
    · exact iv_nonneg _
    · exact le_rfl
  by_cases hf : fx
  · rw [if_pos hf]
    refine le_trans ?_ (single_le_sum hn (mem_univ ⟨[a], List.nodup_singleton a⟩))
    rw [if_pos (hD hf), iv_pos ⟨rfl, hf⟩]
  · rw [if_neg hf]; exact sum_nonneg hn

/-! ### End types of records -/

/-- End label of each slot. -/
def uo {N : ℕ} [NeZero N] (enc : Fin n → ℕ) (r : Fin m → List (Fin n)) (j : Fin m) : Fin N :=
  match (r j).getLast? with
  | none => 0
  | some z => Fin.ofNat N (enc z)

theorem uo_val {N : ℕ} [NeZero N] {enc : Fin n → ℕ} (henc : ∀ z, 0 < enc z ∧ enc z < N) {j : Fin m}
    {z : Fin n} (hz : z ∈ (r j).getLast?) : ((uo enc r j : Fin N)).1 = enc z := by
  unfold uo
  rw [Option.mem_def.1 hz]
  exact Nat.mod_eq_of_lt (henc z).2

theorem uo_eq_zero {N : ℕ} [NeZero N] {enc : Fin n → ℕ} (henc : ∀ z, 0 < enc z ∧ enc z < N) (j : Fin m) :
    (uo enc r j : Fin N) = 0 ↔ r j = [] := by
  constructor
  · intro h
    by_contra h0
    have := uo_val (N := N) henc (r := r) (j := j) (List.getLast?_eq_some_getLast h0)
    rw [h] at this
    have h2 := (henc ((r j).getLast h0)).1
    simp at this
    omega
  · intro h; unfold uo; rw [h]; rfl

theorem valid_iff (C : Ctx n m) {N : ℕ} [NeZero N] {enc : Fin n → ℕ} (henc : ∀ z, 0 < enc z ∧ enc z < N)
    {K : Finset (Fin n)} (hK : ∀ x, x ∉ K ↔ ∀ i, x ≠ C.V i) {E : Fin m → Fin n → Prop}
    (hE : ∀ j x, x ∉ K → (E j x ↔ C.el j x)) (u : Fin m → Fin N) (r : Fin m → List (Fin n)) :
    (#{j | r j ≠ []} ≤ 4 ∧ (∀ i j, i ≠ j → (r i).Disjoint (r j)) ∧ ∀ j, if u j = 0 then r j = [] else
      (r j).Nodup ∧ (∀ x ∈ r j, x ∉ K) ∧ (r j).IsChain C.R ∧ (∃ x ∈ (r j).head?, E j x) ∧
      ∃ z ∈ (r j).getLast?, enc z = (u j).1) ↔ C.Base r ∧ u = uo enc r := by
  unfold Base
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, fun j hj => ?_⟩, funext fun j => ?_⟩
    · have := h3 j
      split_ifs at this with h0
      · exact absurd this hj
      · obtain ⟨a1, a2, a3, ⟨x, a4, a5⟩, _⟩ := this
        exact ⟨a1, fun x hx => (hK x).1 (a2 x hx), a3, x, a4,
          (hE j x (a2 x (List.mem_of_mem_head? a4))).1 a5⟩
    · have := h3 j
      split_ifs at this with h0
      · rw [h0, (uo_eq_zero henc j).2 this]
      · obtain ⟨_, _, _, _, z, a4, a5⟩ := this
        exact Fin.ext (by rw [uo_val henc a4, a5])
  · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
    refine ⟨h1, h2, fun j => ?_⟩
    by_cases h0 : r j = []
    · rw [if_pos ((uo_eq_zero henc j).2 h0)]; exact h0
    · rw [if_neg fun h => h0 ((uo_eq_zero henc j).1 h)]
      obtain ⟨a1, a2, a3, x, a4, a5⟩ := h3 j h0
      have hz := List.getLast?_eq_some_getLast h0
      exact ⟨a1, fun x hx => (hK x).2 (a2 x hx), a3,
        ⟨x, a4, (hE j x ((hK x).2 (a2 x (List.mem_of_mem_head? a4)))).2 a5⟩, _, hz, (uo_val henc hz).symm⟩

theorem mt_iff (C : Ctx n m) {N : ℕ} [NeZero N] {enc : Fin n → ℕ} (henc : ∀ z, 0 < enc z ∧ enc z < N)
    (r : Fin m → List (Fin n)) (σ : Fin 5 → Fin (m + 1)) :
    ((∀ j, #{q | σ q = j.succ} = if (uo enc r j : Fin N) ≠ 0 then 1 else 0) ∧
      ∀ q j, σ q = j.succ → C.okP j q) ↔ C.Mt r σ := by
  unfold Mt
  refine and_congr (forall_congr' fun j => ?_) Iff.rfl
  by_cases h : r j = []
  · rw [if_neg (not_not.2 ((uo_eq_zero henc j).2 h)), if_neg (not_not.2 h)]
  · rw [if_pos fun h' => h ((uo_eq_zero henc j).1 h'), if_pos h]

theorem uo_ne_zero {N : ℕ} [NeZero N] {enc : Fin n → ℕ} (henc : ∀ z, 0 < enc z ∧ enc z < N)
    (hb : C.Base r) (hm : C.Mt r σ) : (uo enc r : Fin m → Fin N) ≠ 0 ↔ ∃ q, σ q ≠ 0 := by
  rw [Function.ne_iff]
  constructor
  · rintro ⟨j, hj⟩
    have h1 : r j ≠ [] := fun h => hj ((uo_eq_zero henc j).2 h)
    have := hm.1 j
    rw [if_pos h1] at this
    obtain ⟨q, hq⟩ := card_pos.1 (by rw [this]; exact Nat.one_pos)
    exact ⟨q, by rw [(mem_filter.1 hq).2]; exact Fin.succ_ne_zero j⟩
  · rintro ⟨q, hq⟩
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hq
    refine ⟨j, fun h => ?_⟩
    have h1 := (uo_eq_zero henc j).1 h
    have := hm.1 j
    rw [if_neg (not_not.2 h1), card_eq_zero] at this
    exact absurd (mem_filter.2 ⟨mem_univ q, hj.symm⟩) (by rw [this]; simp)

end Ctx
end OMA.NG

namespace OMA.NG
open OMA.S_opg_adams_conjecture (cycles reverse)
open Classical Finset Function Fin.NatCast

/-! ## Stars with named outlets -/

theorem nc {k : ℕ} [NeZero k] {a : ℕ} (h : a < k) : ((a : ℕ) : Fin k) = ⟨a, h⟩ :=
  Fin.ext (by rw [Fin.val_natCast]; exact Nat.mod_eq_of_lt h)

noncomputable section Star
variable {n : ℕ} (R : Fin n → Fin n → Prop) (v : Fin n) (h : Fin 4 ↪ Fin n) (nm : Fin 2 ↪ Fin n) (s : Fin 4)

def V5 (x : Fin 5) : Fin n := if x = 4 then v else h ↑x.1
def colx (x : Fin n) : ℕ := ∑ i : Fin 4, if R (h i) x then 2 ^ i.1 else 0
def encx (z : Fin n) : ℕ := if hx : ∃ a, z = nm a then 17 + (choose hx).1 else 1 + colx R h z
def cEx (e : ℕ) : ℕ := if e ≤ 16 then e - 1 else colx R h (nm ↑(e - 17))
def okPx (j : Fin 6) (r : Fin 5) : Prop :=
  j.1 ≠ 2 + s.1 ∧ r.1 < 4 ∧ if j.1 < 2 then Nat.testBit (colx R h (nm ↑j.1)) r.1 else j.1 = 2 + r.1
def elx (j : Fin 6) (x : Fin n) : Prop :=
  x ∉ insert v (univ.image h) ∧ if j.1 < 2 then x = nm ↑j.1 else R (h ↑(j.1 - 2)) x ∧ ∀ a, x ≠ nm a

theorem five (q : Fin 5) : q = 4 ∨ ∃ i : Fin 4, q = i.castSucc := by
  rcases Fin.eq_castSucc_or_eq_last q with ⟨i, hi⟩ | hq
  · exact Or.inr ⟨i, hi⟩
  · exact Or.inl hq

theorem V5_four : V5 v h 4 = v := if_pos rfl
theorem V5_cast (i : Fin 4) : V5 v h i.castSucc = h i := by
  unfold V5
  rw [if_neg (by have := i.2; simp [Fin.ext_iff]; omega)]
  congr 1
  rw [nc (k := 4) (a := (i.castSucc).1) i.2]
  rfl

theorem notK (x : Fin n) : x ∉ insert v (univ.image h) ↔ ∀ i, x ≠ V5 v h i := by
  constructor
  · intro hx i e
    apply hx
    rcases five i with rfl | ⟨i, rfl⟩
    · rw [e, V5_four]; simp
    · rw [e, V5_cast]; simp
  · intro hx hm
    rcases mem_insert.1 hm with rfl | hm
    · exact hx 4 (V5_four _ _).symm
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hm
      exact hx i.castSucc (V5_cast _ _ i).symm

theorem col_lt (x : Fin n) : colx R h x < 16 := by
  unfold colx
  have h3 : (3 : Fin 4).1 = 3 := rfl
  rw [Fin.sum_univ_four]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]; split_ifs <;> decide

theorem col_bit (x : Fin n) (i : Fin 4) : Nat.testBit (colx R h x) i.1 = true ↔ R (h i) x := by
  unfold colx
  rw [Fin.sum_univ_four]
  fin_cases i <;> by_cases h0 : R (h 0) x <;> by_cases h1 : R (h 1) x <;>
    by_cases h2 : R (h 2) x <;> by_cases h3 : R (h 3) x <;> simp [h0, h1, h2, h3] <;> decide

theorem enc_nm (a : Fin 2) : encx R h nm (nm a) = 17 + a.1 := by
  have hx : ∃ b, nm a = nm b := ⟨a, rfl⟩
  have h1 : encx R h nm (nm a) = 17 + (choose hx).1 := dif_pos hx
  rw [h1, ← nm.injective (choose_spec hx)]

theorem enc_ord {z : Fin n} (hz : ∀ a, z ≠ nm a) : encx R h nm z = 1 + colx R h z :=
  dif_neg fun ⟨a, ha⟩ => hz a ha

theorem enc_lt (z : Fin n) : 0 < encx R h nm z ∧ encx R h nm z < 19 := by
  by_cases hz : ∃ a, z = nm a
  · obtain ⟨a, rfl⟩ := hz
    rw [enc_nm]; have := a.2; omega
  · push Not at hz
    rw [enc_ord R h nm hz]; have := col_lt R h z; omega

theorem cE_enc (z : Fin n) : cEx R h nm (encx R h nm z) = colx R h z := by
  unfold cEx
  by_cases hz : ∃ a, z = nm a
  · obtain ⟨a, rfl⟩ := hz
    rw [enc_nm, if_neg (by omega), Nat.add_sub_cancel_left, nc a.2]
  · push Not at hz
    rw [enc_ord R h nm hz, if_pos (by have := col_lt R h z; omega), Nat.add_sub_cancel_left]

/-- The rooted star as a core with labelled slots. -/
def star (hirr : ∀ i, ¬R i i) (htot : ∀ i j, i ≠ j → (R i j ↔ ¬R j i)) (hhv : ∀ i, h i ≠ v)
    (hv : ∀ x, R v x ↔ ∃ i, x = h i)
    (hs : ∀ x, (x ∉ insert v (univ.image h) ∧ R (h s) x) ↔ ∃ a, x = nm a) : Ctx n 6 where
  R := R
  V := V5 v h
  okP := okPx R h nm s
  el := elx R v h nm
  irr := hirr
  asym i j hij := (htot i j (by rintro rfl; exact hirr i hij)).1 hij
  Vinj := by
    intro a b hab
    rcases five a with rfl | ⟨a, rfl⟩ <;> rcases five b with rfl | ⟨b, rfl⟩
    · rfl
    · rw [V5_four, V5_cast] at hab; exact absurd hab.symm (hhv b)
    · rw [V5_four, V5_cast] at hab; exact absurd hab (hhv a)
    · rw [V5_cast, V5_cast] at hab; rw [h.injective hab]
  elK j x hx := (notK v h x).1 hx.1
  slot q x hx hR := by
    have hxK := (notK v h x).2 hx
    rcases five q with rfl | ⟨i, rfl⟩
    · rw [V5_four] at hR
      obtain ⟨i, rfl⟩ := (hv x).1 hR
      exact absurd (V5_cast v h i).symm (hx _)
    · rw [V5_cast] at hR
      have hi := i.2
      by_cases hn : ∃ a, x = nm a
      · obtain ⟨a, rfl⟩ := hn
        have ha := a.2
        refine ⟨⟨a.1, by omega⟩, ⟨by simp only; omega, hi, ?_⟩, hxK, ?_⟩
        · rw [if_pos (by exact ha), nc (k := 2) ha]
          exact (col_bit R h _ i).2 hR
        · rw [if_pos (by exact ha), nc (k := 2) ha]
      · push Not at hn
        have his : i.1 ≠ s.1 := by
          intro e
          obtain ⟨a, ha⟩ := (hs x).1 ⟨hxK, by rw [← Fin.ext e]; exact hR⟩
          exact hn a ha
        refine ⟨⟨2 + i.1, by omega⟩, ⟨by simp only; omega, hi, ?_⟩, hxK, ?_⟩
        · rw [if_neg (by simp only; omega)]; exact decide_eq_true rfl
        · rw [if_neg (by simp only; omega)]
          simp only [Nat.add_sub_cancel_left]
          rw [nc (k := 4) hi]
          exact ⟨hR, hn⟩
  slotR j q x hj hx := by
    obtain ⟨_, h1, h2⟩ := hj
    obtain ⟨_, h3⟩ := hx
    rcases five q with rfl | ⟨i, rfl⟩
    · exact absurd h1 (by decide)
    · rw [V5_cast]
      by_cases hjk : j.1 < 2
      · rw [if_pos hjk] at h2 h3
        rw [h3]; exact (col_bit R h _ i).1 h2
      · rw [if_neg hjk] at h2 h3
        replace h2 := of_decide_eq_true h2
        have := h3.1
        rw [h2, Nat.add_sub_cancel_left, nc (k := 4) h1] at this
        exact this
  uniq j j' q x hj hj' hx hx' := by
    obtain ⟨_, _, h2⟩ := hj
    obtain ⟨_, _, h2'⟩ := hj'
    obtain ⟨_, h3⟩ := hx
    obtain ⟨_, h3'⟩ := hx'
    by_cases a : j.1 < 2 <;> by_cases a' : j'.1 < 2
    · rw [if_pos a] at h3
      rw [if_pos a'] at h3'
      have := nm.injective (h3.symm.trans h3')
      rw [nc a, nc a'] at this
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
    · rw [if_pos a] at h3
      rw [if_neg a'] at h3'
      exact absurd h3 (h3'.2 _)
    · rw [if_neg a] at h3
      rw [if_pos a'] at h3'
      exact absurd h3' (h3.2 _)
    · rw [if_neg a] at h2
      rw [if_neg a'] at h2'
      exact Fin.ext ((of_decide_eq_true h2).trans (of_decide_eq_true h2').symm)
  sep j q q' x x' hj hj' hx hx' := by
    by_cases a : j.1 < 2
    · have h3 := hx.2
      have h3' := hx'.2
      rw [if_pos a] at h3 h3'
      exact Or.inr (h3.trans h3'.symm)
    · have h2 := hj.2.2
      have h2' := hj'.2.2
      rw [if_neg a] at h2 h2'
      replace h2 := of_decide_eq_true h2
      replace h2' := of_decide_eq_true h2'
      exact Or.inl (Fin.ext (by omega))
  four j hj := absurd hj.2.1 (by decide)

variable {R v h nm s}
variable {hirr : ∀ i, ¬R i i} {htot : ∀ i j, i ≠ j → (R i j ↔ ¬R j i)} {hhv : ∀ i, h i ≠ v}
  {hv : ∀ x, R v x ↔ ∃ i, x = h i}
  {hs : ∀ x, (x ∉ insert v (univ.image h) ∧ R (h s) x) ↔ ∃ a, x = nm a}
  {r : Fin 6 → List (Fin n)} {σ : Fin 5 → Fin (6 + 1)} {l : List (Fin 5)}

theorem val_en (hg : (star R v h nm s hirr htot hhv hv hs).Good r σ l) {q : Fin 5} (hq : σ q ≠ 0) :
    ((Ctx.uo (encx R h nm) r : Fin 6 → Fin 19) ↑((σ q).1 - 1)).1 =
      encx R h nm ((star R v h nm s hirr htot hhv hv hs).en r σ q) := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hq
  have hc : (((σ q).1 - 1 : ℕ) : Fin 6) = j := by
    rw [← hj, Fin.val_succ, Nat.add_sub_cancel, nc j.2]
  rw [hc, Ctx.en_succ hj.symm (hg.ne hj.symm)]
  exact Ctx.uo_val (enc_lt R h nm) (List.getLast?_eq_some_getLast _)

theorem core_adj (e5 : Fin 5 → Fin 5 → Bool) (h1 : ∀ b, e5 4 b = (b != 4)) (h2 : ∀ a, e5 a 4 = false)
    (hirr : ∀ i, ¬R i i) (htot : ∀ i j, i ≠ j → (R i j ↔ ¬R j i)) (hhv : ∀ i, h i ≠ v)
    (hv : ∀ x, R v x ↔ ∃ i, x = h i)
    (he : ∀ i j : Fin 4, R (h i) (h j) ↔ e5 i.castSucc j.castSucc = true) (a b : Fin 5) :
    e5 a b = true ↔ R (V5 v h a) (V5 v h b) := by
  rcases five b with rfl | ⟨b, rfl⟩
  · rw [h2, V5_four]
    simp only [Bool.false_eq_true, false_iff]
    rcases five a with rfl | ⟨a, rfl⟩
    · rw [V5_four]; exact hirr v
    · rw [V5_cast]; exact (htot v (h a) (hhv a).symm).1 ((hv _).2 ⟨a, rfl⟩)
  · rcases five a with rfl | ⟨a, rfl⟩
    · rw [h1, V5_four, V5_cast]
      refine iff_of_true ?_ ((hv _).2 ⟨b, rfl⟩)
      have := b.2
      simp [Fin.ext_iff]; omega
    · rw [V5_cast, V5_cast, he]

theorem ok_iff (hg : (star R v h nm s hirr htot hhv hv hs).Good r σ l) (e5 : Fin 5 → Fin 5 → Bool)
    (he : ∀ a b, e5 a b = true ↔ R (V5 v h a) (V5 v h b)) (p : Fin 5 × Fin 5) :
    (if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !Nat.testBit (cEx R h nm
      ((Ctx.uo (encx R h nm) r : Fin 6 → Fin 19) ↑((σ p.1).1 - 1)).1) p.2.1) = true ↔
    R ((star R v h nm s hirr htot hhv hv hs).en r σ p.1) (V5 v h p.2) := by
  by_cases h0 : σ p.1 = 0
  · rw [if_pos h0, Ctx.en_zero h0]; exact he _ _
  · rw [if_neg h0, val_en hg h0, cE_enc]
    have hz := hg.en_ext h0
    generalize (star R v h nm s hirr htot hhv hv hs).en r σ p.1 = z at hz ⊢
    replace hz : ∀ i, z ≠ V5 v h i := hz
    rw [htot _ _ (hz p.2)]
    rcases five p.2 with e | ⟨i, e⟩
    · rw [e, V5_four]
      have : ¬R v z := by
        intro hR
        obtain ⟨i, hi⟩ := (hv z).1 hR
        exact hz i.castSucc (by rw [V5_cast]; exact hi)
      simp [this]
    · rw [e, V5_cast, ← col_bit R h z i]
      have : (i.castSucc == (4 : Fin 5)) = false := by
        have := i.2
        simp [Fin.ext_iff]; omega
      rw [this]
      simp
end Star

theorem single_of_ends {α : Type*} {t : List α} {x : α} (hn : (x :: t).Nodup)
    (hl : (x :: t).getLast (List.cons_ne_nil _ _) = x) : t = [] := by
  by_contra h0
  rw [List.getLast_cons h0] at hl
  exact (List.nodup_cons.1 hn).1 (by rw [← hl]; exact List.getLast_mem h0)

theorem leaf_main : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H2_R1.H3 := by
  unfold OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H2_R1.H3
  intro b e5 n R hirr htot v h hhv hv s nm hs01 he K col cs hs _ enc cE okP el X j r hjr
  have he5 := core_adj (R := R) (v := v) (h := h) e5 (fun b => by fin_cases b <;> rfl) (fun a => by fin_cases a <;> rfl) hirr htot hhv hv he
  have hja : (star R v h nm s hirr htot hhv hv hs).okP j r := hjr
  have hrV : V5 v h r = h ↑r.1 := if_neg fun e => by
    have := hjr.2.1
    rw [e] at this
    exact absurd this (by decide)
  have key := (star R v h nm s hirr htot hhv hv hs).main_le
    (VV := fun (u : Fin 6 → Fin 19) (r : Fin 6 → List (Fin n)) => #{j | r j ≠ []} ≤ 4 ∧
      (∀ i j, i ≠ j → (r i).Disjoint (r j)) ∧ ∀ j, let q := r j; if u j = 0 then q = [] else q.Nodup ∧ (∀ x ∈ q, x ∉ K) ∧ q.IsChain R ∧
      (∃ x ∈ q.head?, el j x) ∧ ∃ z ∈ q.getLast?, enc z = (u j).1)
    (uo := Ctx.uo enc)
    (fun u r => Ctx.valid_iff (star R v h nm s hirr htot hhv hv hs) (enc_lt R h nm) (notK v h)
      (fun j x hx => Iff.rfl) u r)
    (Cnd := fun (u : Fin 6 → Fin 19) (σ : Fin 5 → Fin 7) => (∀ i, #{t | σ t = i.succ} = if u i ≠ 0 then 1 else 0) ∧ (∀ (t : Fin 5) (i : Fin 6), σ t = i.succ → okP i t))
    (fun r σ _ => Ctx.mt_iff (star R v h nm s hirr htot hhv hv hs) (enc_lt R h nm) r σ)
    (G := fun (u : Fin 6 → Fin 19) (σ : Fin 5 → Fin 7) =>
      let g t := (u ↑((σ t).1 - 1)).1
      let ok p := if σ p.1 = 0 then e5 p.1 p.2 else p.2 == 4 || !b (cE (g p.1)) p.2.1
      (∑ l ∈ ((univ : Finset {l : List _ // l.Nodup}).image (·.1)).filter fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ ∀ t, σ t ≠ 0 → t ∈ l,
      match (l.zip (l.rotate 1)).filter (!ok ·) with
      | [] => if σ r = j.succ then 1 else 0
      | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if g p.1 ≤ 16 then 2 + r.1 else g p.1 - 17) then -1 else 0
      | _ => 0) + if j.1 < 2 ∧ u = update (0 : Fin 6 → Fin 19) j ↑(17 + j.1) ∧ σ r = j.succ then 1 else 0)
    (univ.filter (el j)) (fun x => reverse R (h ↑r.1) x)
    (fun z hz => by
      have hz := (mem_filter.1 hz).2
      rw [← hrV]
      exact Ctx.sim_pair (star R v h nm s hirr htot hhv hv hs) ((notK v h z).1 hz.1)
        ((star R v h nm s hirr htot hhv hv hs).slotR j r z hja hz))
    (by
      intro q σ hb hm
      dsimp only
      rw [Ctx.sum_words]
      have hfx : (j.1 < 2 ∧ (Ctx.uo enc q : Fin 6 → Fin 19) = update (0 : Fin 6 → Fin 19) j ↑(17 + j.1) ∧
          σ r = j.succ) → (∃ z, σ r = j.succ ∧ q j = [z]) ∧ ∀ t, σ t ≠ 0 → t = r := by
        rintro ⟨h1, h2, h3⟩
        have hj0 : (Ctx.uo enc q : Fin 6 → Fin 19) j = ↑(17 + j.1) := by rw [h2, update_self]
        have hj1 : ((Ctx.uo enc q : Fin 6 → Fin 19) j).1 = 17 + j.1 := by
          rw [hj0, nc (k := 19) (by omega)]
        have hq0 : q j ≠ [] := by
          intro h0
          rw [(Ctx.uo_eq_zero (N := 19) (enc := enc) (enc_lt R h nm) j).2 h0] at hj1
          have hz : ((0 : Fin 19)).1 = 0 := rfl
          rw [hz] at hj1; omega
        constructor
        · refine ⟨nm ↑j.1, h3, ?_⟩
          obtain ⟨a1, _, _, x, a4, a5⟩ := hb.2.2 j hq0
          have a6 := a5.2
          rw [if_pos h1] at a6
          obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 a4
          have h5 := Ctx.uo_val (N := 19) (enc_lt R h nm) (List.getLast?_eq_some_getLast hq0)
          have h6 : (q j).getLast hq0 = nm ↑j.1 := by
            by_cases hn : ∃ a, (q j).getLast hq0 = nm a
            · obtain ⟨a, ha⟩ := hn
              rw [ha, enc_nm] at h5
              rw [ha]
              congr 1
              rw [nc h1]
              exact Fin.ext (by have := h5.symm.trans hj1; simp only; omega)
            · push Not at hn
              rw [enc_ord R h nm hn] at h5
              have h7 := h5.symm.trans hj1
              have := col_lt R h ((q j).getLast hq0)
              omega
          have h7 : t = [] := single_of_ends (x := x) (by rw [← ht]; exact a1) (by
            have : ∀ w (hw : w ≠ []), q j = w → w.getLast hw = nm ↑j.1 := by
              rintro w hw rfl; exact h6
            exact (this _ _ ht).trans a6.symm)
          rw [ht, h7, a6]
        · intro t ht
          obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 ht
          have h8 : ∀ i t, σ t = i.succ → (Ctx.uo enc q : Fin 6 → Fin 19) i ≠ 0 ∧
              ∀ t', σ t' = i.succ → t' = t := by
            intro i t hi
            have hc := hm.1 i
            have hq : q i ≠ [] := by
              intro h0
              rw [if_neg (not_not.2 h0), card_eq_zero] at hc
              exact absurd (mem_filter.2 ⟨mem_univ t, hi⟩) (by rw [hc]; simp)
            rw [if_pos hq] at hc
            exact ⟨fun h0 => hq ((Ctx.uo_eq_zero (N := 19) (enc := enc) (enc_lt R h nm) i).1 h0), fun t' ht' =>
              card_le_one.1 hc.le t' (by simp [ht']) t (by simp [hi])⟩
          have hij : i = j := by
            by_contra hne
            exact (h8 i t hi.symm).1 (by rw [h2, update_of_ne hne]; rfl)
          exact (h8 j r h3).2 t (by rw [← hij, hi])
      refine (add_le_add_right (Ctx.fix_le (a := r) _
        (fun l => l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ ∀ t, σ t ≠ 0 → t ∈ l)
        (fun hf => ⟨by simp, by simp, fun t ht => by simp [(hfx hf).2 t ht]⟩)) _).trans ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun l _ => ?_
      by_cases hw : Wd σ l.1
      · have hg : (star R v h nm s hirr htot hhv hv hs).Good q σ l.1 := ⟨hb, hm, hw, l.2⟩
        rw [if_pos hw, if_pos (show _ ∧ _ from hw), if_pos (show _ ∧ _ from hw)]
        have hp := Ctx.pair_pt hg hja (univ.filter (el j)) (fun z => by simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl)
          _ (ok_iff hg e5 he5) (fun M => match M with
            | [] => if σ r = j.succ then 1 else 0
            | [p] => if σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if ((Ctx.uo enc q : Fin 6 → Fin 19) ↑((σ p.1).1 - 1)).1 ≤ 16 then 2 + r.1 else ((Ctx.uo enc q : Fin 6 → Fin 19) ↑((σ p.1).1 - 1)).1 - 17) then -1 else 0
            | _ => 0)
          (fun p => σ p.1 ≠ 0 ∧ p.2 = r ∧ j.1 = (if ((Ctx.uo enc q : Fin 6 → Fin 19) ↑((σ p.1).1 - 1)).1 ≤ 16 then 2 + r.1 else ((Ctx.uo enc q : Fin 6 → Fin 19) ↑((σ p.1).1 - 1)).1 - 17))
          (j.1 < 2 ∧ (Ctx.uo enc q : Fin 6 → Fin 19) = update (0 : Fin 6 → Fin 19) j ↑(17 + j.1) ∧ σ r = j.succ)
          rfl (fun _ => by dsimp only; congr) (fun _ _ _ => rfl) (by
            intro p h1 h2 h3
            refine ⟨h1, h2, ?_⟩
            have h4 := val_en hg h1
            replace h4 : ((Ctx.uo enc q : Fin 6 → Fin 19) ↑((σ p.1).1 - 1)).1 = _ := h4
            rw [h4]
            have h5 := h3.2
            by_cases hjk : j.1 < 2
            · rw [if_pos hjk] at h5
              rw [h5, enc_nm, nc hjk, if_neg (by simp only; omega)]
              simp only; omega
            · rw [if_neg hjk] at h5
              rw [enc_ord R h nm h5.2, if_pos (by have := col_lt R h ((star R v h nm s hirr htot hhv hv hs).en q σ p.1); omega)]
              have h6 := hjr.2.2
              rw [if_neg hjk] at h6
              exact of_decide_eq_true h6)
          (fun hf => (hfx hf).1)
        change _ ≤ ∑ z ∈ _, (Ctx.iv (Cyc R _) - Ctx.iv (Cyc (reverse R (V5 v h r) z) _)) at hp
        rw [hrV] at hp
        exact hp
      · rw [if_neg hw, if_neg (show ¬(_ ∧ _) from hw), if_neg (show ¬(_ ∧ _) from hw)]; rfl)
  exact key

end OMA.NG

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H2_R1.H3 := OMA.NG.leaf_main
