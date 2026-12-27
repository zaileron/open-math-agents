import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H1_R1
import Mathlib

/-! # Flag C. From a tournament to labelled exterior records and walk counts. -/

namespace OMA.AdamBridge

open OMA.S_opg_adams_conjecture

/-! ## Simple directed paths -/

/-- The simple directed paths from `x` to `y` in the digraph `adj`: the duplicate-free vertex
lists that start at `x`, end at `y`, and have every pair of consecutive vertices adjacent
(`List.IsChain` is the current name of `List.Chain'`). -/
def pathSet {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : Set (List (Fin n)) :=
  {l | l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y}

/-- The number of simple directed paths from `x` to `y`. -/
noncomputable def pathCount {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : ℕ :=
  (pathSet adj x y).ncard

theorem mem_pathSet_iff {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) (l : List (Fin n)) :
    l ∈ pathSet adj x y ↔
      l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y :=
  Iff.rfl

/-! ## List facts -/

section ListFacts

variable {α : Type*}

theorem zip_cons_append_singleton (y : α) : ∀ (x : α) (t : List α),
    (x :: t).zip (t ++ [y]) = (x :: t).zip t ++ [((x :: t).getLast (List.cons_ne_nil x t), y)]
  | x, [] => by simp
  | x, z :: t => by
    rw [List.cons_append, List.zip_cons_cons, zip_cons_append_singleton y z t, List.zip_cons_cons]
    simp

theorem exists_eq_cons_of_head? {l : List α} {x : α} (hx : l.head? = some x) :
    ∃ t, l = x :: t :=
  List.head?_eq_some_iff.1 hx

/-- The arcs of the closed walk along `l` are the arcs of the path `l` and the closing arc. -/
theorem mem_zip_rotate_one {l : List α} {x y : α} (hx : l.head? = some x)
    (hy : l.getLast? = some y) (p : α × α) :
    p ∈ l.zip (l.rotate 1) ↔ p ∈ l.zip l.tail ∨ p = (y, x) := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  have hy' : (x :: t).getLast (List.cons_ne_nil x t) = y := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t)] at hy
    exact Option.some.inj hy
  have hrot : (x :: t).rotate 1 = t ++ [x] := by simp
  rw [hrot, zip_cons_append_singleton, List.mem_append, List.mem_singleton, hy', List.tail_cons]

/-- Rotating a list does not change the arcs of its closed walk. -/
theorem mem_zip_rotate_rotate (l : List α) (k : ℕ) (p : α × α) :
    p ∈ (l.rotate k).zip ((l.rotate k).rotate 1) ↔ p ∈ l.zip (l.rotate 1) := by
  have h1 : (l.rotate k).rotate 1 = (l.rotate 1).rotate k := by
    rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [h1, List.zip_eq_zipWith, List.zip_eq_zipWith,
    ← List.zipWith_rotate_distrib _ _ _ _ (by simp), List.mem_rotate]

theorem isChain_iff_forall_zip_tail (R : α → α → Prop) : ∀ l : List α,
    l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [x] => by simp
  | x :: y :: t => by
    rw [List.isChain_cons_cons, isChain_iff_forall_zip_tail R (y :: t)]
    simp

/-- In a duplicate-free list, no arc of the path ends at its first vertex. -/
theorem snd_ne_of_mem_zip_tail {l : List α} {x : α} (hl : l.Nodup) (hx : l.head? = some x)
    {p : α × α} (hp : p ∈ l.zip l.tail) : p.2 ≠ x := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  intro h
  have h2 : p.2 ∈ t := (List.of_mem_zip hp).2
  rw [h] at h2
  exact (List.nodup_cons.1 hl).1 h2

/-- A duplicate-free list is determined by its first vertex and its set of path arcs. -/
theorem eq_of_head_of_zip_tail : ∀ (l l' : List α), l.Nodup → l'.Nodup → l.head? = l'.head? →
    (∀ p, p ∈ l.zip l.tail ↔ p ∈ l'.zip l'.tail) → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | [x], [x'], _, _, h, _ => by simpa using h
  | [x], x' :: y' :: t', _, _, _, H => by
    exfalso
    have := (H (x', y')).2 (by simp)
    simp at this
  | x :: y :: t, [x'], _, _, _, H => by
    exfalso
    have := (H (x, y)).1 (by simp)
    simp at this
  | x :: y :: t, x' :: y' :: t', hl, hl', h, H => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    have hxy : y = y' := by
      have h1 := (H (x, y)).1 (by simp)
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd (List.of_mem_zip h1).1 (List.nodup_cons.1 hl').1
    subst hxy
    have key : ∀ p, p ∈ (y :: t).zip (y :: t).tail ↔ p ∈ (y :: t').zip (y :: t').tail := by
      intro p
      have hp := H p
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp ⊢
      constructor
      · intro hp1
        rcases hp.1 (Or.inr hp1) with h2 | h2
        · subst h2
          exact absurd (List.of_mem_zip hp1).1 (List.nodup_cons.1 hl).1
        · exact h2
      · intro hp1
        rcases hp.2 (Or.inr hp1) with h2 | h2
        · subst h2
          exact absurd (List.of_mem_zip hp1).1 (List.nodup_cons.1 hl').1
        · exact h2
    rw [eq_of_head_of_zip_tail (y :: t) (y :: t') hl.of_cons hl'.of_cons rfl key]

/-- A duplicate-free list from `a` to `b` whose path uses the arc `(a, b)` is `[a, b]`. -/
theorem eq_pair_of_mem_zip_tail {l : List α} {a b : α} (hl : l.Nodup) (ha : l.head? = some a)
    (hb : l.getLast? = some b) (hp : (a, b) ∈ l.zip l.tail) : l = [a, b] := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? ha
  rcases t with _ | ⟨y, t⟩
  · simp at hp
  · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at hp
    rcases hp with hy | hp
    · subst hy
      rcases t with _ | ⟨z, t⟩
      · rfl
      · exfalso
        have hmem : b ∈ z :: t := by
          rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hb
          exact List.mem_of_getLast? hb
        exact (List.nodup_cons.1 (List.nodup_cons.1 hl).2).1 hmem
    · exact absurd (List.of_mem_zip hp).1 (List.nodup_cons.1 hl).1

end ListFacts

/-! ## Finiteness -/

variable {n : ℕ}

theorem pathSet_finite (adj : Fin n → Fin n → Prop) (x y : Fin n) : (pathSet adj x y).Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro l hl
  have h := hl.1.length_le_card
  simpa using h

theorem cycles_finite (adj : Fin n → Fin n → Prop) : (cycles adj).Finite :=
  Set.toFinite _

/-! ## Cycles -/

theorem mem_cycles_iff (R : Fin n → Fin n → Prop) (C : Finset (Fin n × Fin n)) :
    C ∈ cycles R ↔ (∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
      C = (l.zip (l.rotate 1)).toFinset) ∧ ∀ p ∈ C, R p.1 p.2 := by
  constructor
  · rintro ⟨l, hnd, hlen, hR, rfl⟩
    exact ⟨⟨l, hnd, hlen, rfl⟩, fun p hp => hR p (List.mem_toFinset.1 hp)⟩
  · rintro ⟨⟨l, hnd, hlen, rfl⟩, hR⟩
    exact ⟨l, hnd, hlen, fun p hp => hR p (List.mem_toFinset.2 hp), rfl⟩

/-- (i) The cycles avoiding the arc `(a, b)` are the cycles of the reversed digraph avoiding
`(b, a)`. -/
theorem cycles_sdiff_eq (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b)
    (hba : ¬ adj b a) :
    cycles adj \ {C | (a, b) ∈ C} = cycles (reverse adj a b) \ {C | (b, a) ∈ C} := by
  ext C
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_cycles_iff]
  constructor
  · rintro ⟨⟨hshape, hR⟩, hC⟩
    refine ⟨⟨hshape, fun p hp => Or.inl ⟨hR p hp, ?_⟩⟩, fun h => hba (hR _ h)⟩
    rintro ⟨h1, h2⟩
    apply hC
    have : p = (a, b) := Prod.ext h1 h2
    rw [← this]
    exact hp
  · rintro ⟨⟨hshape, hR⟩, hC⟩
    refine ⟨⟨hshape, fun p hp => ?_⟩, fun h => ?_⟩
    · rcases hR p hp with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        apply hC
        have : p = (b, a) := Prod.ext h1 h2
        rw [← this]
        exact hp
    · rcases hR _ h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ⟨rfl, rfl⟩
      · exact hne h1

theorem three_le_length (R : Fin n → Fin n → Prop) (u v : Fin n) (hne : u ≠ v) (hvu : ¬ R v u)
    {l : List (Fin n)} (hl : l ∈ pathSet R v u) : 3 ≤ l.length := by
  obtain ⟨_, hch, hh, hlast⟩ := hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hlast
    exact absurd (hlast.symm.trans hh) hne
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hh hlast
    subst hh
    subst hlast
    exact absurd (List.isChain_pair.1 hch) hvu
  · simp

/-- Closing a path from `v` to `u` into its arc set (path arcs and the arc `(u, v)`) is
injective on the paths from `v` to `u`. -/
theorem injOn_closing (R : Fin n → Fin n → Prop) (u v : Fin n) :
    Set.InjOn (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) (pathSet R v u) := by
  rintro l ⟨hnd, _, hh, hlast⟩ l' ⟨hnd', _, hh', hlast'⟩ heq
  apply eq_of_head_of_zip_tail l l' hnd hnd' (hh.trans hh'.symm)
  intro p
  have hp : p ∈ l.zip (l.rotate 1) ↔ p ∈ l'.zip (l'.rotate 1) := by
    rw [← List.mem_toFinset, ← List.mem_toFinset]
    exact Iff.of_eq (congrArg (p ∈ ·) heq)
  rw [mem_zip_rotate_one hh hlast, mem_zip_rotate_one hh' hlast'] at hp
  constructor
  · intro h
    rcases hp.1 (Or.inl h) with h' | h'
    · exact h'
    · subst h'
      exact absurd rfl (snd_ne_of_mem_zip_tail hnd hh h)
  · intro h
    rcases hp.2 (Or.inl h) with h' | h'
    · exact h'
    · subst h'
      exact absurd rfl (snd_ne_of_mem_zip_tail hnd' hh' h)

/-- (ii) The cycles through the arc `(u, v)` are the closed paths from `v` to `u`. -/
theorem cycles_inter_eq_image (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) :
    cycles R ∩ {C | (u, v) ∈ C} =
      (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) '' pathSet R v u := by
  have hne : u ≠ v := by
    rintro rfl
    exact hvu huv
  ext C
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨l, hnd, -, hR, rfl⟩, huvC⟩
    have huvl : (u, v) ∈ l.zip (l.rotate 1) := List.mem_toFinset.1 huvC
    have hvl : v ∈ l := List.mem_rotate.1 (List.of_mem_zip huvl).2
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hvl
    have hrot : (s ++ v :: t).rotate s.length = v :: t ++ s := List.rotate_append_length_eq _ _
    have hmem : ∀ p, p ∈ (v :: t ++ s).zip ((v :: t ++ s).rotate 1) ↔
        p ∈ (s ++ v :: t).zip ((s ++ v :: t).rotate 1) := by
      intro p
      rw [← hrot]
      exact mem_zip_rotate_rotate _ _ _
    have hnd' : (v :: t ++ s).Nodup := by
      rw [← hrot]
      exact List.nodup_rotate.2 hnd
    have hhead : (v :: t ++ s).head? = some v := rfl
    obtain ⟨w, hw⟩ : ∃ w, (v :: t ++ s).getLast? = some w :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil v (t ++ s))⟩
    have hu : u = w := by
      rcases (mem_zip_rotate_one hhead hw (u, v)).1 ((hmem (u, v)).2 huvl) with h | h
      · exact absurd rfl (snd_ne_of_mem_zip_tail hnd' hhead h)
      · exact (Prod.ext_iff.1 h).1
    subst hu
    refine ⟨v :: t ++ s, ⟨hnd', ?_, hhead, hw⟩, ?_⟩
    · rw [isChain_iff_forall_zip_tail]
      intro p hp
      exact hR p ((hmem p).1 ((mem_zip_rotate_one hhead hw p).2 (Or.inl hp)))
    · ext p
      simp only [List.mem_toFinset]
      exact hmem p
  · rintro ⟨l, hl, rfl⟩
    have hl3 := three_le_length R u v hne hvu hl
    obtain ⟨hnd, hch, hh, hlast⟩ := hl
    refine ⟨⟨l, hnd, hl3, fun p hp => ?_, rfl⟩, ?_⟩
    · rcases (mem_zip_rotate_one hh hlast p).1 hp with h | h
      · exact (isChain_iff_forall_zip_tail R l).1 hch p h
      · subst h
        exact huv
    · exact List.mem_toFinset.2 ((mem_zip_rotate_one hh hlast (u, v)).2 (Or.inr rfl))

theorem ncard_cycles_inter (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) : (cycles R ∩ {C | (u, v) ∈ C}).ncard = pathCount R v u := by
  rw [cycles_inter_eq_image R u v huv hvu, (injOn_closing R u v).ncard_image]
  rfl

/-- (iii) The paths from `a` to `b` after reversing `a -> b` are the paths from `a` to `b` other
than the single arc. -/
theorem pathSet_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b) :
    pathSet (reverse adj a b) a b = pathSet adj a b \ {[a, b]} := by
  ext l
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnd, hch, hh, hlast⟩
    have hch' : l.IsChain adj := by
      rw [isChain_iff_forall_zip_tail] at hch ⊢
      intro p hp
      rcases hch p hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (snd_ne_of_mem_zip_tail hnd hh hp)
    refine ⟨⟨hnd, hch', hh, hlast⟩, ?_⟩
    rintro rfl
    rcases List.isChain_pair.1 hch with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ⟨rfl, rfl⟩
    · exact hne h1
  · rintro ⟨⟨hnd, hch, hh, hlast⟩, hne2⟩
    refine ⟨hnd, ?_, hh, hlast⟩
    rw [isChain_iff_forall_zip_tail] at hch ⊢
    intro p hp
    refine Or.inl ⟨hch p hp, ?_⟩
    rintro ⟨h1, h2⟩
    apply hne2
    have : p = (a, b) := Prod.ext h1 h2
    rw [this] at hp
    exact eq_pair_of_mem_zip_tail hnd hh hlast hp

theorem pair_mem_pathSet (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : [a, b] ∈ pathSet adj a b := by
  refine ⟨?_, List.isChain_pair.2 hab, rfl, rfl⟩
  simp [hne]

theorem one_le_pathCount (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i) (a b : Fin n)
    (hab : adj a b) : 1 ≤ pathCount adj a b := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact Nat.one_le_iff_ne_zero.2
    ((Set.ncard_pos (pathSet_finite adj a b)).2 ⟨_, pair_mem_pathSet adj a b hab hne⟩).ne'

theorem pathCount_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : pathCount (reverse adj a b) a b = pathCount adj a b - 1 := by
  rw [pathCount, pathSet_reverse adj a b hne,
    Set.ncard_sdiff_singleton_of_mem (pair_mem_pathSet adj a b hab hne)]
  rfl

/-! ## The gain identity -/

/-- The gain identity for any digraph and any arc `a -> b` whose reverse `b -> a` is not an arc:
the cycles through `a -> b` match the paths from `b` to `a`, and after the reversal the cycles
through `b -> a` match the paths from `a` to `b` other than the single arc. -/
theorem gain_identity_of_not_adj {n : ℕ} (adj : Fin n → Fin n → Prop) (a b : Fin n)
    (hab : adj a b) (hba : ¬ adj b a) :
    (cycles adj).ncard + (pathCount adj a b - 1) =
      (cycles (reverse adj a b)).ncard + pathCount adj b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact hba hab
  have hRba : reverse adj a b b a := Or.inr ⟨rfl, rfl⟩
  have hRab : ¬ reverse adj a b a b := by
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h ⟨rfl, rfl⟩
    · exact hne h
  have hA := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles adj) {C | (a, b) ∈ C}
    (cycles_finite adj)
  have hB := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles (reverse adj a b)) {C | (b, a) ∈ C}
    (cycles_finite _)
  rw [ncard_cycles_inter adj a b hab hba] at hA
  rw [ncard_cycles_inter (reverse adj a b) b a hRba hRab, pathCount_reverse adj a b hab hne,
    ← cycles_sdiff_eq adj a b hne hba] at hB
  omega

/-- The gain identity: reversing the arc `a -> b` of a tournament, the number of cycles plus the
number of paths of length at least two from `a` to `b` equals the new number of cycles plus the
number of paths from `b` to `a`. -/
theorem gain_identity {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    (cycles adj).ncard + (pathCount adj a b - 1) =
      (cycles (reverse adj a b)).ncard + pathCount adj b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact gain_identity_of_not_adj adj a b hab ((htour a b hne).1 hab)

/-- If there are at most as many paths from `a` to `b` as from `b` to `a`, reversing `a -> b`
decreases the number of cycles. -/
theorem decrease_of_paths {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b)
    (hle : pathCount adj a b ≤ pathCount adj b a) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  have h := gain_identity adj hirr htour a b hab
  have h1 := one_le_pathCount adj hirr a b hab
  omega

/-- The reversal of `a -> b` decreases the number of cycles exactly when there are at most as
many paths from `a` to `b` as from `b` to `a`. -/
theorem decrease_iff {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard ↔
      pathCount adj a b ≤ pathCount adj b a := by
  have h := gain_identity adj hirr htour a b hab
  have h1 := one_le_pathCount adj hirr a b hab
  constructor
  · intro h2
    omega
  · intro h2
    omega

/-- The gain identity over the integers. -/
theorem gain_identity_int {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    ((cycles adj).ncard : ℤ) - (cycles (reverse adj a b)).ncard =
      (pathCount adj b a : ℤ) - pathCount adj a b + 1 := by
  have h := gain_identity adj hirr htour a b hab
  have h1 := one_le_pathCount adj hirr a b hab
  omega

end OMA.AdamBridge

namespace OMA.Reid.Four.Heads

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid OMA.Reid.Four

def edgeC (i j : Fin 4) : Bool :=
  (i, j) ∈ ([(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))

/-- A singleton 4-out-cut at centre `v` with four distinct heads `h 0, h 1, h 2, h 3`. -/
structure Star4 {n : ℕ} (adj : Fin n → Fin n → Prop) where
  irr : ∀ x, ¬ adj x x
  tour : ∀ x y, x ≠ y → (adj x y ↔ ¬ adj y x)
  v : Fin n
  h : Fin 4 ↪ Fin n
  hv : ∀ i : Fin 4, h i ≠ v
  out : ∀ x, adj v x ↔ ∃ i : Fin 4, x = h i

/-- Type C singleton 4-cut: triangle `0 -> 1 -> 2 -> 0` beating sink `3`. -/
structure TypeC {n : ℕ} (adj : Fin n → Fin n → Prop) extends Star4 adj where
  induced : ∀ i j : Fin 4, adj (h i) (h j) ↔ edgeC i j = true

namespace Star4

open scoped Classical

variable {n : ℕ} {adj : Fin n → Fin n → Prop} (S : Star4 adj)

/-- The 5-vertex core `{v, h 0, h 1, h 2, h 3}`. -/
def core : Finset (Fin n) :=
  insert S.v (Finset.univ.image S.h)

/-- All vertices outside the 5-vertex core. -/
def outsiders : Finset (Fin n) :=
  S.coreᶜ

/-- Outsiders beaten by head `i`. -/
noncomputable def outlets (i : Fin 4) : Finset (Fin n) :=
  S.outsiders.filter (fun x => adj (S.h i) x)

/-- Number of outlets of head `i`. -/
noncomputable def outletCount (i : Fin 4) : ℕ :=
  (S.outlets i).card

/-- 4-bit column mask `∑_{i : Fin 4, h i -> x} 2^i` in `0..15`. -/
noncomputable def col (x : Fin n) : ℕ :=
  ∑ i : Fin 4, if adj (S.h i) x then 2 ^ i.val else 0

theorem v_mem_core : S.v ∈ S.core :=
  Finset.mem_insert_self _ _

theorem head_mem_core (i : Fin 4) : S.h i ∈ S.core :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem mem_core_iff (x : Fin n) : x ∈ S.core ↔ x = S.v ∨ ∃ i : Fin 4, x = S.h i := by
  simp only [core, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩

theorem mem_outsiders_iff (x : Fin n) : x ∈ S.outsiders ↔ x ∉ S.core :=
  Finset.mem_compl

theorem mem_outlets_iff (i : Fin 4) (x : Fin n) :
    x ∈ S.outlets i ↔ x ∉ S.core ∧ adj (S.h i) x := by
  simp [outlets, outsiders]

theorem col_lt_16 (x : Fin n) : S.col x < 16 := by
  unfold col
  rw [Fin.sum_univ_four]
  split_ifs <;> norm_num

theorem col_bit_iff (x : Fin n) (i : Fin 4) :
    (S.col x >>> i.val) % 2 = 1 ↔ adj (S.h i) x := by
  unfold col
  rw [Fin.sum_univ_four]
  fin_cases i <;> dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    split_ifs <;> simp_all

end Star4
end OMA.Reid.Four.Heads

namespace OMA.Reid.M2

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid

section ListRuns

variable {n : ℕ}

/-- Split off the longest prefix of vertices outside `K`. -/
def splitORun (K : Finset (Fin n)) : List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [])
  | x :: xs =>
    if x ∈ K then ([], x :: xs)
    else
      let p := splitORun K xs
      (x :: p.1, p.2)

theorem splitORun_append (K : Finset (Fin n)) :
    ∀ l : List (Fin n), (splitORun K l).1 ++ (splitORun K l).2 = l
  | [] => rfl
  | x :: xs => by
    by_cases hx : x ∈ K
    · simp [splitORun, hx]
    · simp [splitORun, hx, splitORun_append K xs]

theorem splitORun_fst_not_mem (K : Finset (Fin n)) :
    ∀ l : List (Fin n), ∀ v ∈ (splitORun K l).1, v ∉ K
  | [] => by simp [splitORun]
  | x :: xs => by
    intro v hv
    by_cases hx : x ∈ K
    · simp [splitORun, hx] at hv
    · simp only [splitORun, hx, ↓reduceIte, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hx
      · exact splitORun_fst_not_mem K xs v hv

theorem splitORun_snd_head (K : Finset (Fin n)) :
    ∀ l : List (Fin n), ∀ h ∈ (splitORun K l).2.head?, h ∈ K
  | [] => by simp [splitORun]
  | x :: xs => by
    intro h hh
    by_cases hx : x ∈ K
    · simp only [splitORun, hx, ↓reduceIte, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hh
      subst hh
      exact hx
    · simp only [splitORun, hx, ↓reduceIte] at hh
      exact splitORun_snd_head K xs h hh

theorem splitORun_snd_length_le (K : Finset (Fin n)) :
    ∀ l : List (Fin n), (splitORun K l).2.length ≤ l.length
  | [] => by simp [splitORun]
  | x :: xs => by
    by_cases hx : x ∈ K
    · simp [splitORun, hx]
    · simp only [splitORun, hx, ↓reduceIte, List.length_cons]
      exact Nat.le_succ_of_le (splitORun_snd_length_le K xs)

theorem nodup_splitORun (K : Finset (Fin n)) (l : List (Fin n)) (hnd : l.Nodup) :
    (splitORun K l).1.Nodup ∧ (splitORun K l).2.Nodup ∧
      List.Disjoint (splitORun K l).1 (splitORun K l).2 := by
  have happ := splitORun_append K l
  rw [← happ] at hnd
  have h := List.nodup_append.1 hnd
  exact ⟨h.1, h.2.1, fun a ha1 ha2 => h.2.2 a ha1 a ha2 rfl⟩

end ListRuns

section RecordsAndStars

variable {n : ℕ}

/-- A valid nonempty simple exterior path inside `O = Kᶜ`. -/
def IsExteriorPath (adj : Fin n → Fin n → Prop) (K : Finset (Fin n)) (p : List (Fin n)) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain adj ∧ ∀ x ∈ p, x ∉ K

theorem finite_isExteriorPath (adj : Fin n → Fin n → Prop) (K : Finset (Fin n)) :
    {p : List (Fin n) | IsExteriorPath adj K p}.Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro p hp
  simpa using hp.2.1.length_le_card

/-- A labelled actual record with `m` label slots, at most 4 occupied, pairwise disjoint
nonempty `O`-paths, and slot-dependent start eligibility. -/
structure LabelledRecord (adj : Fin n → Fin n → Prop) (K : Finset (Fin n))
    (m : ℕ) (eligible : Fin m → Fin n → Prop) where
  slot : Fin m → Option (List (Fin n))
  card_le : (Finset.univ.filter fun j => (slot j).isSome).card ≤ 4
  valid : ∀ j p, slot j = some p → IsExteriorPath adj K p ∧ ∃ x, p.head? = some x ∧ eligible j x
  disjoint : ∀ j₁ j₂ p₁ p₂, j₁ ≠ j₂ → slot j₁ = some p₁ → slot j₂ = some p₂ → List.Disjoint p₁ p₂

theorem labelledRecord_ext {adj : Fin n → Fin n → Prop} {K : Finset (Fin n)}
    {m : ℕ} {eligible : Fin m → Fin n → Prop}
    {R₁ R₂ : LabelledRecord adj K m eligible} (h : R₁.slot = R₂.slot) : R₁ = R₂ := by
  cases R₁; cases R₂; simp only [LabelledRecord.mk.injEq]; exact h

/-- Empty labelled record. -/
def LabelledRecord.empty (adj : Fin n → Fin n → Prop) (K : Finset (Fin n))
    (m : ℕ) (eligible : Fin m → Fin n → Prop) : LabelledRecord adj K m eligible where
  slot := fun _ => none
  card_le := by simp
  valid := by simp
  disjoint := by simp

theorem finite_labelledRecord (adj : Fin n → Fin n → Prop) (K : Finset (Fin n))
    (m : ℕ) (eligible : Fin m → Fin n → Prop) :
    Finite (LabelledRecord adj K m eligible) := by
  let Opt := Option {p : List (Fin n) // IsExteriorPath adj K p}
  have hP : {p : List (Fin n) | IsExteriorPath adj K p}.Finite := finite_isExteriorPath adj K
  have : Finite {p : List (Fin n) // IsExteriorPath adj K p} := hP.to_subtype
  have : Finite Opt := inferInstance
  have : Finite (Fin m → Opt) := inferInstance
  let S : Set (Fin m → Option (List (Fin n))) :=
    Set.range (fun (g : Fin m → Opt) j => (g j).map Subtype.val)
  have hS : S.Finite := Set.finite_range _
  have : Finite S := hS.to_subtype
  let encode : LabelledRecord adj K m eligible → S :=
    fun R => ⟨R.slot, by
      refine ⟨fun j =>
        @dite Opt (R.slot j).isSome (Classical.propDecidable _)
          (fun hs => some ⟨(R.slot j).get hs, (R.valid j _ (Option.some_get hs).symm).1⟩)
          (fun _ => none), ?_⟩
      funext j
      dsimp
      split_ifs with hs
      · simp
      · cases h : R.slot j with
        | none => rfl
        | some p => simp [h] at hs⟩
  have hinj : Function.Injective encode := by
    intro R₁ R₂ h
    exact labelledRecord_ext (congrArg Subtype.val h)
  exact Finite.of_injective encode hinj

end RecordsAndStars

section StarExtraction

variable {n : ℕ}

/-- A 5-vertex out-star: center `v` and four distinct heads `heads 0..3`, where `v` beats
exactly the four heads. -/
structure StarContext (adj : Fin n → Fin n → Prop) where
  v : Fin n
  heads : Fin 4 → Fin n
  heads_inj : Function.Injective heads
  v_ne_heads : ∀ i, v ≠ heads i
  v_out : ∀ x, adj v x ↔ ∃ i, x = heads i

/-- Core vertex set `K = {v, h0, h1, h2, h3}`. -/
def StarContext.K {adj : Fin n → Fin n → Prop} (S : StarContext adj) : Finset (Fin n) :=
  insert S.v (Finset.image S.heads Finset.univ)

theorem StarContext.v_mem_K {adj : Fin n → Fin n → Prop} (S : StarContext adj) :
    S.v ∈ S.K :=
  Finset.mem_insert_self _ _

theorem StarContext.head_mem_K {adj : Fin n → Fin n → Prop} (S : StarContext adj) (i : Fin 4) :
    S.heads i ∈ S.K :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem StarContext.mem_K_iff {adj : Fin n → Fin n → Prop} (S : StarContext adj) (x : Fin n) :
    x ∈ S.K ↔ x = S.v ∨ ∃ i, x = S.heads i := by
  simp only [StarContext.K, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h => h.imp id (fun ⟨i, hi⟩ => ⟨i, hi.symm⟩),
    fun h => h.imp id (fun ⟨i, hi⟩ => ⟨i, hi.symm⟩)⟩

theorem StarContext.K_card {adj : Fin n → Fin n → Prop} (S : StarContext adj) :
    S.K.card = 5 := by
  have hv : S.v ∉ Finset.image S.heads Finset.univ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact S.v_ne_heads i hi.symm
  rw [StarContext.K, Finset.card_insert_of_notMem hv,
    Finset.card_image_of_injective _ S.heads_inj, Finset.card_fin]

theorem StarContext.not_adj_v_of_not_mem_K {adj : Fin n → Fin n → Prop} (S : StarContext adj)
    {x : Fin n} (hx : x ∉ S.K) : ¬ adj S.v x := by
  intro hadj
  obtain ⟨i, rfl⟩ := (S.v_out x).1 hadj
  exact hx (S.head_mem_K i)

theorem StarContext.head_of_mem_K_adj_outsider {adj : Fin n → Fin n → Prop} (S : StarContext adj)
    {h x : Fin n} (hh : h ∈ S.K) (hx : x ∉ S.K) (hadj : adj h x) :
    ∃ i : Fin 4, h = S.heads i := by
  rcases (S.mem_K_iff h).1 hh with rfl | ⟨i, rfl⟩
  · exact absurd hadj (S.not_adj_v_of_not_mem_K hx)
  · exact ⟨i, rfl⟩

end StarExtraction

variable {n : ℕ}

theorem splitORun_eq_of_append (K : Finset (Fin n)) :
    ∀ (o rest : List (Fin n)), (∀ x ∈ o, x ∉ K) → (∀ y ∈ rest.head?, y ∈ K) →
      splitORun K (o ++ rest) = (o, rest)
  | [], rest, _, hrest => by
    cases rest with
    | nil => rfl
    | cons y ys =>
      have hy : y ∈ K := hrest y rfl
      simp [splitORun, hy]
  | x :: xs, rest, ho, hrest => by
    have hx : x ∉ K := ho x List.mem_cons_self
    have ih := splitORun_eq_of_append K xs rest
      (fun z hz => ho z (List.mem_cons_of_mem _ hz)) hrest
    simp [splitORun, hx, ih]

/-- Adjacency restricted to `T - v`. -/
def subAdj (adj : Fin n → Fin n → Prop) (v : Fin n) (a b : Fin n) : Prop :=
  a ≠ v ∧ b ≠ v ∧ adj a b

end OMA.Reid.M2

namespace OMA.Reid.M2

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid

section StarGainFormula

variable {n : ℕ}

/-- Integer cycle-count gain from reversing arc `a -> b`. -/
noncomputable def starGainInt (adj : Fin n → Fin n → Prop) (a b : Fin n) : ℤ :=
  ((cycles adj).ncard : ℤ) - (cycles (reverse adj a b)).ncard

theorem starGainInt_pos_iff_lt (adj : Fin n → Fin n → Prop) (a b : Fin n) :
    0 < starGainInt adj a b ↔ (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  unfold starGainInt
  omega

theorem starGainInt_eq_pathCount_diff (adj : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (a b : Fin n) (hab : adj a b) :
    starGainInt adj a b = (pathCount adj b a : ℤ) - pathCount adj a b + 1 :=
  gain_identity_int adj hirr htour a b hab

/-- Any `subAdj adj v` chain starting away from `v` never visits `v`. -/
theorem not_mem_of_isChain_subAdj (adj : Fin n → Fin n → Prop) (v : Fin n) :
    ∀ l : List (Fin n), l.IsChain (subAdj adj v) → (∀ h ∈ l.head?, h ≠ v) → v ∉ l
  | [], _, _ => by simp
  | [a], _, hh => by
    intro hmem
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact hh v rfl rfl
  | a :: b :: t, hch, hh => by
    intro hmem
    have ha_ne : a ≠ v := hh a rfl
    have hb_ne : b ≠ v := (List.isChain_cons_cons.1 hch).1.2.1
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · exact ha_ne rfl
    · exact not_mem_of_isChain_subAdj adj v (b :: t) hch.of_cons (fun h hh' => by
        cases hh'; exact hb_ne) hmem'

/-- Every path in `adj` from `S.heads i` to `S.v` avoids `S.v` until its last step and ends
immediately after some outsider `x ∉ S.K`. -/
theorem pathSet_head_to_v_last_not_mem_K (adj : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (S : StarContext adj) (i : Fin 4) {l : List (Fin n)}
    (hl : l ∈ pathSet adj (S.heads i) S.v) :
    ∃ (pref : List (Fin n)) (x : Fin n),
      l = pref ++ [S.v] ∧ x ∉ S.K ∧ pref ∈ pathSet (subAdj adj S.v) (S.heads i) x ∧ adj x S.v := by
  obtain ⟨hnd, hch, hh, hlast⟩ := hl
  have hne : S.heads i ≠ S.v := (S.v_ne_heads i).symm
  rcases List.eq_nil_or_concat' l with rfl | ⟨pref, lastV, rfl⟩
  · simp at hlast
  have hlast_eq : lastV = S.v := by
    rw [List.getLast?_concat] at hlast
    exact Option.some.inj hlast
  subst lastV
  have hv_not_pref : S.v ∉ pref := by
    intro hmem
    have hnd_app := List.nodup_append.1 hnd
    exact hnd_app.2.2 S.v hmem S.v (List.mem_singleton.2 rfl) rfl
  rcases List.eq_nil_or_concat' pref with rfl | ⟨pref₀, x, rfl⟩
  · simp only [List.nil_append, List.head?_singleton, Option.some.injEq] at hh
    exact absurd hh hne.symm
  have hch_x : adj x S.v := (List.isChain_append.1 hch).2.2 x
    List.getLast?_concat S.v rfl
  have hx_not_K : x ∉ S.K := by
    intro hxK
    rcases (S.mem_K_iff x).1 hxK with rfl | ⟨j, rfl⟩
    · exact hirr S.v hch_x
    · have hvh := (S.v_out (S.heads j)).2 ⟨j, rfl⟩
      exact (htour S.v (S.heads j) (S.v_ne_heads j)).1 hvh hch_x
  have hpref_nd : (pref₀ ++ [x]).Nodup := (List.nodup_append.1 hnd).1
  have hpref_ch : (pref₀ ++ [x]).IsChain (subAdj adj S.v) := by
    have hch1 : (pref₀ ++ [x]).IsChain adj := (List.isChain_append.1 hch).1
    rw [isChain_iff_forall_zip_tail] at hch1 ⊢
    intro p hp
    have hp1 : p.1 ∈ pref₀ ++ [x] := (List.of_mem_zip hp).1
    have hp2 : p.2 ∈ pref₀ ++ [x] := List.mem_of_mem_tail (List.of_mem_zip hp).2
    refine ⟨?_, ?_, hch1 p hp⟩
    · intro h; exact hv_not_pref (h ▸ hp1)
    · intro h; exact hv_not_pref (h ▸ hp2)
  have hpref_head : (pref₀ ++ [x]).head? = some (S.heads i) := by
    cases pref₀ with
    | nil => exact hh
    | cons a as => exact hh
  exact ⟨pref₀ ++ [x], x, rfl, hx_not_K, ⟨hpref_nd, hpref_ch, hpref_head, List.getLast?_concat⟩, hch_x⟩

/-- Every nontrivial (`≠ [S.v, S.heads i]`) path from `S.v` to `S.heads i` starts with `S.v`
followed by some other head `S.heads j` (`j ≠ i`) and then stays inside `T - v`. -/
theorem pathSet_v_to_head_second_head (adj : Fin n → Fin n → Prop)
    (S : StarContext adj) (i : Fin 4) {l : List (Fin n)}
    (hl : l ∈ pathSet adj S.v (S.heads i)) (hne2 : l ≠ [S.v, S.heads i]) :
    ∃ (suf : List (Fin n)) (j : Fin 4),
      l = S.v :: suf ∧ j ≠ i ∧ suf ∈ pathSet (subAdj adj S.v) (S.heads j) (S.heads i) := by
  obtain ⟨hnd, hch, hh, hlast⟩ := hl
  obtain ⟨suf, rfl⟩ := exists_eq_cons_of_head? hh
  have hv_not_suf : S.v ∉ suf := (List.nodup_cons.1 hnd).1
  rcases suf with _ | ⟨z, rest⟩
  · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd hlast (S.v_ne_heads i)
  have hch_vz : adj S.v z := (List.isChain_cons_cons.1 hch).1
  obtain ⟨j, rfl⟩ := (S.v_out z).1 hch_vz
  have hjne : j ≠ i := by
    intro heq
    subst heq
    rcases rest with _ | ⟨w, ws⟩
    · exact hne2 rfl
    · have hmem : S.heads j ∈ w :: ws := by
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hlast
        exact List.mem_of_getLast? hlast
      exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 hmem
  have hsuf_nd : (S.heads j :: rest).Nodup := (List.nodup_cons.1 hnd).2
  have hsuf_ch : (S.heads j :: rest).IsChain (subAdj adj S.v) := by
    have hch1 : (S.heads j :: rest).IsChain adj := hch.of_cons
    rw [isChain_iff_forall_zip_tail] at hch1 ⊢
    intro p hp
    have hp1 : p.1 ∈ S.heads j :: rest := (List.of_mem_zip hp).1
    have hp2 : p.2 ∈ S.heads j :: rest := List.mem_of_mem_tail (List.of_mem_zip hp).2
    refine ⟨?_, ?_, hch1 p hp⟩
    · intro h; exact hv_not_suf (h ▸ hp1)
    · intro h; exact hv_not_suf (h ▸ hp2)
  have hsuf_last : (S.heads j :: rest).getLast? = some (S.heads i) := by
    rw [List.getLast?_cons_cons] at hlast
    cases rest with
    | nil => exact hlast
    | cons _ _ => exact hlast
  exact ⟨S.heads j :: rest, j, rfl, hjne, hsuf_nd, hsuf_ch, rfl, hsuf_last⟩

/-- Formula (4): `g(v, i)` equals paths in `T - v` from head `i` to `O` minus paths in
`T - v` from other heads `j ≠ i` to head `i`. -/
theorem starGainInt_formula_four (adj : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (S : StarContext adj) (i : Fin 4) :
    starGainInt adj S.v (S.heads i) =
      (∑ x ∈ Finset.univ.filter (fun x => x ∉ S.K),
        (pathCount (subAdj adj S.v) (S.heads i) x : ℤ)) -
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (pathCount (subAdj adj S.v) (S.heads j) (S.heads i) : ℤ)) := by
  classical
  have hvi : adj S.v (S.heads i) := (S.v_out (S.heads i)).2 ⟨i, rfl⟩
  rw [starGainInt_eq_pathCount_diff adj hirr htour S.v (S.heads i) hvi]
  have hpos_eq : pathCount adj (S.heads i) S.v =
      ∑ x ∈ Finset.univ.filter (fun x => x ∉ S.K), pathCount (subAdj adj S.v) (S.heads i) x := by
    have hset : pathSet adj (S.heads i) S.v =
        ⋃ (x : ↥(Finset.univ.filter fun x : Fin n => x ∉ S.K)),
          (fun l => l ++ [S.v]) '' pathSet (subAdj adj S.v) (S.heads i) x.1 := by
      ext l
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hl
        obtain ⟨pref, x, rfl, hx, hpref, _⟩ := pathSet_head_to_v_last_not_mem_K adj hirr htour S i hl
        exact ⟨⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩, pref, hpref, rfl⟩
      · rintro ⟨⟨x, hx_mem⟩, pref, ⟨hnd, hch, hh, hlast⟩, rfl⟩
        have hx : x ∉ S.K := (Finset.mem_filter.1 hx_mem).2
        have hv_not_pref : S.v ∉ pref :=
          not_mem_of_isChain_subAdj adj S.v pref hch (fun h hh' => by
            rw [hh] at hh'; cases hh'; exact (S.v_ne_heads i).symm)
        have hx_adj_v : adj x S.v := by
          have hne_vx : S.v ≠ x := fun h => hx (h ▸ S.v_mem_K)
          exact (htour x S.v hne_vx.symm).2 (fun hvx => hx ((S.v_out x).1 hvx |>.elim fun j hj =>
            hj ▸ S.head_mem_K j))
        refine ⟨List.nodup_append.2 ⟨hnd, List.nodup_singleton S.v, fun a ha b hb hab => by
          simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hv_not_pref ha⟩, ?_, ?_, ?_⟩
        · refine List.isChain_append.2 ⟨hch.imp fun _ _ h => h.2.2, List.isChain_singleton S.v,
            fun a ha b hb => ?_⟩
          rw [hlast] at ha; cases ha; cases hb; exact hx_adj_v
        · cases pref with
          | nil => simp at hh
          | cons a as => simpa using hh
        · exact List.getLast?_concat
    rw [pathCount, hset, Set.ncard_iUnion_of_finite]
    · simp only [Set.ncard_image_of_injective _ (fun _ _ h => List.append_cancel_right h)]
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort (Finset.univ.filter fun x => x ∉ S.K)]
      rfl
    · intro x
      exact (pathSet_finite (subAdj adj S.v) (S.heads i) x.1).image _
    · intro x y hxy
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      rintro _ ⟨l₁, ⟨_, _, _, hl₁⟩, rfl⟩ ⟨l₂, ⟨_, _, _, hl₂⟩, heq⟩
      apply hxy
      apply Subtype.ext
      have hl_eq : l₁ = l₂ := (List.append_cancel_right heq).symm
      rw [hl_eq, hl₂] at hl₁
      exact (Option.some.inj hl₁).symm
  have hneg_eq : pathCount adj S.v (S.heads i) - 1 =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), pathCount (subAdj adj S.v) (S.heads j) (S.heads i) := by
    have hpair : [S.v, S.heads i] ∈ pathSet adj S.v (S.heads i) :=
      pair_mem_pathSet adj S.v (S.heads i) hvi (S.v_ne_heads i)
    rw [pathCount, ← Set.ncard_sdiff_singleton_of_mem hpair]
    have hset : pathSet adj S.v (S.heads i) \ {[S.v, S.heads i]} =
        ⋃ (j : ↥(Finset.univ.filter fun j : Fin 4 => j ≠ i)),
          List.cons S.v '' pathSet (subAdj adj S.v) (S.heads j.1) (S.heads i) := by
      ext l
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨hl, hne⟩
        obtain ⟨suf, j, rfl, hj, hsuf⟩ := pathSet_v_to_head_second_head adj S i hl hne
        exact ⟨⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, suf, hsuf, rfl⟩
      · rintro ⟨⟨j, hj_mem⟩, suf, ⟨hnd, hch, hh, hlast⟩, rfl⟩
        have hj : j ≠ i := (Finset.mem_filter.1 hj_mem).2
        have hv_not_suf : S.v ∉ suf :=
          not_mem_of_isChain_subAdj adj S.v suf hch (fun h hh' => by
            rw [hh] at hh'; cases hh'; exact (S.v_ne_heads j).symm)
        have hv_j : adj S.v (S.heads j) := (S.v_out (S.heads j)).2 ⟨j, rfl⟩
        refine ⟨⟨List.nodup_cons.2 ⟨hv_not_suf, hnd⟩, ?_, rfl, ?_⟩, ?_⟩
        · obtain ⟨rest, hrest⟩ := exists_eq_cons_of_head? hh
          rw [hrest]
          exact List.isChain_cons_cons.2 ⟨hv_j, (by rw [← hrest]; exact hch.imp fun _ _ h => h.2.2)⟩
        · obtain ⟨rest, hrest⟩ := exists_eq_cons_of_head? hh
          rw [hrest, List.getLast?_cons_cons, ← hrest]
          exact hlast
        · intro heq
          have : suf = [S.heads i] := (List.cons.inj heq).2
          rw [this, List.head?_singleton, Option.some.injEq] at hh
          exact hj (S.heads_inj hh.symm)
    rw [hset, Set.ncard_iUnion_of_finite]
    · simp only [Set.ncard_image_of_injective _ List.cons_injective]
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort (Finset.univ.filter fun j => j ≠ i)]
      rfl
    · intro j
      exact (pathSet_finite (subAdj adj S.v) (S.heads j.1) (S.heads i)).image _
    · intro j₁ j₂ hjne
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      rintro _ ⟨l₁, ⟨_, _, hh₁, _⟩, rfl⟩ ⟨l₂, ⟨_, _, hh₂, _⟩, heq⟩
      apply hjne
      apply Subtype.ext
      have hl_eq : l₁ = l₂ := (List.cons_injective heq).symm
      rw [hl_eq, hh₂] at hh₁
      exact S.heads_inj (Option.some.inj hh₁).symm
  have hone : 1 ≤ pathCount adj S.v (S.heads i) := one_le_pathCount adj hirr _ _ hvi
  have hpos_z : (pathCount adj (S.heads i) S.v : ℤ) =
      ∑ x ∈ Finset.univ.filter (fun x => x ∉ S.K),
        (pathCount (subAdj adj S.v) (S.heads i) x : ℤ) := by
    push_cast [hpos_eq]; rfl
  have hneg_nat : pathCount adj S.v (S.heads i) =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        pathCount (subAdj adj S.v) (S.heads j) (S.heads i)) + 1 := by
    omega
  have hneg_z : (pathCount adj S.v (S.heads i) : ℤ) =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (pathCount (subAdj adj S.v) (S.heads j) (S.heads i) : ℤ)) + 1 := by
    push_cast [hneg_nat]; rfl
  rw [hpos_z, hneg_z]
  ring

end StarGainFormula

end OMA.Reid.M2

namespace OMA.Reid.M2

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid

section FiniteDoubleCount

/-- Finite double counting `(6)` on parent-mark incidences:
if every parent `P ∈ PSet` has at least `L` valid marks `z` (`Pairs P z`), every valid `(P, z)`
maps into `CSet` with `typeOf (step P z)`, and every child `C ∈ CSet` of type `w` has at most
`M w` preimages `(P, z)` in `Pairs`, then `L * PSet.card ≤ ∑ w, M w * count(w)`. -/
theorem double_count_parent_child {Parent Child Mark TypeId : Type*}
    [DecidableEq Parent] [DecidableEq Child] [DecidableEq Mark] [DecidableEq TypeId]
    (PSet : Finset Parent) (CSet : Finset Child) (MSet : Finset Mark)
    (typeOf : Child → TypeId) (typeUniv : Finset TypeId)
    (Pairs : Parent → Mark → Prop) [∀ p m, Decidable (Pairs p m)]
    (step : Parent → Mark → Child)
    (L : ℕ) (M : TypeId → ℕ)
    (hstep_mem : ∀ p ∈ PSet, ∀ m ∈ MSet, Pairs p m → step p m ∈ CSet)
    (htype_mem : ∀ c ∈ CSet, typeOf c ∈ typeUniv)
    (hlower : ∀ p ∈ PSet, L ≤ (MSet.filter fun m => Pairs p m).card)
    (hupper : ∀ c ∈ CSet,
      ((PSet ×ˢ MSet).filter fun pm => Pairs pm.1 pm.2 ∧ step pm.1 pm.2 = c).card ≤ M (typeOf c)) :
    L * PSet.card ≤ ∑ w ∈ typeUniv, M w * (CSet.filter fun c => typeOf c = w).card := by
  let inc := (PSet ×ˢ MSet).filter fun pm => Pairs pm.1 pm.2
  have h1 : L * PSet.card ≤ inc.card := by
    have hmaps_fst : ∀ pm ∈ inc, pm.1 ∈ PSet := fun pm hpm =>
      (Finset.mem_product.1 (Finset.mem_filter.1 hpm).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps_fst]
    calc L * PSet.card
        = ∑ _p ∈ PSet, L := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ PSet, (inc.filter fun pm => pm.1 = p).card := by
          refine Finset.sum_le_sum fun p hp => (hlower p hp).trans (le_of_eq ?_)
          refine Finset.card_bij (fun m _ => (p, m)) ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter] at hm
            simp only [inc, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨⟨hp, hm.1⟩, hm.2⟩, trivial⟩
          · intro m₁ _ m₂ _ h; exact (Prod.ext_iff.1 h).2
          · rintro ⟨a, b⟩ hab
            simp only [inc, Finset.mem_filter, Finset.mem_product] at hab
            rcases hab with ⟨⟨⟨_, hb⟩, hab⟩, rfl⟩
            exact ⟨b, Finset.mem_filter.2 ⟨hb, hab⟩, rfl⟩
  have h2 : inc.card ≤ ∑ c ∈ CSet, M (typeOf c) := by
    have hmaps : ∀ pm ∈ inc, step pm.1 pm.2 ∈ CSet := by
      rintro ⟨p, m⟩ hpm
      simp only [inc, Finset.mem_filter, Finset.mem_product] at hpm
      exact hstep_mem p hpm.1.1 m hpm.1.2 hpm.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_le_sum fun c hc => ?_
    have hfilt : (inc.filter fun pm => step pm.1 pm.2 = c) =
        ((PSet ×ˢ MSet).filter fun pm => Pairs pm.1 pm.2 ∧ step pm.1 pm.2 = c) := by
      ext pm
      simp only [inc, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hfilt]
    exact hupper c hc
  have h3 : (∑ c ∈ CSet, M (typeOf c)) =
      ∑ w ∈ typeUniv, M w * (CSet.filter fun c => typeOf c = w).card := by
    rw [← Finset.sum_fiberwise_of_maps_to htype_mem (f := fun c => M (typeOf c))]
    refine Finset.sum_congr rfl fun w _ => ?_
    calc (∑ c ∈ CSet.filter (fun c => typeOf c = w), M (typeOf c))
        = ∑ _c ∈ CSet.filter (fun c => typeOf c = w), M w := by
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [(Finset.mem_filter.1 hc).2]
      _ = M w * (CSet.filter fun c => typeOf c = w).card := by
            simp [Nat.mul_comm]
  omega

/-- Allowable overcount monotonicity: replacing inverse counts `M` with any upper bound `M'`
preserves inequality `(6)`. -/
theorem inverse_overcount_mono {TypeId : Type*} (typeUniv : Finset TypeId)
    (L X_par : ℕ) (X : TypeId → ℕ) (M M' : TypeId → ℕ)
    (hle : ∀ w ∈ typeUniv, M w ≤ M' w)
    (h6 : L * X_par ≤ ∑ w ∈ typeUniv, M w * X w) :
    L * X_par ≤ ∑ w ∈ typeUniv, M' w * X w := by
  refine h6.trans (Finset.sum_le_sum fun w hw => ?_)
  exact Nat.mul_le_mul_right (X w) (hle w hw)

end FiniteDoubleCount

section SplitOrAppend

variable {n : ℕ}

/-- Split a `Nodup` list `p` immediately before `z ∈ p` into `(prefix, z :: suffix)`. -/
def splitBefore (z : Fin n) : List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [])
  | x :: xs =>
    if x = z then ([], x :: xs)
    else
      let r := splitBefore z xs
      (x :: r.1, r.2)

theorem splitBefore_append (z : Fin n) :
    ∀ p : List (Fin n), (splitBefore z p).1 ++ (splitBefore z p).2 = p
  | [] => rfl
  | x :: xs => by
    by_cases h : x = z
    · simp [splitBefore, h]
    · simp [splitBefore, h, splitBefore_append z xs]

theorem splitBefore_snd_head (z : Fin n) :
    ∀ p : List (Fin n), z ∈ p → (splitBefore z p).2.head? = some z
  | [], hz => by simp at hz
  | x :: xs, hz => by
    by_cases h : x = z
    · subst h; simp [splitBefore]
    · simp only [splitBefore, h, ↓reduceIte]
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact absurd rfl h
      · exact splitBefore_snd_head z xs hz'

theorem splitBefore_fst_ne_nil (z : Fin n) {p : List (Fin n)} (hz : z ∈ p)
    (hhead : p.head? ≠ some z) : (splitBefore z p).1 ≠ [] := by
  cases hp : p with
  | nil => simp [hp] at hz
  | cons x xs =>
    have hne : x ≠ z := by
      intro h; subst h; apply hhead; rw [hp]; rfl
    simp [splitBefore, hne]

theorem splitBefore_snd_ne_nil (z : Fin n) {p : List (Fin n)} (hz : z ∈ p) :
    (splitBefore z p).2 ≠ [] := by
  intro h0
  have := splitBefore_snd_head z p hz
  rw [h0] at this
  simp at this

theorem splitBefore_valid (adj : Fin n → Fin n → Prop) (K : Finset (Fin n)) (z : Fin n)
    {p : List (Fin n)} (hp : IsExteriorPath adj K p) (hz : z ∈ p) (hhead : p.head? ≠ some z) :
    IsExteriorPath adj K (splitBefore z p).1 ∧ IsExteriorPath adj K (splitBefore z p).2 ∧
      List.Disjoint (splitBefore z p).1 (splitBefore z p).2 := by
  have happ := splitBefore_append z p
  have hnd := hp.2.1
  have hch := hp.2.2.1
  rw [← happ] at hnd hch
  have hnd_app := List.nodup_append.1 hnd
  refine ⟨⟨splitBefore_fst_ne_nil z hz hhead, hnd_app.1, hch.left_of_append, ?_⟩,
    ⟨splitBefore_snd_ne_nil z hz, hnd_app.2.1, hch.right_of_append, ?_⟩,
    fun a ha1 ha2 => hnd_app.2.2 a ha1 a ha2 rfl⟩
  · intro v hv; exact hp.2.2.2 v (by rw [← happ]; exact List.mem_append_left _ hv)
  · intro v hv; exact hp.2.2.2 v (by rw [← happ]; exact List.mem_append_right _ hv)

end SplitOrAppend

/-- Column-based head-slot type for grouped Type-C (Theorem 4): `none` = absent,
`some (false, c)` = nonsingleton with end column `c`, `some (true, c)` = singleton of column `c`. -/
abbrev FlagSlotType := Option (Bool × ℕ)

/-- Predicate that a head-labelled record `R` has slot-type assignment `T : Fin 4 → FlagSlotType`
relative to column function `col : Fin n → ℕ`. -/
def HasFlagType {adj : Fin n → Fin n → Prop} {K : Finset (Fin n)}
    (col : Fin n → ℕ) (elig : Fin 4 → Fin n → Prop)
    (R : LabelledRecord adj K 4 elig) (T : Fin 4 → FlagSlotType) : Prop :=
  ∀ i : Fin 4,
    match T i with
    | none => R.slot i = none
    | some (isSing, c) =>
      ∃ p, R.slot i = some p ∧ (isSing ↔ p.length = 1) ∧
        ∃ z, p.getLast? = some z ∧ col z = c

/-- Singleton-relabelling equality (Theorem 4 §5.1): if `T₁` and `T₂` lie in the same group
(identical nonsingleton slots and a permutation `σ : Fin 4 ≃ Fin 4` taking singleton slots of
each column `c` in `T₁` to eligible singleton slots of column `c` in `T₂`), then their actual
labelled record counts are equal (`X T₁ = X T₂`). -/
theorem singleton_relabel_card_eq {adj : Fin n → Fin n → Prop} {K : Finset (Fin n)}
    (col : Fin n → ℕ) (elig : Fin 4 → Fin n → Prop)
    (T₁ T₂ : Fin 4 → FlagSlotType)
    (σ : Fin 4 ≃ Fin 4)
    (hσ_eq : ∀ i, T₂ (σ i) = T₁ i)
    (hσ_ns : ∀ i c, T₁ i = some (false, c) → σ i = i)
    (hσ_sing : ∀ i c z, T₁ i = some (true, c) → col z = c → elig (σ i) z)
    (hσ_sing_inv : ∀ i c z, T₁ i = some (true, c) → col z = c → elig i z) :
    Nat.card {R : LabelledRecord adj K 4 elig // HasFlagType col elig R T₁} =
      Nat.card {R : LabelledRecord adj K 4 elig // HasFlagType col elig R T₂} := by
  let fwd : {R : LabelledRecord adj K 4 elig // HasFlagType col elig R T₁} →
      {R : LabelledRecord adj K 4 elig // HasFlagType col elig R T₂} := fun ⟨R, hR⟩ =>
    ⟨{ slot := fun j => R.slot (σ.symm j)
       card_le := by
         have hbij : (Finset.univ.filter fun j : Fin 4 => (R.slot (σ.symm j)).isSome).card =
             (Finset.univ.filter fun j : Fin 4 => (R.slot j).isSome).card := by
           refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
           · intro j hj
             simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
             exact hj
           · intro j₁ _ j₂ _ h; exact σ.symm.injective h
           · intro j hj
             refine ⟨σ j, ?_, by simp⟩
             simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
             simpa using hj
         rw [hbij]; exact R.card_le
       valid := by
         intro j p hp
         have hv := R.valid (σ.symm j) p hp
         refine ⟨hv.1, ?_⟩
         have hT := hR (σ.symm j)
         cases hTj : T₁ (σ.symm j) with
         | none =>
           rw [hTj] at hT
           rw [hT] at hp
           simp at hp
         | some bc =>
           rcases bc with ⟨isSing, c⟩
           rw [hTj] at hT
           obtain ⟨p', hp', hsing, z, hz_last, hz_col⟩ := hT
           rw [hp] at hp'
           have hp_eq : p = p' := Option.some.inj hp'
           subst hp_eq
           cases isSing with
           | false =>
             have hfix := hσ_ns (σ.symm j) c hTj
             have hj_eq : σ.symm j = j := by
               calc σ.symm j = σ (σ.symm j) := hfix.symm
                 _ = j := σ.apply_symm_apply j
             obtain ⟨x, hx_head, hx_elig⟩ := hv.2
             rw [hj_eq] at hx_elig
             exact ⟨x, hx_head, hx_elig⟩
           | true =>
             have hlen1 : p.length = 1 := hsing.1 rfl
             rcases p with _ | ⟨x, xs⟩
             · simp at hlen1
             · rcases xs with _ | ⟨_, _⟩
               · have hxz : x = z := by
                   simp only [List.getLast?_singleton, Option.some.injEq] at hz_last
                   exact hz_last
                 subst hxz
                 have hel := hσ_sing (σ.symm j) c x hTj hz_col
                 rw [σ.apply_symm_apply] at hel
                 exact ⟨x, rfl, hel⟩
               · simp at hlen1
       disjoint := fun j₁ j₂ p₁ p₂ hjne hp₁ hp₂ =>
         R.disjoint (σ.symm j₁) (σ.symm j₂) p₁ p₂
           (fun h => hjne (σ.symm.injective h)) hp₁ hp₂ }, by
      intro j
      have hT := hR (σ.symm j)
      have hT2 : T₂ j = T₁ (σ.symm j) := by simpa using hσ_eq (σ.symm j)
      rw [hT2]
      exact hT⟩
  let bwd : {R : LabelledRecord adj K 4 elig // HasFlagType col elig R T₂} →
      {R : LabelledRecord adj K 4 elig // HasFlagType col elig R T₁} := fun ⟨R, hR⟩ =>
    ⟨{ slot := fun i => R.slot (σ i)
       card_le := by
         have hbij : (Finset.univ.filter fun i : Fin 4 => (R.slot (σ i)).isSome).card =
             (Finset.univ.filter fun i : Fin 4 => (R.slot i).isSome).card := by
           refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
           · intro i hi
             simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
             exact hi
           · intro i₁ _ i₂ _ h; exact σ.injective h
           · intro i hi
             refine ⟨σ.symm i, ?_, by simp⟩
             simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
             simpa using hi
         rw [hbij]; exact R.card_le
       valid := by
         intro i p hp
         have hv := R.valid (σ i) p hp
         refine ⟨hv.1, ?_⟩
         have hT := hR (σ i)
         rw [hσ_eq i] at hT
         cases hTi : T₁ i with
         | none =>
           rw [hTi] at hT
           rw [hT] at hp
           simp at hp
         | some bc =>
           rcases bc with ⟨isSing, c⟩
           rw [hTi] at hT
           obtain ⟨p', hp', hsing, z, hz_last, hz_col⟩ := hT
           rw [hp] at hp'
           have hp_eq : p = p' := Option.some.inj hp'
           subst hp_eq
           cases isSing with
           | false =>
             have hfix := hσ_ns i c hTi
             obtain ⟨x, hx_head, hx_elig⟩ := hv.2
             rw [hfix] at hx_elig
             exact ⟨x, hx_head, hx_elig⟩
           | true =>
             have hlen1 : p.length = 1 := hsing.1 rfl
             rcases p with _ | ⟨x, xs⟩
             · simp at hlen1
             · rcases xs with _ | ⟨_, _⟩
               · have hxz : x = z := by
                   simp only [List.getLast?_singleton, Option.some.injEq] at hz_last
                   exact hz_last
                 subst hxz
                 exact ⟨x, rfl, hσ_sing_inv i c x hTi hz_col⟩
               · simp at hlen1
       disjoint := fun i₁ i₂ p₁ p₂ hine hp₁ hp₂ =>
         R.disjoint (σ i₁) (σ i₂) p₁ p₂ (fun h => hine (σ.injective h)) hp₁ hp₂ }, by
      intro i
      have hT := hR (σ i)
      rw [hσ_eq i] at hT
      exact hT⟩
  exact Nat.card_congr ⟨fwd, bwd,
    fun ⟨R, hR⟩ => Subtype.ext (labelledRecord_ext (by funext i; dsimp only [fwd, bwd]; simp)),
    fun ⟨R, hR⟩ => Subtype.ext (labelledRecord_ext (by funext j; dsimp only [fwd, bwd]; simp))⟩

/-- Outsider outlet set of head `i` (`Heads.Star4.outlets`). -/
noncomputable def StarContext.outlets {n : ℕ} {adj : Fin n → Fin n → Prop}
    (S : StarContext adj) (i : Fin 4) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => x ∉ S.K ∧ adj (S.heads i) x

/-- Outlet count `d^+(h_i) - d^+_K(h_i)` (`Heads.Star4.outletCount`). -/
noncomputable def StarContext.outletCount {n : ℕ} {adj : Fin n → Fin n → Prop}
    (S : StarContext adj) (i : Fin 4) : ℕ :=
  (S.outlets i).card

/-- 4-bit column signature of a vertex in `{0..15}` (`Heads.Star4.col`). -/
noncomputable def StarContext.col {n : ℕ} {adj : Fin n → Fin n → Prop}
    (S : StarContext adj) (x : Fin n) : ℕ := by
  classical
  exact ∑ i : Fin 4, if adj (S.heads i) x then 2 ^ i.1 else 0

end OMA.Reid.M2

namespace OMA.Reid.Four.FlagCKernel

def minReq : Nat → Nat
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | _ => 4

def smask (h k : Nat) : Nat :=
  let low := k &&& ((1 <<< h) - 1)
  let high := (k >>> h) <<< (h + 1)
  high ||| (1 <<< h) ||| low

def smaskIdx (h m : Nat) : Nat :=
  let low := m &&& ((1 <<< h) - 1)
  let high := (m >>> (h + 1)) <<< h
  high ||| low

theorem smask_lt_16 {h k : Nat} (hh : h < 4) (hk : k < 8) : smask h k < 16 := by
  have hd : ((List.range 4).all fun h => (List.range 8).all fun k => smask h k < 16) = true := by
    decide
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hd
  exact hd h hh k hk

theorem smask_bit_self {h k : Nat} (hh : h < 4) (hk : k < 8) :
    ((smask h k >>> h) &&& 1) = 1 := by
  have hd : ((List.range 4).all fun h => (List.range 8).all fun k =>
      ((smask h k >>> h) &&& 1) == 1) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hd
  exact hd h hh k hk

theorem smaskIdx_lt_8 {h m : Nat} (hh : h < 4) (hm : m < 16) : smaskIdx h m < 8 := by
  have hd : ((List.range 4).all fun h => (List.range 16).all fun m => smaskIdx h m < 8) = true := by
    decide
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hd
  exact hd h hh m hm

theorem smaskIdx_smask {h k : Nat} (hh : h < 4) (hk : k < 8) :
    smaskIdx h (smask h k) = k := by
  have hd : ((List.range 4).all fun h => (List.range 8).all fun k =>
      smaskIdx h (smask h k) == k) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hd
  exact hd h hh k hk

theorem smask_smaskIdx {h m : Nat} (hh : h < 4) (hm : m < 16)
    (hbit : ((m >>> h) &&& 1) = 1) : smask h (smaskIdx h m) = m := by
  have hd : ((List.range 4).all fun h => (List.range 16).all fun m =>
      ((m >>> h) &&& 1) != 1 || smask h (smaskIdx h m) == m) = true := by decide
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hd
  rcases hd h hh m hm with hne | heq
  · exact absurd hbit hne
  · exact heq

def decDigit (h d : Nat) : Option (Bool × Nat) :=
  if d == 0 then none
  else if d <= 16 then some (false, d - 1)
  else some (true, smask h (d - 17))

def pow25 : Nat → Nat
  | 0 => 1
  | 1 => 25
  | 2 => 625
  | _ => 15625

def digitAt (t h : Nat) : Nat := (t / pow25 h) % 25

def setDigit (t h d : Nat) : Nat :=
  let old := digitAt t h
  t + d * pow25 h - old * pow25 h

def hasEdgeC : Nat → Nat → Bool
  | 0, 1 | 1, 2 | 2, 0 | 0, 3 | 1, 3 | 2, 3 => true
  | _, _ => false

def endAt (t h : Nat) : Nat :=
  match decDigit h (digitAt t h) with
  | none => 0
  | some (_, m) => m + 1

def insAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insAll x ys).map (y :: ·)

def permsNat : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permsNat xs).flatMap (insAll x)

def sublistsNat : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let rest := sublistsNat xs
    rest ++ rest.map (x :: ·)

def allPerms4 : List (List Nat) :=
  ((sublistsNat [0, 1, 2, 3]).filter fun s => !s.isEmpty).flatMap permsNat

def eAt4 (e0 e1 e2 e3 : Nat) : Nat → Nat
  | 0 => e0
  | 1 => e1
  | 2 => e2
  | _ => e3

def seqValid (eAt : Nat → Nat) (seq : List Nat) : Bool :=
  let occ := fun h => eAt h != 0
  let covers := (!occ 0 || seq.contains 0) && (!occ 1 || seq.contains 1) &&
                (!occ 2 || seq.contains 2) && (!occ 3 || seq.contains 3)
  let rec checkPairs : List Nat → Bool
    | a :: b :: rest =>
      let ea := eAt a
      let ok := if ea != 0 then (((ea - 1) >>> b) &&& 1) == 0 else hasEdgeC a b
      if ok then checkPairs (b :: rest) else false
    | _ => true
  covers && checkPairs seq

def seqStep (eAt : Nat → Nat) (h : Nat) (acc : Int) (seq : List Nat) : Int :=
  if !seqValid eAt seq then acc
  else
    let hd := seq.headD 0
    let lst := seq.getLastD 0
    if eAt lst != 0 then (if hd == h then acc + 1 else acc)
    else if seq.length >= 2 && lst == h then acc - 1
    else acc

def starCoefSpec (e0 e1 e2 e3 : Nat) (h : Nat) : Int :=
  allPerms4.foldl (seqStep (eAt4 e0 e1 e2 e3) h) 0

def starSumSpec (e0 e1 e2 e3 : Nat) : Int :=
  36 * (starCoefSpec e0 e1 e2 e3 0 + starCoefSpec e0 e1 e2 e3 1 + starCoefSpec e0 e1 e2 e3 2)

def swap2 (x y : Nat) : Nat × Nat := if x <= y then (x, y) else (y, x)

def sort4 (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let p1 := swap2 a b
  let p2 := swap2 c d
  let p3 := swap2 p1.1 p2.1
  let p4 := swap2 p1.2 p2.2
  let p5 := swap2 p4.1 p3.2
  (p3.1, p5.1, p5.2, p4.2)

def groupCode (t : Nat) : Nat :=
  let d0 := digitAt t 0
  let d1 := digitAt t 1
  let d2 := digitAt t 2
  let d3 := digitAt t 3
  let ns0 := if 1 <= d0 && d0 <= 16 then d0 else 0
  let ns1 := if 1 <= d1 && d1 <= 16 then d1 else 0
  let ns2 := if 1 <= d2 && d2 <= 16 then d2 else 0
  let ns3 := if 1 <= d3 && d3 <= 16 then d3 else 0
  let nsCode := ns0 + 17 * (ns1 + 17 * (ns2 + 17 * ns3))
  let s0 := if d0 >= 17 then smask 0 (d0 - 17) + 1 else 17
  let s1 := if d1 >= 17 then smask 1 (d1 - 17) + 1 else 17
  let s2 := if d2 >= 17 then smask 2 (d2 - 17) + 1 else 17
  let s3 := if d3 >= 17 then smask 3 (d3 - 17) + 1 else 17
  let (a, b, c, d) := sort4 s0 s1 s2 s3
  let p0 := if a == 17 then 0 else a
  let p1 := if b == 17 then 0 else b
  let p2 := if c == 17 then 0 else c
  let p3 := if d == 17 then 0 else d
  let ssCode := p0 + 17 * (p1 + 17 * (p2 + 17 * p3))
  nsCode + 83521 * ssCode

def budgetAt (t h : Nat) : Nat :=
  let used := [0, 1, 2, 3].foldl (fun acc j =>
    match decDigit j (digitAt t j) with
    | none => acc
    | some (false, _) => acc + 1
    | some (true, m) => if ((m >>> h) &&& 1) == 1 then acc + 1 else acc) 0
  minReq h - used

end OMA.Reid.Four.FlagCKernel

namespace OMA.Reid.Four.FlagC

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid OMA.Reid.Four
open OMA.Reid.Four.FlagCKernel OMA.Reid.M2

def rawBaseScore (u : Fin 390625) : ℤ :=
  starSumSpec (endAt u.1 0) (endAt u.1 1) (endAt u.1 2) (endAt u.1 3)

private theorem sort4_perm (a b c d : ℕ) :
    List.Perm [(sort4 a b c d).1, (sort4 a b c d).2.1, (sort4 a b c d).2.2.1, (sort4 a b c d).2.2.2]
      [a, b, c, d] := by
  have hswap : ∀ x y : ℕ, List.Perm [(swap2 x y).1, (swap2 x y).2] [x, y] := fun x y => by
    unfold swap2
    split_ifs
    · exact List.Perm.refl _
    · exact List.Perm.swap x y []
  unfold sort4
  dsimp only
  let p1 := swap2 a b
  let p2 := swap2 c d
  let p3 := swap2 p1.1 p2.1
  let p4 := swap2 p1.2 p2.2
  let p5 := swap2 p4.1 p3.2
  have h1 := hswap a b
  have h2 := hswap c d
  have h3 := hswap p1.1 p2.1
  have h4 := hswap p1.2 p2.2
  have h5 := hswap p4.1 p3.2
  have ha : List.Perm [p3.1, p5.1, p5.2, p4.2] [p3.1, p4.1, p3.2, p4.2] :=
    List.Perm.cons _ (List.Perm.append_right [p4.2] h5)
  have hb : List.Perm [p3.1, p4.1, p3.2, p4.2] [p3.1, p3.2, p4.1, p4.2] :=
    List.Perm.cons _ (List.Perm.swap p3.2 p4.1 [p4.2])
  have hc : List.Perm [p3.1, p3.2, p4.1, p4.2] [p1.1, p2.1, p1.2, p2.2] :=
    h3.append h4
  have hd : List.Perm [p1.1, p2.1, p1.2, p2.2] [p1.1, p1.2, p2.1, p2.2] :=
    List.Perm.cons _ (List.Perm.swap p1.2 p2.1 [p2.2])
  have he : List.Perm [p1.1, p1.2, p2.1, p2.2] [a, b, c, d] :=
    h1.append h2
  exact ha.trans (hb.trans (hc.trans (hd.trans he)))

private theorem sort4_sorted (a b c d : ℕ) :
    (sort4 a b c d).1 ≤ (sort4 a b c d).2.1 ∧
    (sort4 a b c d).2.1 ≤ (sort4 a b c d).2.2.1 ∧
    (sort4 a b c d).2.2.1 ≤ (sort4 a b c d).2.2.2 := by
  have hsw : ∀ x y : ℕ, (swap2 x y).1 ≤ (swap2 x y).2 ∧
      (swap2 x y).1 ≤ x ∧ (swap2 x y).1 ≤ y ∧
      x ≤ (swap2 x y).2 ∧ y ≤ (swap2 x y).2 ∧
      (∀ z, z ≤ x → z ≤ y → z ≤ (swap2 x y).1) ∧
      (∀ z, x ≤ z → y ≤ z → (swap2 x y).2 ≤ z) := fun x y => by
    unfold swap2; split_ifs <;> refine ⟨by omega, by omega, by omega, by omega, by omega, fun z _ _ => by omega, fun z _ _ => by omega⟩
  unfold sort4
  dsimp only
  set p1 := swap2 a b
  set p2 := swap2 c d
  set p3 := swap2 p1.1 p2.1
  set p4 := swap2 p1.2 p2.2
  set p5 := swap2 p4.1 p3.2
  have h1 := hsw a b
  have h2 := hsw c d
  have h3 := hsw p1.1 p2.1
  have h4 := hsw p1.2 p2.2
  have h5 := hsw p4.1 p3.2
  have hp3_p1 : p3.1 ≤ p1.1 := h3.2.1
  have hp3_p2 : p3.1 ≤ p2.1 := h3.2.2.1
  have hp1 : p1.1 ≤ p1.2 := h1.1
  have hp2 : p2.1 ≤ p2.2 := h2.1
  have hp3_p4 : p3.1 ≤ p4.1 := h4.2.2.2.2.2.1 p3.1 (Nat.le_trans hp3_p1 hp1) (Nat.le_trans hp3_p2 hp2)
  have hp3_p5 : p3.1 ≤ p5.1 := h5.2.2.2.2.2.1 p3.1 hp3_p4 h3.1
  have hp12_p42 : p1.2 ≤ p4.2 := h4.2.2.2.1
  have hp22_p42 : p2.2 ≤ p4.2 := h4.2.2.2.2.1
  have hp32_p42 : p3.2 ≤ p4.2 := h3.2.2.2.2.2.2 p4.2 (Nat.le_trans hp1 hp12_p42) (Nat.le_trans hp2 hp22_p42)
  have hp52_p42 : p5.2 ≤ p4.2 := h5.2.2.2.2.2.2 p4.2 h4.1 hp32_p42
  exact ⟨hp3_p5, h5.1, hp52_p42⟩

private theorem perm_sorted_eq {l₁ l₂ : List ℕ} (hp : List.Perm l₁ l₂)
    (hs₁ : l₁.Pairwise (· ≤ ·)) (hs₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise' hs₁ hs₂

def flagCInvBound (ut h i1 t : Nat) : Nat :=
  if i1 == 0 then
    (match decDigit h (digitAt t h) with
     | some (true, _) => if setDigit t h 0 == ut then 1 else 0
     | _ => 0) +
    ([0, 1, 2, 3].filter fun i =>
      !(i == h) && digitAt t i != 0 &&
      match decDigit h (digitAt t h) with
      | some (_, m) => setDigit (setDigit t h 0) i (m + 1) == ut
      | none => false).length
  else
    let ip := i1 - 1
    match decDigit h (digitAt t h) with
    | some (true, m) =>
      if !(ip == h) && digitAt t ip != 0 &&
          setDigit (setDigit t h 0) ip (m + 1) == ut
      then 1 else 0
    | _ => 0

theorem digitAt_lt_25 (t h : Nat) : digitAt t h < 25 := by
  unfold digitAt
  exact Nat.mod_lt _ (by decide)

theorem t_eq_digits {t : Nat} (ht : t < 390625) :
    t = digitAt t 0 + 25 * (digitAt t 1 + 25 * (digitAt t 2 + 25 * digitAt t 3)) := by
  simp only [digitAt, pow25]
  omega

theorem setDigit_lt {t h d : Nat} (ht : t < 390625) (hh : h < 4) (hd : d < 25) :
    setDigit t h d < 390625 := by
  rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl | rfl <;>
  · simp only [setDigit, digitAt, pow25] at *; omega

theorem digitAt_setDigit_self {t h d : Nat} (ht : t < 390625) (hh : h < 4) (hd : d < 25) :
    digitAt (setDigit t h d) h = d := by
  rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl | rfl <;>
  · simp only [setDigit, digitAt, pow25] at *; omega

theorem digitAt_setDigit_ne {t h j d : Nat} (ht : t < 390625) (hh : h < 4) (hj : j < 4)
    (hne : j ≠ h) (hd : d < 25) :
    digitAt (setDigit t h d) j = digitAt t j := by
  rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | (simp only [setDigit, digitAt, pow25] at *; omega)

theorem setDigit_eq_of_digits {t₁ t₂ : Nat} (ht₁ : t₁ < 390625) (ht₂ : t₂ < 390625)
    (hdig : ∀ h < 4, digitAt t₁ h = digitAt t₂ h) : t₁ = t₂ := by
  rw [t_eq_digits ht₁, t_eq_digits ht₂]
  simp only [hdig 0 (by decide), hdig 1 (by decide), hdig 2 (by decide), hdig 3 (by decide)]

section GraphBridgeC

open scoped Classical

private theorem hasEdgeC_iff_edgeC (i j : Fin 4) :
    hasEdgeC i.1 j.1 = true ↔ Heads.edgeC i j = true := by
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
private theorem allPerms4_nodup : allPerms4.Nodup := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
private theorem mem_allPerms4_props {s : List ℕ} (hs : s ∈ allPerms4) :
    s.Nodup ∧ s ≠ [] ∧ ∀ x ∈ s, x < 4 := by
  have hall : (allPerms4.all fun t => decide (t.Nodup && !t.isEmpty && t.all (· < 4))) = true := by
    decide
  have h := List.all_eq_true.1 hall s hs
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  refine ⟨h.1.1, ?_, fun x hx => h.2 x hx⟩
  intro hemp; simp [hemp] at h

private theorem mem_sublistsNat_of_sublist :
    ∀ {s l : List ℕ}, s.Sublist l → s ∈ sublistsNat l
  | [], [], _ => by simp [sublistsNat]
  | s, a :: l, hs => by
    simp only [sublistsNat, List.mem_append, List.mem_map]
    cases hs with
    | cons _ hs' => exact Or.inl (mem_sublistsNat_of_sublist hs')
    | cons_cons _ hs' => exact Or.inr ⟨_, mem_sublistsNat_of_sublist hs', rfl⟩

private theorem mem_insAll_iff (x : ℕ) :
    ∀ (t s : List ℕ), s ∈ insAll x t ↔ ∃ pref suf, t = pref ++ suf ∧ s = pref ++ x :: suf
  | [], s => by
    simp only [insAll, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨pref, suf, hp, rfl⟩
      rcases List.append_eq_nil_iff.1 hp.symm with ⟨rfl, rfl⟩; rfl
  | y :: ys, s => by
    simp only [insAll, List.mem_cons, List.mem_map, mem_insAll_iff x ys]
    constructor
    · rintro (rfl | ⟨s', ⟨pref, suf, hys, rfl⟩, rfl⟩)
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · exact ⟨y :: pref, suf, by rw [hys]; rfl, rfl⟩
    · rintro ⟨pref, suf, hp, rfl⟩
      cases pref with
      | nil => simp at hp; subst hp; exact Or.inl rfl
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at hp
        rcases hp with ⟨rfl, hzs⟩
        exact Or.inr ⟨zs ++ x :: suf, ⟨zs, suf, hzs, rfl⟩, rfl⟩

private theorem mem_permsNat_of_perm :
    ∀ {l s : List ℕ}, s.Perm l → s ∈ permsNat l
  | [], s, hp => by rw [← hp.symm.nil_eq]; simp [permsNat]
  | a :: l, s, hp => by
    simp only [permsNat, List.mem_flatMap]
    have ha : a ∈ s := hp.symm.subset List.mem_cons_self
    obtain ⟨pref, suf, rfl⟩ := List.append_of_mem ha
    have hp' : (pref ++ suf).Perm l := by
      have hmid : (pref ++ a :: suf).Perm (a :: (pref ++ suf)) := List.perm_middle
      exact (hmid.symm.trans hp).cons_inv
    refine ⟨pref ++ suf, mem_permsNat_of_perm hp', ?_⟩
    exact (mem_insAll_iff a (pref ++ suf) (pref ++ a :: suf)).2 ⟨pref, suf, rfl, rfl⟩

private theorem mem_allPerms4_of_nodup {s : List ℕ} (hnd : s.Nodup) (hne : s ≠ [])
    (hlt : ∀ x ∈ s, x < 4) : s ∈ allPerms4 := by
  unfold allPerms4
  rw [List.mem_flatMap]
  let sub := [0, 1, 2, 3].filter (· ∈ s)
  have hsub : sub.Sublist [0, 1, 2, 3] := List.filter_sublist
  have hsub_nd : sub.Nodup := (by decide : ([0, 1, 2, 3] : List ℕ).Nodup).filter _
  have hperm : s.Perm sub := by
    rw [List.perm_ext_iff_of_nodup hnd hsub_nd]
    intro x
    simp only [sub, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨by
      have h4 := hlt x hx
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> decide,
      hx⟩, fun h => h.2⟩
  have hsub_ne : (!sub.isEmpty) = true := by
    cases h : sub with
    | nil =>
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s hne
      have hx' := hperm.subset hx
      rw [h] at hx'; simp at hx'
    | cons _ _ => rfl
  refine ⟨sub, List.mem_filter.2 ⟨mem_sublistsNat_of_sublist hsub, hsub_ne⟩,
    mem_permsNat_of_perm hperm⟩

private theorem foldl_seqStep_eq_sum (eAt : ℕ → ℕ) (h : ℕ) (l : List (List ℕ)) (acc : ℤ) :
    l.foldl (seqStep eAt h) acc = acc + (l.map fun s => seqStep eAt h 0 s).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons s ss ih =>
    have hstep : seqStep eAt h acc s = acc + seqStep eAt h 0 s := by
      unfold seqStep
      split <;> [omega; (dsimp only; split <;> [split <;> omega; split <;> omega])]
    rw [List.foldl_cons, hstep, ih, List.map_cons, List.sum_cons]
    omega

section StarModelC

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

def starContextOfTypeC (C : Heads.TypeC adj) : StarContext adj where
  v := C.v
  heads := C.h
  heads_inj := C.h.injective
  v_ne_heads i := (C.hv i).symm
  v_out := C.out

theorem starContext_K_eq (C : Heads.TypeC adj) :
    (starContextOfTypeC C).K = C.core := by
  ext x
  simp only [StarContext.mem_K_iff, Heads.Star4.mem_core_iff]
  rfl

theorem starContext_col_eq (C : Heads.TypeC adj) (x : Fin n) :
    (starContextOfTypeC C).col x = C.col x := by
  simp only [StarContext.col, Heads.Star4.col]
  rfl

theorem starContext_outlets_eq (C : Heads.TypeC adj) (i : Fin 4) :
    (starContextOfTypeC C).outlets i = C.outlets i := by
  ext x
  simp only [StarContext.outlets, Finset.mem_filter, Finset.mem_univ, true_and,
    Heads.Star4.mem_outlets_iff, starContext_K_eq]
  rfl

abbrev LRecC {n : ℕ} {adj : Fin n → Fin n → Prop} (C : Heads.TypeC adj) :=
  LabelledRecord adj (starContextOfTypeC C).K 4 (fun i x => adj (C.h i) x)

noncomputable instance {n : ℕ} {adj : Fin n → Fin n → Prop} (C : Heads.TypeC adj) :
    Fintype (LRecC C) :=
  @Fintype.ofFinite _ (finite_labelledRecord adj (starContextOfTypeC C).K 4 (fun i x => adj (C.h i) x))

def flagTypeOfCode (t : ℕ) : Fin 4 → FlagSlotType :=
  fun i => decDigit i.1 (digitAt t i.1)

noncomputable def slotDigit (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4) : ℕ :=
  if h : ∃ p, R.slot i = some p then
    let p := Classical.choose h
    let hp := Classical.choose_spec h
    let z := p.getLast (R.valid i p hp).1.1
    let c := (starContextOfTypeC C).col z
    if p.length == 1 then 17 + smaskIdx i.1 c else c + 1
  else 0

private theorem slotDigit_lt_25 (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4) :
    slotDigit C R i < 25 := by
  unfold slotDigit
  by_cases h : ∃ p, R.slot i = some p
  · simp only [h, ↓reduceDIte]
    set p := Classical.choose h
    set hp := Classical.choose_spec h
    set z := p.getLast (R.valid i p hp).1.1
    have hc : (starContextOfTypeC C).col z < 16 := by
      rw [starContext_col_eq]; exact C.col_lt_16 z
    split_ifs
    · have hs := smaskIdx_lt_8 i.2 hc
      omega
    · omega
  · simp [h]

private theorem digitAt_pack25 (d0 d1 d2 d3 : ℕ)
    (h0 : d0 < 25) (h1 : d1 < 25) (h2 : d2 < 25) (h3 : d3 < 25) :
    let c := d0 + 25 * (d1 + 25 * (d2 + 25 * d3))
    digitAt c 0 = d0 ∧ digitAt c 1 = d1 ∧ digitAt c 2 = d2 ∧ digitAt c 3 = d3 := by
  dsimp only; simp only [digitAt, pow25]
  refine ⟨by omega, by omega, by omega, by omega⟩

noncomputable def codeOfRecord (C : Heads.TypeC adj) (R : LRecC C) : Fin 390625 :=
  ⟨slotDigit C R 0 + 25 * (slotDigit C R 1 + 25 * (slotDigit C R 2 + 25 * slotDigit C R 3)), by
    have h0 := slotDigit_lt_25 C R 0
    have h1 := slotDigit_lt_25 C R 1
    have h2 := slotDigit_lt_25 C R 2
    have h3 := slotDigit_lt_25 C R 3
    omega⟩

theorem digitAt_codeOfRecord (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4) :
    digitAt (codeOfRecord C R).1 i.1 = slotDigit C R i := by
  have hpk := digitAt_pack25 (slotDigit C R 0) (slotDigit C R 1) (slotDigit C R 2) (slotDigit C R 3)
    (slotDigit_lt_25 C R 0) (slotDigit_lt_25 C R 1) (slotDigit_lt_25 C R 2) (slotDigit_lt_25 C R 3)
  fin_cases i
  · exact hpk.1
  · exact hpk.2.1
  · exact hpk.2.2.1
  · exact hpk.2.2.2

theorem decDigit_slotDigit_none (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4)
    (h : R.slot i = none) : decDigit i.1 (slotDigit C R i) = none := by
  unfold slotDigit
  have hex : ¬ ∃ p, R.slot i = some p := fun ⟨p, hp⟩ => by rw [h] at hp; cases hp
  rw [dif_neg hex]
  rfl

theorem decDigit_slotDigit_some (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4)
    {p : List (Fin n)} (h : R.slot i = some p) :
    decDigit i.1 (slotDigit C R i) =
      some (decide (p.length = 1), (starContextOfTypeC C).col (p.getLast (R.valid i p h).1.1)) := by
  have h_for : ∀ (q : List (Fin n)) (hq : R.slot i = some q),
      decDigit i.1 (if q.length == 1 then 17 + smaskIdx i.1 ((starContextOfTypeC C).col (q.getLast (R.valid i q hq).1.1))
        else (starContextOfTypeC C).col (q.getLast (R.valid i q hq).1.1) + 1) =
      some (decide (q.length = 1), (starContextOfTypeC C).col (q.getLast (R.valid i q hq).1.1)) := by
    intro q hq
    have hv := R.valid i q hq
    set z := q.getLast hv.1.1
    have hc : (starContextOfTypeC C).col z < 16 := by
      rw [starContext_col_eq]; exact C.col_lt_16 z
    by_cases hlen : q.length = 1
    · have hlenb : (q.length == 1) = true := beq_iff_eq.2 hlen
      rw [if_pos hlenb]
      obtain ⟨x, hx_head, hadj⟩ := hv.2
      have hpx : q = [z] := by
        rcases q with _ | ⟨a, _ | ⟨b, t⟩⟩
        · exact absurd rfl hv.1.1
        · rfl
        · simp at hlen
      have hzx : z = x := by
        rw [hpx, List.head?_singleton, Option.some.injEq] at hx_head
        exact hx_head
      have hadj_z : adj (C.h i) z := hzx ▸ hadj
      have hbit : (((starContextOfTypeC C).col z >>> i.1) &&& 1) = 1 := by
        rw [starContext_col_eq, Nat.and_one_is_mod]
        exact (C.col_bit_iff z i).2 hadj_z
      have hs8 := smaskIdx_lt_8 i.2 hc
      unfold decDigit
      have hnz : (17 + smaskIdx i.1 ((starContextOfTypeC C).col z) == 0) = false :=
        beq_eq_false_iff_ne.2 (by omega)
      have hgt16 : ¬ (17 + smaskIdx i.1 ((starContextOfTypeC C).col z) ≤ 16) := by omega
      rw [if_neg (by simp [hnz]), if_neg hgt16, Nat.add_sub_cancel_left, smask_smaskIdx i.2 hc hbit,
        decide_eq_true hlen]
    · have hlenb : (q.length == 1) = false := beq_eq_false_iff_ne.2 hlen
      rw [if_neg (by simp [hlenb])]
      unfold decDigit
      have hnz : ((starContextOfTypeC C).col z + 1 == 0) = false :=
        beq_eq_false_iff_ne.2 (Nat.succ_ne_zero _)
      have hle16 : (starContextOfTypeC C).col z + 1 ≤ 16 := by omega
      rw [if_neg (by simp [hnz]), if_pos hle16, Nat.add_sub_cancel, decide_eq_false hlen]
  unfold slotDigit
  have hex : ∃ p', R.slot i = some p' := ⟨p, h⟩
  rw [dif_pos hex]
  have hp_eq : Classical.choose hex = p :=
    Option.some.inj ((Classical.choose_spec hex).symm.trans h)
  have h1 := h_for (Classical.choose hex) (Classical.choose_spec hex)
  have h2 : ∀ {q₁ q₂ : List (Fin n)} (h₁ : R.slot i = some q₁) (h₂ : R.slot i = some q₂),
      some (decide (q₁.length = 1), (starContextOfTypeC C).col (q₁.getLast (R.valid i q₁ h₁).1.1)) =
      some (decide (q₂.length = 1), (starContextOfTypeC C).col (q₂.getLast (R.valid i q₂ h₂).1.1)) := by
    intro q₁ q₂ h₁ h₂
    have e : q₁ = q₂ := Option.some.inj (h₁.symm.trans h₂)
    subst e; rfl
  exact h1.trans (h2 (Classical.choose_spec hex) h)

private theorem slotDigit_eq_zero_of_none (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4)
    (h : R.slot i = none) : slotDigit C R i = 0 := by
  unfold slotDigit
  have hex : ¬ ∃ p, R.slot i = some p := fun ⟨p, hp⟩ => by rw [h] at hp; cases hp
  rw [dif_neg hex]

private theorem slotDigit_eq_of_some (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4)
    {p : List (Fin n)} (h : R.slot i = some p) :
    slotDigit C R i =
      if p.length == 1 then 17 + smaskIdx i.1 ((starContextOfTypeC C).col (p.getLast (R.valid i p h).1.1))
      else (starContextOfTypeC C).col (p.getLast (R.valid i p h).1.1) + 1 := by
  unfold slotDigit
  have hex : ∃ p', R.slot i = some p' := ⟨p, h⟩
  rw [dif_pos hex]
  have h_uniq : ∀ {q : List (Fin n)} (hq : R.slot i = some q),
      (if q.length == 1 then 17 + smaskIdx i.1 ((starContextOfTypeC C).col (q.getLast (R.valid i q hq).1.1))
        else (starContextOfTypeC C).col (q.getLast (R.valid i q hq).1.1) + 1) =
      (if p.length == 1 then 17 + smaskIdx i.1 ((starContextOfTypeC C).col (p.getLast (R.valid i p h).1.1))
        else (starContextOfTypeC C).col (p.getLast (R.valid i p h).1.1) + 1) := fun hq => by
    have e : _ = p := Option.some.inj (hq.symm.trans h)
    subst e; rfl
  exact h_uniq (Classical.choose_spec hex)

private theorem decDigit_some_false' {h d m : ℕ} (hd : decDigit h d = some (false, m)) :
    d ≠ 0 ∧ d ≤ 16 ∧ m = d - 1 := by
  unfold decDigit at hd
  by_cases h0 : d = 0
  · simp [h0] at hd
  · have hb0 : (d == 0) = false := beq_eq_false_iff_ne.2 h0
    by_cases h16 : d ≤ 16
    · simp [hb0, h16] at hd; exact ⟨h0, h16, hd.symm⟩
    · simp [hb0, h16] at hd

private theorem decDigit_some_true' {h d m : ℕ} (hd : decDigit h d = some (true, m)) :
    17 ≤ d ∧ m = smask h (d - 17) := by
  unfold decDigit at hd
  by_cases h0 : d = 0
  · simp [h0] at hd
  · have hb0 : (d == 0) = false := beq_eq_false_iff_ne.2 h0
    by_cases h16 : d ≤ 16
    · simp [hb0, h16] at hd
    · simp [hb0, h16] at hd; exact ⟨by omega, hd.symm⟩

theorem hasFlagType_iff_codeOfRecord_eq (C : Heads.TypeC adj) (R : LRecC C)
    (u : Fin 390625) :
    HasFlagType (starContextOfTypeC C).col (fun i x => adj (C.h i) x) R (flagTypeOfCode u.1) ↔
      codeOfRecord C R = u := by
  constructor
  · intro hft
    apply Fin.ext
    refine setDigit_eq_of_digits (codeOfRecord C R).2 u.2 fun j hj => ?_
    let jf : Fin 4 := ⟨j, hj⟩
    rw [show j = jf.1 from rfl, digitAt_codeOfRecord C R jf]
    have hftj := hft jf
    dsimp [flagTypeOfCode] at hftj
    cases hd : decDigit j (digitAt u.1 j) with
    | none =>
      rw [hd] at hftj
      have hnone : ¬ ∃ p, R.slot jf = some p := fun ⟨p, hp⟩ => by rw [hp] at hftj; cases hftj
      unfold slotDigit
      rw [dif_neg hnone]
      unfold decDigit at hd
      split_ifs at hd with h0
      exact (beq_iff_eq.1 h0).symm
    | some sm =>
      rcases sm with ⟨isSing, c⟩
      rw [hd] at hftj
      obtain ⟨p, hp, hsing, z, hz_last, hcol⟩ := hftj
      have hne : p ≠ [] := (R.valid jf p hp).1.1
      have hget : p.getLast hne = z := by
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hz_last
        exact hz_last
      have hcol' : (starContextOfTypeC C).col (p.getLast (R.valid jf p hp).1.1) = c := by
        rw [hget]; exact hcol
      rw [slotDigit_eq_of_some C R jf hp, hcol']
      cases isSing with
      | false =>
        have hnp : ¬ p.length = 1 := fun h => by have := hsing.2 h; cases this
        have hnpb : (p.length == 1) = false := beq_eq_false_iff_ne.2 hnp
        rw [if_neg (by simp [hnpb])]
        have hd_f := decDigit_some_false' hd
        have hdig_eq : digitAt u.1 jf.1 = digitAt u.1 j := rfl
        rw [hdig_eq]
        omega
      | true =>
        have hp1 : p.length = 1 := hsing.1 rfl
        have hp1b : (p.length == 1) = true := beq_iff_eq.2 hp1
        rw [if_pos hp1b]
        have hd_t := decDigit_some_true' hd
        have hdig_eq : digitAt u.1 jf.1 = digitAt u.1 j := rfl
        rw [hd_t.2, smaskIdx_smask hj (by have := digitAt_lt_25 u.1 j; omega), hdig_eq]
        omega
  · rintro rfl i
    dsimp [flagTypeOfCode]
    rw [digitAt_codeOfRecord C R i]
    cases h : R.slot i with
    | none =>
      rw [decDigit_slotDigit_none C R i h]
      try rfl
      try exact h
    | some p =>
      rw [decDigit_slotDigit_some C R i h]
      dsimp only
      have hne := (R.valid i p h).1.1
      refine ⟨p, ?_, ⟨fun hd => of_decide_eq_true hd, fun hl => decide_eq_true hl⟩,
        p.getLast hne, List.getLast?_eq_some_getLast hne, rfl⟩
      try rfl
      try exact h

noncomputable def X_flagC (C : Heads.TypeC adj) (u : Fin 390625) : ℕ :=
  (Finset.univ.filter fun R : LRecC C => codeOfRecord C R = u).card

theorem X_flagC_eq_natCard (C : Heads.TypeC adj) (u : Fin 390625) :
    X_flagC C u =
      Nat.card {R : LRecC C // HasFlagType (starContextOfTypeC C).col
        (fun i x => adj (C.h i) x) R (flagTypeOfCode u.1)} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold X_flagC
  congr 1
  ext R
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hasFlagType_iff_codeOfRecord_eq C R u).symm

private theorem perm_subtype_equiv {α : Type*} [DecidableEq α] (f₁ f₂ : Fin 4 → α) :
    ∀ (l₁ l₂ : List (Fin 4)), l₁.Nodup → l₂.Nodup →
      (l₁.map f₁).Perm (l₂.map f₂) →
      ∃ e : {x : Fin 4 // x ∈ l₁} ≃ {x : Fin 4 // x ∈ l₂}, ∀ x, f₂ (e x).1 = f₁ x.1
  | [], l₂, _, _, hp => by
    cases l₂ with
    | nil =>
      refine ⟨⟨fun x => False.elim (by simpa using x.2),
        fun y => False.elim (by simpa using y.2),
        fun x => False.elim (by simpa using x.2),
        fun y => False.elim (by simpa using y.2)⟩, fun x => False.elim (by simpa using x.2)⟩
    | cons _ _ => simp at hp
  | a :: as, l₂, hnd1, hnd2, hp => by
    have ha_notin : a ∉ as := (List.nodup_cons.1 hnd1).1
    have has_nd : as.Nodup := (List.nodup_cons.1 hnd1).2
    have hmem_map : f₁ a ∈ l₂.map f₂ := hp.subset (by simp)
    obtain ⟨b, hb_l2, hfb⟩ := List.mem_map.1 hmem_map
    have hb_erase_nd : (l₂.erase b).Nodup := hnd2.erase b
    have hperm_erase : (as.map f₁).Perm ((l₂.erase b).map f₂) := by
      have h1 : (l₂.map f₂).Perm (f₁ a :: (l₂.erase b).map f₂) := by
        rw [← hfb, ← List.map_cons]
        exact (List.perm_cons_erase hb_l2).map f₂
      exact (hp.trans h1).cons_inv
    obtain ⟨e', he'⟩ := perm_subtype_equiv f₁ f₂ as (l₂.erase b) has_nd hb_erase_nd hperm_erase
    have hmem_erase : ∀ y : Fin 4, y ∈ l₂ → y ≠ b → y ∈ l₂.erase b := fun y hy hne =>
      (List.mem_erase_of_ne hne).2 hy
    have herase_mem : ∀ y : Fin 4, y ∈ l₂.erase b → y ∈ l₂ ∧ y ≠ b := fun y hy => by
      have hm := hnd2.mem_erase_iff.1 hy
      exact ⟨hm.2, hm.1⟩
    let toF : {x : Fin 4 // x ∈ a :: as} → {y : Fin 4 // y ∈ l₂} := fun ⟨x, hx⟩ =>
      if hxa : x = a then ⟨b, hb_l2⟩
      else ⟨(e' ⟨x, (List.mem_cons.1 hx).resolve_left hxa⟩).1,
        (herase_mem _ (e' ⟨x, _⟩).2).1⟩
    let invF : {y : Fin 4 // y ∈ l₂} → {x : Fin 4 // x ∈ a :: as} := fun ⟨y, hy⟩ =>
      if hyb : y = b then ⟨a, List.mem_cons_self⟩
      else ⟨(e'.symm ⟨y, hmem_erase y hy hyb⟩).1,
        List.mem_cons_of_mem _ (e'.symm ⟨y, _⟩).2⟩
    refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
    · rintro ⟨x, hx⟩
      dsimp only [toF, invF]
      by_cases hxa : x = a
      · subst hxa; simp
      · have hne_b : (e' ⟨x, (List.mem_cons.1 hx).resolve_left hxa⟩).1 ≠ b :=
          (herase_mem _ (e' ⟨x, _⟩).2).2
        simp only [hxa, ↓reduceDIte, hne_b]
        apply Subtype.ext
        change (e'.symm (e' ⟨x, (List.mem_cons.1 hx).resolve_left hxa⟩)).1 = x
        rw [Equiv.symm_apply_apply]
    · rintro ⟨y, hy⟩
      dsimp only [toF, invF]
      by_cases hyb : y = b
      · subst hyb; simp
      · have hne_a : (e'.symm ⟨y, hmem_erase y hy hyb⟩).1 ≠ a := fun heq =>
          ha_notin (heq ▸ (e'.symm ⟨y, hmem_erase y hy hyb⟩).2)
        simp only [hyb, ↓reduceDIte, hne_a]
        apply Subtype.ext
        change (e' (e'.symm ⟨y, hmem_erase y hy hyb⟩)).1 = y
        rw [Equiv.apply_symm_apply]
    · rintro ⟨x, hx⟩
      by_cases hxa : x = a
      · simp only [Equiv.coe_fn_mk, toF, hxa, ↓reduceDIte]
        exact hfb
      · simp only [Equiv.coe_fn_mk, toF, hxa, ↓reduceDIte]
        exact he' ⟨x, (List.mem_cons.1 hx).resolve_left hxa⟩

private theorem slot_decomp (t : ℕ) (i : Fin 4) :
    let d := digitAt t i.1
    let ns := if 1 ≤ d && d ≤ 16 then d else 0
    let s := if d ≥ 17 then smask i.1 (d - 17) + 1 else 17
    (ns ≠ 0 → flagTypeOfCode t i = some (false, ns - 1) ∧ s = 17) ∧
    (ns = 0 → flagTypeOfCode t i = if s == 17 then none else some (true, s - 1)) := by
  dsimp only [flagTypeOfCode, decDigit]
  have hdlt := digitAt_lt_25 t i.1
  by_cases h0 : digitAt t i.1 = 0
  · simp [h0]
  · have hb0 : (digitAt t i.1 == 0) = false := beq_eq_false_iff_ne.2 h0
    by_cases h16 : digitAt t i.1 ≤ 16
    · have hcond : (1 ≤ digitAt t i.1 && digitAt t i.1 ≤ 16) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hnge17 : ¬ (digitAt t i.1 ≥ 17) := by omega
      have hns : (if 1 ≤ digitAt t i.1 && digitAt t i.1 ≤ 16 then digitAt t i.1 else 0) =
          digitAt t i.1 := if_pos hcond
      have hs : (if digitAt t i.1 ≥ 17 then smask i.1 (digitAt t i.1 - 17) + 1 else 17) = 17 :=
        if_neg hnge17
      rw [hns, hs]
      simp [hb0, h16, h0]
    · have hge17 : digitAt t i.1 ≥ 17 := by omega
      have hsm := smask_lt_16 i.2 (show digitAt t i.1 - 17 < 8 by omega)
      have hne17 : (smask i.1 (digitAt t i.1 - 17) + 1 == 17) = false := by
        apply beq_eq_false_iff_ne.2; omega
      simp [hb0, h16, hge17, hne17]

private theorem pack17_lt (a0 a1 a2 a3 : ℕ)
    (h0 : a0 < 17) (h1 : a1 < 17) (h2 : a2 < 17) (h3 : a3 < 17) :
    a0 + 17 * (a1 + 17 * (a2 + 17 * a3)) < 83521 := by omega

private theorem pack17_eq_iff (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ)
    (ha0 : a0 < 17) (ha1 : a1 < 17) (ha2 : a2 < 17) (_ha3 : a3 < 17)
    (hb0 : b0 < 17) (hb1 : b1 < 17) (hb2 : b2 < 17) (_hb3 : b3 < 17)
    (h : a0 + 17 * (a1 + 17 * (a2 + 17 * a3)) = b0 + 17 * (b1 + 17 * (b2 + 17 * b3))) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 :=
  ⟨by omega, by omega, by omega, by omega⟩

private theorem groupCode_split_eq (ns1 ss1 ns2 ss2 : ℕ)
    (h1 : ns1 < 83521) (h2 : ns2 < 83521)
    (h : ns1 + 83521 * ss1 = ns2 + 83521 * ss2) :
    ns1 = ns2 ∧ ss1 = ss2 := ⟨by omega, by omega⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem flagC_group_card_eq (C : Heads.TypeC adj) {u₁ u₂ : Fin 390625}
    (hg : groupCode u₁.1 = groupCode u₂.1) : X_flagC C u₁ = X_flagC C u₂ := by
  rw [X_flagC_eq_natCard, X_flagC_eq_natCard]
  let nsOf := fun (t : ℕ) (i : Fin 4) =>
    let d := digitAt t i.1; if 1 ≤ d && d ≤ 16 then d else 0
  let sOf := fun (t : ℕ) (i : Fin 4) =>
    let d := digitAt t i.1; if d ≥ 17 then smask i.1 (d - 17) + 1 else 17
  have hns_lt : ∀ t i, nsOf t i < 17 := fun t i => by
    dsimp [nsOf]; split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · omega
  have hs_bd : ∀ t i, 1 ≤ sOf t i ∧ sOf t i ≤ 17 := fun t i => by
    dsimp [sOf]; split_ifs with h
    · have hlt25 := digitAt_lt_25 t i.1
      have := smask_lt_16 i.2 (show digitAt t i.1 - 17 < 8 by omega)
      omega
    · omega
  let pOf := fun (x : ℕ) => if x == 17 then 0 else x
  let r₁ := sort4 (sOf u₁.1 0) (sOf u₁.1 1) (sOf u₁.1 2) (sOf u₁.1 3)
  let r₂ := sort4 (sOf u₂.1 0) (sOf u₂.1 1) (sOf u₂.1 2) (sOf u₂.1 3)
  have hg_split : (nsOf u₁.1 0 + 17 * (nsOf u₁.1 1 + 17 * (nsOf u₁.1 2 + 17 * nsOf u₁.1 3)) =
      nsOf u₂.1 0 + 17 * (nsOf u₂.1 1 + 17 * (nsOf u₂.1 2 + 17 * nsOf u₂.1 3))) ∧
      (pOf r₁.1 + 17 * (pOf r₁.2.1 + 17 * (pOf r₁.2.2.1 + 17 * pOf r₁.2.2.2)) =
      pOf r₂.1 + 17 * (pOf r₂.2.1 + 17 * (pOf r₂.2.2.1 + 17 * pOf r₂.2.2.2))) :=
    groupCode_split_eq _ _ _ _
      (pack17_lt _ _ _ _ (hns_lt u₁.1 0) (hns_lt u₁.1 1) (hns_lt u₁.1 2) (hns_lt u₁.1 3))
      (pack17_lt _ _ _ _ (hns_lt u₂.1 0) (hns_lt u₂.1 1) (hns_lt u₂.1 2) (hns_lt u₂.1 3))
      hg
  have hns_eq_all : ∀ i : Fin 4, nsOf u₁.1 i = nsOf u₂.1 i := by
    have h4 := pack17_eq_iff _ _ _ _ _ _ _ _
      (hns_lt u₁.1 0) (hns_lt u₁.1 1) (hns_lt u₁.1 2) (hns_lt u₁.1 3)
      (hns_lt u₂.1 0) (hns_lt u₂.1 1) (hns_lt u₂.1 2) (hns_lt u₂.1 3) hg_split.1
    intro i; fin_cases i <;> [exact h4.1; exact h4.2.1; exact h4.2.2.1; exact h4.2.2.2]
  have hs_perm : ([0, 1, 2, 3] : List (Fin 4)).map (sOf u₁.1) |>.Perm
      (([0, 1, 2, 3] : List (Fin 4)).map (sOf u₂.1)) := by
    have hr1 := sort4_perm (sOf u₁.1 0) (sOf u₁.1 1) (sOf u₁.1 2) (sOf u₁.1 3)
    have hr2 := sort4_perm (sOf u₂.1 0) (sOf u₂.1 1) (sOf u₂.1 2) (sOf u₂.1 3)
    have hle17 : ∀ t : ℕ, ∀ r_s : List ℕ,
        r_s.Perm [sOf t 0, sOf t 1, sOf t 2, sOf t 3] →
        ∀ z ∈ r_s, 1 ≤ z ∧ z ≤ 17 := fun t r_s hp z hz => by
      rw [hp.mem_iff] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hs_bd t 0
      · exact hs_bd t 1
      · exact hs_bd t 2
      · exact hs_bd t 3
    have hb1 := hle17 u₁.1 [r₁.1, r₁.2.1, r₁.2.2.1, r₁.2.2.2] hr1
    have hb2 := hle17 u₂.1 [r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2] hr2
    have hp_lt : ∀ x, 1 ≤ x → x ≤ 17 → pOf x < 17 := fun x h1 h17 => by
      dsimp [pOf]; by_cases hx : x = 17 <;> simp [hx] <;> omega
    have hm10 : r₁.1 ∈ [r₁.1, r₁.2.1, r₁.2.2.1, r₁.2.2.2] := by simp
    have hm11 : r₁.2.1 ∈ [r₁.1, r₁.2.1, r₁.2.2.1, r₁.2.2.2] := by simp
    have hm12 : r₁.2.2.1 ∈ [r₁.1, r₁.2.1, r₁.2.2.1, r₁.2.2.2] := by simp
    have hm13 : r₁.2.2.2 ∈ [r₁.1, r₁.2.1, r₁.2.2.1, r₁.2.2.2] := by simp
    have hm20 : r₂.1 ∈ [r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2] := by simp
    have hm21 : r₂.2.1 ∈ [r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2] := by simp
    have hm22 : r₂.2.2.1 ∈ [r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2] := by simp
    have hm23 : r₂.2.2.2 ∈ [r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2] := by simp
    have h4 := pack17_eq_iff _ _ _ _ _ _ _ _
      (hp_lt _ (hb1 _ hm10).1 (hb1 _ hm10).2)
      (hp_lt _ (hb1 _ hm11).1 (hb1 _ hm11).2)
      (hp_lt _ (hb1 _ hm12).1 (hb1 _ hm12).2)
      (hp_lt _ (hb1 _ hm13).1 (hb1 _ hm13).2)
      (hp_lt _ (hb2 _ hm20).1 (hb2 _ hm20).2)
      (hp_lt _ (hb2 _ hm21).1 (hb2 _ hm21).2)
      (hp_lt _ (hb2 _ hm22).1 (hb2 _ hm22).2)
      (hp_lt _ (hb2 _ hm23).1 (hb2 _ hm23).2) hg_split.2
    have hp_inj : ∀ x y : ℕ, 1 ≤ x → x ≤ 17 → 1 ≤ y → y ≤ 17 →
        pOf x = pOf y → x = y := fun x y hx1 hx17 hy1 hy17 hxy => by
      dsimp [pOf] at hxy
      by_cases hx : x = 17 <;> by_cases hy : y = 17 <;> simp [hx, hy] at hxy ⊢ <;> omega
    have e1 := hp_inj r₁.1 r₂.1 (hb1 _ hm10).1 (hb1 _ hm10).2 (hb2 _ hm20).1 (hb2 _ hm20).2 h4.1
    have e2 := hp_inj r₁.2.1 r₂.2.1 (hb1 _ hm11).1 (hb1 _ hm11).2 (hb2 _ hm21).1 (hb2 _ hm21).2 h4.2.1
    have e3 := hp_inj r₁.2.2.1 r₂.2.2.1 (hb1 _ hm12).1 (hb1 _ hm12).2 (hb2 _ hm22).1 (hb2 _ hm22).2 h4.2.2.1
    have e4 := hp_inj r₁.2.2.2 r₂.2.2.2 (hb1 _ hm13).1 (hb1 _ hm13).2 (hb2 _ hm23).1 (hb2 _ hm23).2 h4.2.2.2
    have heq : [r₁.1, r₁.2.1, r₁.2.2.1, r₁.2.2.2] = [r₂.1, r₂.2.1, r₂.2.2.1, r₂.2.2.2] := by
      simp only [e1, e2, e3, e4]
    have h1 := hr1.symm.trans (List.Perm.of_eq heq) |>.trans hr2
    simpa [List.map] using h1
  let free : List (Fin 4) := ([0, 1, 2, 3] : List (Fin 4)).filter fun i => nsOf u₁.1 i == 0
  have hfree_nd : free.Nodup := (by decide : ([0, 1, 2, 3] : List (Fin 4)).Nodup).filter _
  have hfree_perm : (free.map (flagTypeOfCode u₁.1)).Perm (free.map (flagTypeOfCode u₂.1)) := by
    have hsplit : ∀ (f : Fin 4 → ℕ) (xs : List (Fin 4)),
        (xs.map f).Perm ((xs.filter fun i => nsOf u₁.1 i == 0).map f ++
          (xs.filter fun i => !(nsOf u₁.1 i == 0)).map f) := fun f xs => by
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hc : (nsOf u₁.1 a == 0) = true
        · simp only [hc, ↓reduceIte, Bool.not_true, List.map_cons, List.cons_append]
          exact List.Perm.cons _ ih
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons]
          exact (List.Perm.cons _ ih).trans List.perm_middle.symm
    have hnonfree_eq :
        (([0, 1, 2, 3] : List (Fin 4)).filter fun i => !(nsOf u₁.1 i == 0)).map (sOf u₁.1) =
        (([0, 1, 2, 3] : List (Fin 4)).filter fun i => !(nsOf u₁.1 i == 0)).map (sOf u₂.1) := by
      refine List.map_congr_left fun i hi => ?_
      have hne0 : nsOf u₁.1 i ≠ 0 := by
        have hm := (List.mem_filter.1 hi).2
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hm
        exact hm
      have hne0' : nsOf u₂.1 i ≠ 0 := by rw [← hns_eq_all i]; exact hne0
      have h1 := (slot_decomp u₁.1 i).1 hne0
      have h2 := (slot_decomp u₂.1 i).1 hne0'
      exact h1.2.trans h2.2.symm
    have hperm_s : (free.map (sOf u₁.1)).Perm (free.map (sOf u₂.1)) := by
      have hp1 := (hsplit (sOf u₁.1) [0, 1, 2, 3]).symm.trans hs_perm |>.trans (hsplit (sOf u₂.1) [0, 1, 2, 3])
      rw [hnonfree_eq] at hp1
      exact (List.perm_append_right_iff _).1 hp1
    have hmap1 : free.map (flagTypeOfCode u₁.1) =
        (free.map (sOf u₁.1)).map (fun s => if s == 17 then none else some (true, s - 1)) := by
      rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have hz : nsOf u₁.1 i = 0 := beq_iff_eq.1 (List.mem_filter.1 hi).2
      exact (slot_decomp u₁.1 i).2 hz
    have hmap2 : free.map (flagTypeOfCode u₂.1) =
        (free.map (sOf u₂.1)).map (fun s => if s == 17 then none else some (true, s - 1)) := by
      rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have hz : nsOf u₂.1 i = 0 := by
        rw [← hns_eq_all i]
        exact beq_iff_eq.1 (List.mem_filter.1 hi).2
      exact (slot_decomp u₂.1 i).2 hz
    rw [hmap1, hmap2]
    exact hperm_s.map _
  obtain ⟨e, he⟩ := perm_subtype_equiv (flagTypeOfCode u₁.1) (flagTypeOfCode u₂.1)
    free free hfree_nd hfree_nd hfree_perm
  let σ : Fin 4 ≃ Fin 4 :=
    { toFun := fun i => if hi : i ∈ free then (e ⟨i, hi⟩).1 else i
      invFun := fun j => if hj : j ∈ free then (e.symm ⟨j, hj⟩).1 else j
      left_inv := fun i => by
        by_cases hi : i ∈ free
        · have hin : (e ⟨i, hi⟩).1 ∈ free := (e ⟨i, hi⟩).2
          simp only [hi, ↓reduceDIte, hin]
          exact congrArg Subtype.val (e.left_inv ⟨i, hi⟩)
        · simp [hi]
      right_inv := fun j => by
        by_cases hj : j ∈ free
        · have hin : (e.symm ⟨j, hj⟩).1 ∈ free := (e.symm ⟨j, hj⟩).2
          simp only [hj, ↓reduceDIte, hin]
          exact congrArg Subtype.val (e.right_inv ⟨j, hj⟩)
        · simp [hj] }
  have hσ_eq : ∀ i, flagTypeOfCode u₂.1 (σ i) = flagTypeOfCode u₁.1 i := fun i => by
    dsimp [σ]
    by_cases hi : i ∈ free
    · simp only [hi, ↓reduceDIte]; exact he ⟨i, hi⟩
    · simp only [hi, ↓reduceDIte]
      have hne0 : nsOf u₁.1 i ≠ 0 := fun hz =>
        hi (List.mem_filter.2 ⟨by fin_cases i <;> simp, beq_iff_eq.2 hz⟩)
      have hne0' : nsOf u₂.1 i ≠ 0 := by rw [← hns_eq_all i]; exact hne0
      have h1 := (slot_decomp u₁.1 i).1 hne0
      have h2 := (slot_decomp u₂.1 i).1 hne0'
      have hns' : (if 1 ≤ digitAt u₁.1 i.1 && digitAt u₁.1 i.1 ≤ 16 then digitAt u₁.1 i.1 else 0) =
          (if 1 ≤ digitAt u₂.1 i.1 && digitAt u₂.1 i.1 ≤ 16 then digitAt u₂.1 i.1 else 0) :=
        hns_eq_all i
      rw [h1.1, h2.1, hns']
  have hσ_ns : ∀ i c, flagTypeOfCode u₁.1 i = some (false, c) → σ i = i := fun i c hc => by
    have hni : i ∉ free := fun hi => by
      have hz : nsOf u₁.1 i = 0 := beq_iff_eq.1 (List.mem_filter.1 hi).2
      have h2 := (slot_decomp u₁.1 i).2 hz
      rw [hc] at h2
      split_ifs at h2 <;> cases h2
    dsimp [σ]
    simp [hni]
  have hσ_sing : ∀ i c z, flagTypeOfCode u₁.1 i = some (true, c) →
      (starContextOfTypeC C).col z = c → adj (C.h (σ i)) z := fun i c z hc hcol => by
    have h2 : flagTypeOfCode u₂.1 (σ i) = some (true, c) := (hσ_eq i).trans hc
    have hd := decDigit_some_true' h2
    have hlt25 := digitAt_lt_25 u₂.1 (σ i).1
    have hbit : ((c >>> (σ i).1) &&& 1) = 1 := by
      rw [hd.2]; exact smask_bit_self (σ i).2 (show digitAt u₂.1 (σ i).1 - 17 < 8 by omega)
    rw [starContext_col_eq] at hcol
    rw [← C.col_bit_iff z (σ i), hcol]
    rw [Nat.and_one_is_mod] at hbit
    exact hbit
  have hσ_sing_inv : ∀ i c z, flagTypeOfCode u₁.1 i = some (true, c) →
      (starContextOfTypeC C).col z = c → adj (C.h i) z := fun i c z hc hcol => by
    have hd := decDigit_some_true' hc
    have hlt25 := digitAt_lt_25 u₁.1 i.1
    have hbit : ((c >>> i.1) &&& 1) = 1 := by
      rw [hd.2]; exact smask_bit_self i.2 (show digitAt u₁.1 i.1 - 17 < 8 by omega)
    rw [starContext_col_eq] at hcol
    rw [← C.col_bit_iff z i, hcol]
    rw [Nat.and_one_is_mod] at hbit
    exact hbit
  exact singleton_relabel_card_eq (starContextOfTypeC C).col (fun i x => adj (C.h i) x)
    (flagTypeOfCode u₁.1) (flagTypeOfCode u₂.1) σ hσ_eq hσ_ns hσ_sing hσ_sing_inv

noncomputable def Xgrp_flagC (C : Heads.TypeC adj) (g : ℕ) : ℕ :=
  if h : ∃ u : Fin 390625, groupCode u.1 = g then X_flagC C (Classical.choose h) else 0

theorem flagC_hX_grp (C : Heads.TypeC adj) (u : Fin 390625) :
    X_flagC C u = Xgrp_flagC C (groupCode u.1) := by
  unfold Xgrp_flagC
  have h : ∃ v : Fin 390625, groupCode v.1 = groupCode u.1 := ⟨u, rfl⟩
  rw [dif_pos h]
  exact flagC_group_card_eq C (Classical.choose_spec h).symm

theorem flagC_hX_empty (C : Heads.TypeC adj) :
    0 < Xgrp_flagC C 0 := by
  have h0 : groupCode (0 : Fin 390625).1 = 0 := by decide
  rw [← h0, ← flagC_hX_grp C 0]
  let R0 : LRecC C := LabelledRecord.empty adj (starContextOfTypeC C).K 4 (fun i x => adj (C.h i) x)
  have hcode : codeOfRecord C R0 = 0 := by
    apply Fin.ext
    have hs : ∀ i : Fin 4, slotDigit C R0 i = 0 := fun i => by
      simp [slotDigit, R0, LabelledRecord.empty]
    simp only [codeOfRecord, hs 0, hs 1, hs 2, hs 3]
    rfl
  unfold X_flagC
  exact Finset.card_pos.2 ⟨R0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcode⟩⟩

/-! ### Path/Record bijection and inequality (5) -/

private noncomputable def eAtR (C : Heads.TypeC adj) (R : LRecC C) (j : ℕ) : ℕ :=
  if hj : j < 4 then
    if h : ∃ p, R.slot ⟨j, hj⟩ = some p then
      let p := Classical.choose h
      C.col (p.getLast (R.valid ⟨j, hj⟩ p (Classical.choose_spec h)).1.1) + 1
    else 0
  else 0

private theorem endAt_codeOfRecord (C : Heads.TypeC adj) (R : LRecC C) {j : ℕ} (hj : j < 4) :
    endAt (codeOfRecord C R).1 j = eAtR C R j := by
  unfold endAt eAtR
  have hj_eq : digitAt (codeOfRecord C R).1 j = slotDigit C R ⟨j, hj⟩ :=
    digitAt_codeOfRecord C R ⟨j, hj⟩
  rw [dif_pos hj, hj_eq]
  by_cases hex : ∃ p, R.slot ⟨j, hj⟩ = some p
  · obtain ⟨p, hp⟩ := hex
    rw [decDigit_slotDigit_some C R ⟨j, hj⟩ hp, dif_pos ⟨p, hp⟩]
    have hp_eq : Classical.choose (⟨p, hp⟩ : ∃ p', R.slot ⟨j, hj⟩ = some p') = p :=
      Option.some.inj ((Classical.choose_spec (⟨p, hp⟩ : ∃ p', R.slot ⟨j, hj⟩ = some p')).symm.trans hp)
    dsimp only
    rw [starContext_col_eq]
    congr 2; simp [hp_eq]
  · have hnone : R.slot ⟨j, hj⟩ = none :=
      Option.eq_none_iff_forall_ne_some.2 fun p hp => hex ⟨p, hp⟩
    rw [decDigit_slotDigit_none C R ⟨j, hj⟩ hnone, dif_neg hex]
    try rfl

private theorem eAtR_eq_zero_iff (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4) :
    eAtR C R i.1 = 0 ↔ R.slot i = none := by
  unfold eAtR
  rw [dif_pos i.2]
  constructor
  · intro h0
    by_contra hne
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
    have hex : ∃ p', R.slot i = some p' := ⟨p, hp⟩
    rw [dif_pos hex] at h0
    exact Nat.succ_ne_zero _ h0
  · intro hnone
    have hex : ¬ ∃ p, R.slot i = some p := fun ⟨p, hp⟩ => by rw [hnone] at hp; cases hp
    rw [dif_neg hex]

private noncomputable def findHeadIdx (C : Heads.TypeC adj) (x : Fin n) : Option ℕ :=
  ([0, 1, 2, 3] : List (Fin 4)).findSome? fun i => if C.h i = x then some i.1 else none

private theorem findHeadIdx_head (C : Heads.TypeC adj) (i : Fin 4) :
    findHeadIdx C (C.h i) = some i.1 := by
  fin_cases i
  · simp [findHeadIdx]
  · simp [findHeadIdx, C.h.injective.eq_iff]
  · simp [findHeadIdx, C.h.injective.eq_iff]
  · simp [findHeadIdx, C.h.injective.eq_iff]

private theorem findHeadIdx_none_of_not_mem_K (C : Heads.TypeC adj) {x : Fin n}
    (hx : x ∉ (starContextOfTypeC C).K) : findHeadIdx C x = none := by
  unfold findHeadIdx
  have hne : ∀ i : Fin 4, C.h i ≠ x := fun i he =>
    hx (he ▸ (starContextOfTypeC C).head_mem_K i)
  simp [hne]

private noncomputable def expandSeq (C : Heads.TypeC adj) (R : LRecC C) (seq : List ℕ) :
    List (Fin n) :=
  seq.flatMap fun j => if hj : j < 4 then C.h ⟨j, hj⟩ :: (R.slot ⟨j, hj⟩).getD [] else []

private theorem expandSeq_filterMap_findHeadIdx (C : Heads.TypeC adj) (R : LRecC C) :
    ∀ (seq : List ℕ), (∀ j ∈ seq, j < 4) →
      (expandSeq C R seq).filterMap (findHeadIdx C) = seq
  | [], _ => rfl
  | j :: js, hj => by
    have hj_lt := hj j List.mem_cons_self
    have ih := expandSeq_filterMap_findHeadIdx C R js fun k hk => hj k (List.mem_cons_of_mem _ hk)
    unfold expandSeq
    rw [List.flatMap_cons, dif_pos hj_lt, List.cons_append, List.filterMap_cons,
      findHeadIdx_head C ⟨j, hj_lt⟩, List.filterMap_append]
    have hnone : ((R.slot ⟨j, hj_lt⟩).getD []).filterMap (findHeadIdx C) = [] := by
      cases hs : R.slot ⟨j, hj_lt⟩ with
      | none => rfl
      | some p =>
        rw [Option.getD_some, List.filterMap_eq_nil_iff]
        intro x hx
        exact findHeadIdx_none_of_not_mem_K C ((R.valid ⟨j, hj_lt⟩ p hs).1.2.2.2 x hx)
    rw [hnone, List.nil_append]
    exact congrArg (j :: ·) ih

private noncomputable def blockAfter (K : Finset (Fin n)) : List (Fin n) → Fin n → Option (List (Fin n))
  | [], _ => none
  | x :: xs, v =>
    if x = v then
      let p := (splitORun K xs).1
      if p.isEmpty then none else some p
    else blockAfter K xs v

private theorem blockAfter_append_not_mem (K : Finset (Fin n)) (v : Fin n) :
    ∀ (o rest : List (Fin n)), v ∉ o →
      blockAfter K (o ++ rest) v = blockAfter K rest v
  | [], rest, _ => rfl
  | y :: ys, rest, hy => by
    have hne : y ≠ v := fun h => hy (h ▸ List.mem_cons_self)
    simp only [List.cons_append, blockAfter, hne, ↓reduceIte]
    exact blockAfter_append_not_mem K v ys rest fun h => hy (List.mem_cons_of_mem _ h)

private theorem not_mem_expandSeq (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4) :
    ∀ (seq : List ℕ), i.1 ∉ seq → C.h i ∉ expandSeq C R seq
  | [], _ => by simp [expandSeq]
  | j :: js, hi => by
    simp only [List.mem_cons, not_or] at hi
    unfold expandSeq
    rw [List.flatMap_cons]
    by_cases hj : j < 4
    · rw [dif_pos hj, List.cons_append, List.mem_cons, not_or]
      refine ⟨fun he => hi.1 (Fin.val_eq_of_eq (C.h.injective he)), ?_⟩
      cases hs : R.slot ⟨j, hj⟩ with
      | none => exact not_mem_expandSeq C R i js hi.2
      | some p =>
        rw [Option.getD_some, List.mem_append, not_or]
        exact ⟨fun hm => (R.valid ⟨j, hj⟩ p hs).1.2.2.2 (C.h i) hm
          ((starContextOfTypeC C).head_mem_K i), not_mem_expandSeq C R i js hi.2⟩
    · rw [dif_neg hj, List.nil_append]
      exact not_mem_expandSeq C R i js hi.2

private theorem blockAfter_eq_none_of_not_mem (K : Finset (Fin n)) (v : Fin n) :
    ∀ (l : List (Fin n)), v ∉ l → blockAfter K l v = none
  | [], _ => rfl
  | x :: xs, hv => by
    have hne : x ≠ v := fun h => hv (h ▸ List.mem_cons_self)
    simp only [blockAfter, hne, ↓reduceIte]
    exact blockAfter_eq_none_of_not_mem K v xs fun h => hv (List.mem_cons_of_mem _ h)

private theorem blockAfter_expandSeq (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4) :
    ∀ (seq : List ℕ), seq.Nodup → (∀ j ∈ seq, j < 4) →
      (R.slot i ≠ none → i.1 ∈ seq) →
      blockAfter (starContextOfTypeC C).K (expandSeq C R seq) (C.h i) = R.slot i
  | [], _, _, hcov => by
    by_cases hnone : R.slot i = none
    · rw [hnone]; rfl
    · exact absurd (hcov hnone) (by simp)
  | j :: js, hnd, hjlt, hcov => by
    have hj_lt := hjlt j List.mem_cons_self
    have hnd_cons := List.nodup_cons.1 hnd
    have hexp_j : expandSeq C R (j :: js) =
        C.h ⟨j, hj_lt⟩ :: ((R.slot ⟨j, hj_lt⟩).getD [] ++ expandSeq C R js) := by
      simp [expandSeq, hj_lt]
    rw [hexp_j]
    by_cases hji : j = i.1
    · have hjf : i = ⟨j, hj_lt⟩ := Fin.ext hji.symm
      rw [hjf] at *
      simp only [blockAfter, ↓reduceIte]
      have hhead_rest : ∀ z ∈ (expandSeq C R js).head?, z ∈ (starContextOfTypeC C).K := by
        intro z hz
        cases js with
        | nil => simp [expandSeq] at hz
        | cons k ks =>
          have hk_lt := hjlt k (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [expandSeq, List.flatMap_cons, dif_pos hk_lt, List.cons_append,
            List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz
          exact (starContextOfTypeC C).head_mem_K ⟨k, hk_lt⟩
      cases hs : R.slot ⟨j, hj_lt⟩ with
      | none =>
        rw [Option.getD_none, List.nil_append]
        have hsp : (splitORun (starContextOfTypeC C).K (expandSeq C R js)).1 = [] := by
          cases hrest : expandSeq C R js with
          | nil => rfl
          | cons y ys =>
            have hyK : y ∈ (starContextOfTypeC C).K := hhead_rest y (by rw [hrest]; rfl)
            simp [splitORun, hyK]
        simp [hsp]
      | some p =>
        rw [Option.getD_some]
        have hp_valid := (R.valid ⟨j, hj_lt⟩ p hs).1
        have hsp := splitORun_eq_of_append (starContextOfTypeC C).K p (expandSeq C R js)
          hp_valid.2.2.2 hhead_rest
        rw [hsp]
        have hp_ne : p.isEmpty = false := by
          cases hp_eq : p with
          | nil => exact absurd hp_eq hp_valid.1
          | cons _ _ => rfl
        simp [hp_ne]
    · have hne : C.h ⟨j, hj_lt⟩ ≠ C.h i := fun h => hji (Fin.val_eq_of_eq (C.h.injective h))
      simp only [blockAfter, hne, ↓reduceIte]
      have hnot_in : C.h i ∉ (R.slot ⟨j, hj_lt⟩).getD [] := by
        cases hs : R.slot ⟨j, hj_lt⟩ with
        | none => simp
        | some p =>
          rw [Option.getD_some]
          exact fun hm => (R.valid ⟨j, hj_lt⟩ p hs).1.2.2.2 (C.h i) hm
            ((starContextOfTypeC C).head_mem_K i)
      rw [blockAfter_append_not_mem _ _ _ _ hnot_in]
      refine blockAfter_expandSeq C R i js hnd_cons.2
        (fun k hk => hjlt k (List.mem_cons_of_mem _ hk)) (fun hsome => ?_)
      rcases List.mem_cons.1 (hcov hsome) with heq | hm
      · exact absurd heq.symm hji
      · exact hm

private theorem expandSeq_props (C : Heads.TypeC adj) (R : LRecC C) :
    ∀ (seq : List ℕ), seq.Nodup → (∀ j ∈ seq, j < 4) →
      (expandSeq C R seq).Nodup ∧
      (∀ x ∈ expandSeq C R seq, x ≠ C.v) := by
  intro seq hnd hjlt
  refine ⟨?_, ?_⟩
  · induction seq with
    | nil => simp [expandSeq]
    | cons a as ih =>
      have ha_lt := hjlt a List.mem_cons_self
      have hnd_a := List.nodup_cons.1 hnd
      have ih' := ih hnd_a.2 (fun k hk => hjlt k (List.mem_cons_of_mem _ hk))
      unfold expandSeq
      rw [List.flatMap_cons, dif_pos ha_lt]
      refine List.nodup_cons.2 ⟨?_, ?_⟩
      · cases hsa : R.slot ⟨a, ha_lt⟩ with
        | none =>
          change C.h ⟨a, ha_lt⟩ ∉ [] ++ expandSeq C R as
          rw [List.nil_append]
          exact not_mem_expandSeq C R ⟨a, ha_lt⟩ as hnd_a.1
        | some p =>
          rw [Option.getD_some]
          change C.h ⟨a, ha_lt⟩ ∉ p ++ expandSeq C R as
          rw [List.mem_append, not_or]
          exact ⟨fun hm => (R.valid ⟨a, ha_lt⟩ p hsa).1.2.2.2 (C.h ⟨a, ha_lt⟩) hm
            ((starContextOfTypeC C).head_mem_K ⟨a, ha_lt⟩),
            not_mem_expandSeq C R ⟨a, ha_lt⟩ as hnd_a.1⟩
      · cases hsa : R.slot ⟨a, ha_lt⟩ with
        | none => exact ih'
        | some p =>
          rw [Option.getD_some]
          refine List.nodup_append.2 ⟨(R.valid ⟨a, ha_lt⟩ p hsa).1.2.1, ih', fun x hxp y hy => ?_⟩
          rintro rfl
          have hxK : x ∉ (starContextOfTypeC C).K := (R.valid ⟨a, ha_lt⟩ p hsa).1.2.2.2 x hxp
          have hmem_other : ∃ b ∈ as, ∃ hb : b < 4, ∃ q, R.slot ⟨b, hb⟩ = some q ∧ x ∈ q := by
            clear hnd hnd_a ih ih'
            induction as with
            | nil => simp at hy
            | cons b bs ihb =>
              have hb_lt := hjlt b (List.mem_cons_of_mem _ List.mem_cons_self)
              have hsub_hjlt : ∀ c ∈ a :: bs, c < 4 := fun c hc => by
                rcases List.mem_cons.1 hc with rfl | hcb
                · exact ha_lt
                · exact hjlt c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hcb))
              rw [List.flatMap_cons, dif_pos hb_lt, List.cons_append, List.mem_cons] at hy
              rcases hy with rfl | hxrest
              · exact absurd ((starContextOfTypeC C).head_mem_K ⟨b, hb_lt⟩) hxK
              · cases hsb : R.slot ⟨b, hb_lt⟩ with
                | none =>
                  rw [hsb, Option.getD_none, List.nil_append] at hxrest
                  obtain ⟨c, hcin, hc, q, hsq, hxq⟩ := ihb hsub_hjlt hxrest
                  exact ⟨c, List.mem_cons_of_mem _ hcin, hc, q, hsq, hxq⟩
                | some q =>
                  rw [hsb, Option.getD_some, List.mem_append] at hxrest
                  rcases hxrest with hxq | hxrest'
                  · exact ⟨b, List.mem_cons_self, hb_lt, q, hsb, hxq⟩
                  · obtain ⟨c, hcin, hc, q', hsq, hxq⟩ := ihb hsub_hjlt hxrest'
                    exact ⟨c, List.mem_cons_of_mem _ hcin, hc, q', hsq, hxq⟩
          obtain ⟨b, hb_in, hb_lt, q, hsq, hxq⟩ := hmem_other
          have hne_ab : (⟨a, ha_lt⟩ : Fin 4) ≠ ⟨b, hb_lt⟩ := fun h => by
            have he : a = b := Fin.val_eq_of_eq h
            subst he; exact hnd_a.1 hb_in
          exact R.disjoint ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ p q hne_ab hsa hsq hxp hxq
  · intro x hx
    unfold expandSeq at hx
    rw [List.mem_flatMap] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have hj_lt := hjlt j hj
    rw [dif_pos hj_lt, List.mem_cons] at hxj
    rcases hxj with rfl | hxrest
    · exact C.hv ⟨j, hj_lt⟩
    · cases hsj : R.slot ⟨j, hj_lt⟩ with
      | none => simp [hsj] at hxrest
      | some p =>
        rw [hsj, Option.getD_some] at hxrest
        intro hxv
        subst hxv
        exact (R.valid ⟨j, hj_lt⟩ p hsj).1.2.2.2 C.v hxrest (starContextOfTypeC C).v_mem_K

private theorem isChain_subAdj_of_adj (C : Heads.TypeC adj) :
    ∀ (l : List (Fin n)), l.IsChain adj → (∀ x ∈ l, x ≠ C.v) →
      l.IsChain (M2.subAdj adj C.v)
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: rest, hch, hnv => by
    have hcons := List.isChain_cons_cons.1 hch
    exact List.isChain_cons_cons.2 ⟨⟨hnv a List.mem_cons_self,
      hnv b (List.mem_cons_of_mem _ List.mem_cons_self), hcons.1⟩,
      isChain_subAdj_of_adj C (b :: rest) hcons.2 fun x hx => hnv x (List.mem_cons_of_mem _ hx)⟩

private theorem checkPairs_isChain_subAdj (C : Heads.TypeC adj) (R : LRecC C) :
    ∀ (seq : List ℕ), (∀ j ∈ seq, j < 4) →
      seqValid.checkPairs (eAtR C R) seq = true →
      (expandSeq C R seq).IsChain (M2.subAdj adj C.v)
  | [], _, _ => by simp [expandSeq]
  | [a], ha, _ => by
    have ha_lt := ha a List.mem_cons_self
    simp only [expandSeq, List.flatMap_cons, dif_pos ha_lt, List.flatMap_nil, List.append_nil]
    cases hsa : R.slot ⟨a, ha_lt⟩ with
    | none => simp [List.isChain_singleton]
    | some p =>
      rw [Option.getD_some]
      obtain ⟨hpv, x, hx_head, hadj⟩ := R.valid ⟨a, ha_lt⟩ p hsa
      have hne_v : ∀ y ∈ C.h ⟨a, ha_lt⟩ :: p, y ≠ C.v := fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hyp
        · exact C.hv ⟨a, ha_lt⟩
        · intro he; subst he; exact hpv.2.2.2 C.v hyp (starContextOfTypeC C).v_mem_K
      have hch_adj : (C.h ⟨a, ha_lt⟩ :: p).IsChain adj := by
        cases p with
        | nil => exact absurd rfl hpv.1
        | cons u us =>
          simp only [List.head?_cons, Option.some.injEq] at hx_head
          subst hx_head
          exact List.isChain_cons_cons.2 ⟨hadj, hpv.2.2.1⟩
      exact isChain_subAdj_of_adj C (C.h ⟨a, ha_lt⟩ :: p) hch_adj hne_v
  | a :: b :: rest, hjlt, hcp => by
    have ha_lt := hjlt a List.mem_cons_self
    have hb_lt := hjlt b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hcp' := hcp
    dsimp [seqValid.checkPairs] at hcp'
    have hok : (if eAtR C R a != 0 then (((eAtR C R a - 1) >>> b) &&& 1) == 0 else hasEdgeC a b) = true := by
      by_cases hc : (if eAtR C R a != 0 then (((eAtR C R a - 1) >>> b) &&& 1) == 0 else hasEdgeC a b) = true
      · exact hc
      · rw [if_neg hc] at hcp'; cases hcp'
    have hcp_rest : seqValid.checkPairs (eAtR C R) (b :: rest) = true := by
      rw [if_pos hok] at hcp'; exact hcp'
    have ih := checkPairs_isChain_subAdj C R (b :: rest)
      (fun k hk => hjlt k (List.mem_cons_of_mem _ hk)) hcp_rest
    have hrest_head : (expandSeq C R (b :: rest)).head? = some (C.h ⟨b, hb_lt⟩) := by
      simp [expandSeq, hb_lt]
    rw [show expandSeq C R (a :: b :: rest) =
      (C.h ⟨a, ha_lt⟩ :: (R.slot ⟨a, ha_lt⟩).getD []) ++ expandSeq C R (b :: rest) by
      simp [expandSeq, ha_lt]]
    refine List.isChain_append.2 ⟨?_, ih, ?_⟩
    · cases hsa : R.slot ⟨a, ha_lt⟩ with
      | none => simp [List.isChain_singleton]
      | some p =>
        rw [Option.getD_some]
        obtain ⟨hpv, x, hx_head, hadj⟩ := R.valid ⟨a, ha_lt⟩ p hsa
        have hne_v : ∀ y ∈ C.h ⟨a, ha_lt⟩ :: p, y ≠ C.v := fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hyp
          · exact C.hv ⟨a, ha_lt⟩
          · intro he; subst he; exact hpv.2.2.2 C.v hyp (starContextOfTypeC C).v_mem_K
        have hch_adj : (C.h ⟨a, ha_lt⟩ :: p).IsChain adj := by
          cases p with
          | nil => exact absurd rfl hpv.1
          | cons u us =>
            simp only [List.head?_cons, Option.some.injEq] at hx_head
            subst hx_head
            exact List.isChain_cons_cons.2 ⟨hadj, hpv.2.2.1⟩
        exact isChain_subAdj_of_adj C (C.h ⟨a, ha_lt⟩ :: p) hch_adj hne_v
    · intro x hx y hy
      rw [hrest_head, Option.mem_def, Option.some.injEq] at hy
      subst hy
      cases hsa : R.slot ⟨a, ha_lt⟩ with
      | none =>
        have he0 : (eAtR C R a != 0) = false := by
          simp [eAtR, ha_lt, hsa]
        simp only [he0, Bool.false_eq_true, ↓reduceIte] at hok
        have heC : Heads.edgeC ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ = true :=
          (hasEdgeC_iff_edgeC ⟨a, ha_lt⟩ ⟨b, hb_lt⟩).1 hok
        rw [hsa, Option.getD_none, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact ⟨C.hv ⟨a, ha_lt⟩, C.hv ⟨b, hb_lt⟩, (C.induced ⟨a, ha_lt⟩ ⟨b, hb_lt⟩).2 heC⟩
      | some p =>
        have hne0 : (eAtR C R a != 0) = true := by
          apply bne_iff_ne.2
          simp [eAtR, ha_lt, hsa]
        simp only [hne0, ↓reduceIte, beq_iff_eq] at hok
        have hv := R.valid ⟨a, ha_lt⟩ p hsa
        cases hp_eq : p with
        | nil => exact absurd hp_eq hv.1.1
        | cons u us =>
          have hx' : x = p.getLast hv.1.1 := by
            rw [hsa, Option.getD_some, hp_eq, List.getLast?_cons_cons,
              ← hp_eq, List.getLast?_eq_some_getLast hv.1.1, Option.mem_def, Option.some.injEq] at hx
            exact hx.symm
          subst hx'
          set z := p.getLast hv.1.1
          have hzK : z ∉ (starContextOfTypeC C).K := hv.1.2.2.2 z (List.getLast_mem hv.1.1)
          have hne_z : z ≠ C.h ⟨b, hb_lt⟩ := fun e => hzK (e ▸ (starContextOfTypeC C).head_mem_K ⟨b, hb_lt⟩)
          have hne_zv : z ≠ C.v := fun e => hzK (e ▸ (starContextOfTypeC C).v_mem_K)
          have hbit0 : ((C.col z >>> b) &&& 1) = 0 := by
            have heAt : eAtR C R a - 1 = C.col z := by simp [eAtR, ha_lt, hsa, z]
            rwa [← heAt]
          have hnot_adj : ¬ adj (C.h ⟨b, hb_lt⟩) z := fun h => by
            have hmod := (C.col_bit_iff z ⟨b, hb_lt⟩).2 h
            change (C.col z >>> b) % 2 = 1 at hmod
            rw [Nat.and_one_is_mod] at hbit0
            omega
          exact ⟨hne_zv, C.hv ⟨b, hb_lt⟩, (C.tour z (C.h ⟨b, hb_lt⟩) hne_z).2 hnot_adj⟩

private theorem isChain_expandSeq_imp_checkPairs (C : Heads.TypeC adj) (R : LRecC C) :
    ∀ (seq : List ℕ), (∀ j ∈ seq, j < 4) →
      (expandSeq C R seq).IsChain adj →
      seqValid.checkPairs (eAtR C R) seq = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, hjlt, hch => by
    have ha_lt := hjlt a List.mem_cons_self
    have hb_lt := hjlt b (List.mem_cons_of_mem _ List.mem_cons_self)
    have happ : expandSeq C R (a :: b :: rest) =
        (C.h ⟨a, ha_lt⟩ :: (R.slot ⟨a, ha_lt⟩).getD []) ++ expandSeq C R (b :: rest) := by
      simp [expandSeq, ha_lt]
    rw [happ] at hch
    have hsplit := List.isChain_append.1 hch
    have ih := isChain_expandSeq_imp_checkPairs C R (b :: rest)
      (fun k hk => hjlt k (List.mem_cons_of_mem _ hk)) hsplit.2.1
    dsimp [seqValid.checkPairs]
    have hrest_head : (expandSeq C R (b :: rest)).head? = some (C.h ⟨b, hb_lt⟩) := by
      simp [expandSeq, hb_lt]
    have hok : (if eAtR C R a != 0 then (((eAtR C R a - 1) >>> b) &&& 1) == 0 else hasEdgeC a b) = true := by
      cases hsa : R.slot ⟨a, ha_lt⟩ with
      | none =>
        have he0 : (eAtR C R a != 0) = false := by simp [eAtR, ha_lt, hsa]
        simp only [he0, Bool.false_eq_true, ↓reduceIte]
        have hadj : adj (C.h ⟨a, ha_lt⟩) (C.h ⟨b, hb_lt⟩) := by
          apply hsplit.2.2 (C.h ⟨a, ha_lt⟩) _ (C.h ⟨b, hb_lt⟩) hrest_head
          simp [hsa]
        exact (hasEdgeC_iff_edgeC ⟨a, ha_lt⟩ ⟨b, hb_lt⟩).2 ((C.induced ⟨a, ha_lt⟩ ⟨b, hb_lt⟩).1 hadj)
      | some p =>
        have hene : (eAtR C R a != 0) = true := bne_iff_ne.2 (by simp [eAtR, ha_lt, hsa])
        simp only [hene, ↓reduceIte, beq_iff_eq]
        have hv := R.valid ⟨a, ha_lt⟩ p hsa
        set z := p.getLast hv.1.1
        have hlast_z : (C.h ⟨a, ha_lt⟩ :: (R.slot ⟨a, ha_lt⟩).getD []).getLast? = some z := by
          cases hp_eq : p with
          | nil => exact absurd hp_eq hv.1.1
          | cons u us =>
            rw [hsa, Option.getD_some, hp_eq, List.getLast?_cons_cons,
              ← hp_eq, List.getLast?_eq_some_getLast hv.1.1]
        have hadj : adj z (C.h ⟨b, hb_lt⟩) := hsplit.2.2 z hlast_z (C.h ⟨b, hb_lt⟩) hrest_head
        have hzK : z ∉ (starContextOfTypeC C).K := hv.1.2.2.2 z (List.getLast_mem hv.1.1)
        have hne_z : z ≠ C.h ⟨b, hb_lt⟩ := fun e => hzK (e ▸ (starContextOfTypeC C).head_mem_K ⟨b, hb_lt⟩)
        have hnot_adj : ¬ adj (C.h ⟨b, hb_lt⟩) z := (C.tour z (C.h ⟨b, hb_lt⟩) hne_z).1 hadj
        have hmod : (C.col z >>> b) % 2 = 0 := by
          by_contra h1
          have hc := C.col_bit_iff z ⟨b, hb_lt⟩
          have hm1 : (C.col z >>> b) % 2 = 1 := by omega
          exact hnot_adj (hc.1 hm1)
        have heAt : eAtR C R a - 1 = C.col z := by simp [eAtR, ha_lt, hsa, z]
        rw [heAt, Nat.and_one_is_mod]
        exact hmod
    rw [if_pos hok]
    exact ih

private theorem blockAfter_mem_sublist (K : Finset (Fin n)) :
    ∀ (l : List (Fin n)) (v : Fin n) (p : List (Fin n)),
      blockAfter K l v = some p →
      ∃ pref rest, l = pref ++ v :: p ++ rest ∧
        (∀ x ∈ p, x ∉ K) ∧ (∀ w ∈ rest.head?, w ∈ K) := by
  intro l v p hbl
  induction l with
  | nil => simp [blockAfter] at hbl
  | cons x xs ih =>
    simp only [blockAfter] at hbl
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte] at hbl
      cases hemp : (splitORun K xs).1.isEmpty with
      | true => simp [hemp] at hbl
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbl
        subst hbl
        refine ⟨[], (splitORun K xs).2, ?_, splitORun_fst_not_mem K xs, splitORun_snd_head K xs⟩
        simp [splitORun_append]
    · simp only [hxv, ↓reduceIte] at hbl
      obtain ⟨pref, rest, hl, hp1, hp2⟩ := ih hbl
      exact ⟨x :: pref, rest, by rw [hl]; rfl, hp1, hp2⟩

private theorem blockAfter_isExterior (adj : Fin n → Fin n → Prop) (K : Finset (Fin n)) :
    ∀ (l : List (Fin n)) (v : Fin n) (p : List (Fin n)),
      l.Nodup → l.IsChain adj →
      blockAfter K l v = some p →
      IsExteriorPath adj K p ∧ ∃ z, p.head? = some z ∧ adj v z
  | [], v, p, _, _, hbl => by simp [blockAfter] at hbl
  | x :: xs, v, p, hnd, hch, hbl => by
    simp only [blockAfter] at hbl
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte] at hbl
      cases hemp : (splitORun K xs).1.isEmpty with
      | true => simp [hemp] at hbl
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbl
        subst hbl
        have hp_ne : (splitORun K xs).1 ≠ [] := by
          intro h0; rw [h0] at hemp; simp at hemp
        have hnd' := (nodup_splitORun K xs (List.nodup_cons.1 hnd).2).1
        have happ := splitORun_append K xs
        have hxs_ch := hch.of_cons
        rw [← happ] at hxs_ch
        have hp_ch := hxs_ch.left_of_append
        have hp_notK := splitORun_fst_not_mem K xs
        refine ⟨⟨hp_ne, hnd', hp_ch, hp_notK⟩, ?_⟩
        cases hf : (splitORun K xs).1 with
        | nil => exact absurd hf hp_ne
        | cons z zs =>
          rw [hf, List.cons_append] at happ
          rw [← happ] at hch
          exact ⟨z, rfl, (List.isChain_cons_cons.1 hch).1⟩
    · simp only [hxv, ↓reduceIte] at hbl
      exact blockAfter_isExterior adj K xs v p (List.nodup_cons.1 hnd).2 hch.of_cons hbl

private theorem blockAfter_disjoint (K : Finset (Fin n)) :
    ∀ (l : List (Fin n)) (v₁ v₂ : Fin n) (p₁ p₂ : List (Fin n)),
      l.Nodup → v₁ ≠ v₂ → v₁ ∈ K → v₂ ∈ K →
      blockAfter K l v₁ = some p₁ → blockAfter K l v₂ = some p₂ → List.Disjoint p₁ p₂
  | [], _, _, _, _, _, _, _, _, h1, _ => by simp [blockAfter] at h1
  | x :: xs, v₁, v₂, p₁, p₂, hnd, hne, hv1K, hv2K, h1, h2 => by
    have hnd_xs := (List.nodup_cons.1 hnd).2
    simp only [blockAfter] at h1 h2
    by_cases hx1 : x = v₁
    · subst hx1
      have hx2 : x ≠ v₂ := hne
      simp only [↓reduceIte, hx2] at h1 h2
      cases hemp : (splitORun K xs).1.isEmpty with
      | true => simp [hemp] at h1
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1
        subst h1
        have happ := splitORun_append K xs
        have hdisj := (nodup_splitORun K xs hnd_xs).2.2
        have hv2_notin : v₂ ∉ (splitORun K xs).1 := fun hm =>
          splitORun_fst_not_mem K xs v₂ hm hv2K
        rw [← happ, blockAfter_append_not_mem K v₂ _ _ hv2_notin] at h2
        obtain ⟨pref, rest, hrest, _, _⟩ := blockAfter_mem_sublist K (splitORun K xs).2 v₂ p₂ h2
        intro a ha1 ha2
        have ha_snd : a ∈ (splitORun K xs).2 := by
          rw [hrest]; simp [ha2]
        exact hdisj ha1 ha_snd
    · by_cases hx2 : x = v₂
      · subst hx2
        simp only [hx1, ↓reduceIte] at h1 h2
        cases hemp : (splitORun K xs).1.isEmpty with
        | true => simp [hemp] at h2
        | false =>
          simp only [hemp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2
          subst h2
          have happ := splitORun_append K xs
          have hdisj := (nodup_splitORun K xs hnd_xs).2.2
          have hv1_notin : v₁ ∉ (splitORun K xs).1 := fun hm =>
            splitORun_fst_not_mem K xs v₁ hm hv1K
          rw [← happ, blockAfter_append_not_mem K v₁ _ _ hv1_notin] at h1
          obtain ⟨pref, rest, hrest, _, _⟩ := blockAfter_mem_sublist K (splitORun K xs).2 v₁ p₁ h1
          intro a ha1 ha2
          have ha_snd : a ∈ (splitORun K xs).2 := by
            rw [hrest]; simp [ha1]
          exact hdisj ha2 ha_snd
      · simp only [hx1, hx2, ↓reduceIte] at h1 h2
        exact blockAfter_disjoint K xs v₁ v₂ p₁ p₂ hnd_xs hne hv1K hv2K h1 h2

private theorem findHeadIdx_mem_of_mem_K (C : Heads.TypeC adj) {v : Fin n}
    (hvK : v ∈ (starContextOfTypeC C).K) (hnv : v ≠ C.v) :
    ∃ i : Fin 4, C.h i = v := by
  rcases ((starContextOfTypeC C).mem_K_iff v).1 hvK with rfl | ⟨i, rfl⟩
  · exact absurd rfl hnv
  · exact ⟨i, rfl⟩

private theorem findHeadIdx_eq_some_iff (C : Heads.TypeC adj) (v : Fin n) (j : ℕ) :
    findHeadIdx C v = some j ↔ ∃ hj : j < 4, C.h ⟨j, hj⟩ = v := by
  unfold findHeadIdx
  constructor
  · intro h
    by_cases h0 : C.h 0 = v
    · simp [h0] at h; subst h; exact ⟨by decide, h0⟩
    · by_cases h1 : C.h 1 = v
      · simp [h0, h1] at h; subst h; exact ⟨by decide, h1⟩
      · by_cases h2 : C.h 2 = v
        · simp [h0, h1, h2] at h; subst h; exact ⟨by decide, h2⟩
        · by_cases h3 : C.h 3 = v
          · simp [h0, h1, h2, h3] at h; subst h; exact ⟨by decide, h3⟩
          · simp [h0, h1, h2, h3] at h
  · rintro ⟨hj, rfl⟩
    exact findHeadIdx_head C ⟨j, hj⟩

private theorem filterMap_findHeadIdx_nodup (C : Heads.TypeC adj) :
    ∀ (l : List (Fin n)), l.Nodup → (l.filterMap (findHeadIdx C)).Nodup
  | [], _ => by simp
  | x :: xs, hnd => by
    have hnd' := List.nodup_cons.1 hnd
    have ih := filterMap_findHeadIdx_nodup C xs hnd'.2
    rw [List.filterMap_cons]
    cases hf : findHeadIdx C x with
    | none => exact ih
    | some j =>
      refine List.nodup_cons.2 ⟨?_, ih⟩
      intro hm
      rw [List.mem_filterMap] at hm
      obtain ⟨y, hy_xs, hyf⟩ := hm
      obtain ⟨hj, rfl⟩ := (findHeadIdx_eq_some_iff C x j).1 hf
      obtain ⟨_, heq⟩ := (findHeadIdx_eq_some_iff C y j).1 hyf
      exact hnd'.1 (heq ▸ hy_xs)

private theorem blockAfter_mem_imp_mem_K (C : Heads.TypeC adj) (l : List (Fin n))
    (i : Fin 4) {p : List (Fin n)} (hbl : blockAfter (starContextOfTypeC C).K l (C.h i) = some p) :
    C.h i ∈ l := by
  obtain ⟨pref, rest, hl, _⟩ := blockAfter_mem_sublist (starContextOfTypeC C).K l (C.h i) p hbl
  rw [hl]; simp

private def expandSeqSlots (C : Heads.TypeC adj) (slots : Fin 4 → Option (List (Fin n)))
    (seq : List ℕ) : List (Fin n) :=
  seq.flatMap fun j => if hj : j < 4 then C.h ⟨j, hj⟩ :: (slots ⟨j, hj⟩).getD [] else []

private theorem blockAfter_expandSlots_eq (C : Heads.TypeC adj)
    (slots : Fin 4 → Option (List (Fin n))) :
    ∀ (m : ℕ) (l : List (Fin n)), l.length ≤ m →
      l ≠ [] → l.Nodup → (∀ x ∈ l, x ≠ C.v) →
      (∀ w ∈ l.head?, w ∈ (starContextOfTypeC C).K) →
      (∀ w ∈ l.getLast?, w ∈ (starContextOfTypeC C).K) →
      (∀ i : Fin 4, C.h i ∈ l → slots i = blockAfter (starContextOfTypeC C).K l (C.h i)) →
      expandSeqSlots C slots (l.filterMap (findHeadIdx C)) = l
  | 0, l, hlen, hne, _, _, _, _, _ => by
    have := List.length_pos_of_ne_nil hne; omega
  | m + 1, l, hlen, hne, hnd, hnv, hh, hl, hR => by
    rcases l with _ | ⟨x, xs⟩
    · exact absurd rfl hne
    have hxK := hh x rfl
    obtain ⟨a, ha⟩ := findHeadIdx_mem_of_mem_K C hxK (hnv x List.mem_cons_self)
    subst ha
    have hnd' := List.nodup_cons.1 hnd
    have happ := splitORun_append (starContextOfTypeC C).K xs
    rcases hsp : splitORun (starContextOfTypeC C).K xs with ⟨o, rest⟩
    have ho_eq : o = (splitORun (starContextOfTypeC C).K xs).1 := congrArg Prod.fst hsp.symm
    have hrest_eq : rest = (splitORun (starContextOfTypeC C).K xs).2 := congrArg Prod.snd hsp.symm
    rw [← ho_eq, ← hrest_eq] at happ
    have hRa : slots a = if o.isEmpty then none else some o := by
      rw [hR a List.mem_cons_self]; simp [blockAfter, ho_eq]
    have hblock_a : C.h a :: (slots a).getD [] = C.h a :: o := by
      rw [hRa]
      cases ho : o.isEmpty with
      | true =>
        have h0 : o = [] := List.isEmpty_iff.1 ho
        simp [h0]
      | false => simp
    rw [List.filterMap_cons, findHeadIdx_head C a, expandSeqSlots, List.flatMap_cons,
      dif_pos a.2, show (⟨a.1, a.2⟩ : Fin 4) = a from rfl, hblock_a]
    cases rest with
    | nil =>
      rw [List.append_nil] at happ
      have ho_nil : o = [] := by
        cases ho : o with
        | nil => rfl
        | cons u us =>
          have hlast_in : u :: us = xs := by rw [← ho, ← happ]
          have hlast_out : ∀ w ∈ (C.h a :: xs).getLast?, w ∉ (starContextOfTypeC C).K := by
            rw [← hlast_in, List.getLast?_cons_cons]
            intro w hw
            have hwu : w ∈ u :: us := List.mem_of_getLast? hw
            rw [← ho] at hwu
            exact splitORun_fst_not_mem (starContextOfTypeC C).K xs w (ho_eq ▸ hwu)
          have hget : ∃ w, (C.h a :: xs).getLast? = some w :=
            ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
          obtain ⟨w, hw⟩ := hget
          exact absurd (hl w hw) (hlast_out w hw)
      have hfm : xs.filterMap (findHeadIdx C) = [] := by
        rw [← happ, ho_nil, List.filterMap_nil]
      rw [ho_nil] at happ
      rw [hfm, ho_nil]
      simp [expandSeqSlots, happ]
    | cons y ys =>
      have hyK : y ∈ (starContextOfTypeC C).K := by
        have hsnd := splitORun_snd_head (starContextOfTypeC C).K xs y
        exact hsnd (by rw [← hrest_eq]; rfl)
      have hrest_sub : ∀ z ∈ y :: ys, z ∈ xs := fun z hz => by
        rw [← happ]; exact List.mem_append_right _ hz
      have hrest_nd : (y :: ys).Nodup := by
        have hnd2 := (nodup_splitORun (starContextOfTypeC C).K xs hnd'.2).2.1
        rwa [← hrest_eq] at hnd2
      have hrest_nv : ∀ z ∈ y :: ys, z ≠ C.v := fun z hz =>
        hnv z (List.mem_cons_of_mem _ (hrest_sub z hz))
      have hrest_hh : ∀ w ∈ (y :: ys).head?, w ∈ (starContextOfTypeC C).K := fun w hw => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        subst hw; exact hyK
      have hrest_hl : ∀ w ∈ (y :: ys).getLast?, w ∈ (starContextOfTypeC C).K := by
        intro w hw
        have hxs_ne : xs ≠ [] := fun h0 => by
          rw [h0] at happ; simp at happ
        rw [List.getLast?_cons_of_ne_nil hxs_ne] at hl
        rw [← happ, List.getLast?_append_of_ne_nil o (List.cons_ne_nil _ _)] at hl
        exact hl w hw
      have hfm_eq : xs.filterMap (findHeadIdx C) = (y :: ys).filterMap (findHeadIdx C) := by
        rw [← happ, List.filterMap_append]
        have hnone : o.filterMap (findHeadIdx C) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro z hz
          exact findHeadIdx_none_of_not_mem_K C (splitORun_fst_not_mem _ _ z (ho_eq ▸ hz))
        rw [hnone, List.nil_append]
      have hlen_rest : (y :: ys).length ≤ m := by
        have hle := splitORun_snd_length_le (starContextOfTypeC C).K xs
        rw [← hrest_eq] at hle
        simp only [List.length_cons] at hlen hle ⊢
        omega
      have hR' : ∀ i : Fin 4, C.h i ∈ y :: ys →
          slots i = blockAfter (starContextOfTypeC C).K (y :: ys) (C.h i) := fun i hi => by
        have hi_xs : C.h i ∈ xs := hrest_sub (C.h i) hi
        have hne_ai : C.h a ≠ C.h i := fun h => hnd'.1 (h ▸ hi_xs)
        rw [hR i (List.mem_cons_of_mem _ hi_xs), blockAfter, if_neg hne_ai]
        have hnotin_o : C.h i ∉ o := fun h =>
          splitORun_fst_not_mem (starContextOfTypeC C).K xs (C.h i) (ho_eq ▸ h)
            ((starContextOfTypeC C).head_mem_K i)
        rw [← happ, blockAfter_append_not_mem _ _ _ _ hnotin_o]
      have ih := blockAfter_expandSlots_eq C slots m (y :: ys) hlen_rest (List.cons_ne_nil _ _)
        hrest_nd hrest_nv hrest_hh hrest_hl hR'
      rw [hfm_eq]
      change (C.h a :: o) ++ expandSeqSlots C slots ((y :: ys).filterMap (findHeadIdx C)) = C.h a :: xs
      rw [ih, List.cons_append, happ]

private theorem allPerms4_toFinset_sum_coef (C : Heads.TypeC adj) (R : LRecC C) (h : ℕ) :
    starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
      (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) h =
      ∑ s ∈ allPerms4.toFinset, seqStep (eAtR C R) h 0 s := by
  unfold starCoefSpec
  rw [foldl_seqStep_eq_sum, Int.zero_add, ← List.sum_toFinset _ allPerms4_nodup]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := mem_allPerms4_props (List.mem_toFinset.1 hs)
  have heq : ∀ x ∈ s,
      eAt4 (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) x = eAtR C R x := by
    intro x hx
    have hx4 := hs'.2.2 x hx
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
      exact endAt_codeOfRecord C R (by decide)
  have h0_3 : ∀ j < 4,
      eAt4 (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) j = eAtR C R j := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      exact endAt_codeOfRecord C R (by decide)
  have hval : seqValid (eAt4 (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
      (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3)) s = seqValid (eAtR C R) s := by
    unfold seqValid
    have hcov : ((!((eAt4 (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 0) != 0) || s.contains 0) &&
        (!((eAt4 (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 1) != 0) || s.contains 1) &&
        (!((eAt4 (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 2) != 0) || s.contains 2) &&
        (!((eAt4 (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 3) != 0) || s.contains 3)) =
        ((!(eAtR C R 0 != 0) || s.contains 0) && (!(eAtR C R 1 != 0) || s.contains 1) &&
        (!(eAtR C R 2 != 0) || s.contains 2) && (!(eAtR C R 3 != 0) || s.contains 3)) := by
      rw [h0_3 0 (by decide), h0_3 1 (by decide), h0_3 2 (by decide), h0_3 3 (by decide)]
    have hcp : ∀ t, (∀ x ∈ t, x < 4) →
        seqValid.checkPairs (eAt4 (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
          (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3)) t =
        seqValid.checkPairs (eAtR C R) t := by
      intro t ht
      induction t with
      | nil => rfl
      | cons a rest ih =>
        cases rest with
        | nil => rfl
        | cons b bs =>
          have ih' := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
          dsimp [seqValid.checkPairs]
          rw [h0_3 a (ht a List.mem_cons_self), ih']
    dsimp only [seqValid]
    rw [hcov, hcp s hs'.2.2]
  have hlst : s.getLastD 0 < 4 := by
    cases hst : s.reverse with
    | nil => have : s = [] := List.reverse_eq_nil_iff.1 hst; exact absurd this hs'.2.1
    | cons x xs =>
      have hx : x ∈ s := List.mem_reverse.1 (by rw [hst]; exact List.mem_cons_self)
      have hget : s.getLastD 0 = x := by
        cases s with
        | nil => exact absurd rfl hs'.2.1
        | cons y ys =>
          have : (y :: ys).getLastD 0 = (y :: ys).getLast (List.cons_ne_nil _ _) := by
            simp [List.getLastD]
          rw [this]
          have hr : (y :: ys).getLast (List.cons_ne_nil _ _) = (y :: ys).reverse.head (by simp) :=
            List.getLast_eq_head_reverse _
          rw [hr]; simp [hst]
      rw [hget]; exact hs'.2.2 x hx
  unfold seqStep
  dsimp only
  rw [hval, h0_3 (s.getLastD 0) hlst]

private noncomputable def posCondC (C : Heads.TypeC adj) (R : LRecC C) (h : ℕ) (s : List ℕ) : Bool :=
  seqValid (eAtR C R) s && (eAtR C R (s.getLastD 0) != 0) && (s.headD 0 == h)

private noncomputable def negCondC (C : Heads.TypeC adj) (R : LRecC C) (h : ℕ) (s : List ℕ) : Bool :=
  seqValid (eAtR C R) s && !(eAtR C R (s.getLastD 0) != 0) && decide (s.length ≥ 2) &&
    (s.getLastD 0 == h)

private theorem list_getLastD_eq_getLast? (l : List ℕ) (d : ℕ) :
    l.getLastD d = l.getLast?.getD d := by
  cases l with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil => simp [List.getLastD]
    | cons b bs =>
      simp only [List.getLastD, List.getLast?_cons_cons,
        List.getLast?_eq_some_getLast (List.cons_ne_nil b bs), Option.getD_some,
        List.getLast_cons (List.cons_ne_nil b bs)]

private theorem seqStep_eq_pos_sub_neg (C : Heads.TypeC adj) (R : LRecC C) (h : ℕ) (s : List ℕ) :
    seqStep (eAtR C R) h 0 s =
      (if posCondC C R h s then (1 : ℤ) else 0) - (if negCondC C R h s then (1 : ℤ) else 0) := by
  unfold seqStep posCondC negCondC
  by_cases hv : seqValid (eAtR C R) s = true
  · by_cases ho : (eAtR C R (s.getLastD 0) != 0) = true
    · by_cases hh : s.headD 0 = h <;> simp_all [beq_iff_eq, decide_eq_true_eq]
    · by_cases hl : 2 ≤ s.length <;> by_cases hlst : s.getLastD 0 = h <;>
        simp_all [beq_iff_eq, decide_eq_true_eq] <;> split_ifs <;> omega
  · simp [hv]

private theorem isChain_subAdj_ne_v {n : ℕ} {adj : Fin n → Fin n → Prop} {v : Fin n} :
    ∀ (l : List (Fin n)), l.IsChain (M2.subAdj adj v) →
      (∀ w ∈ l.head?, w ≠ v) → ∀ x ∈ l, x ≠ v
  | [], _, _, _, hx => by cases hx
  | [a], _, hh, x, hx => by
    simp only [List.mem_singleton] at hx
    rw [hx]
    exact hh a rfl
  | a :: b :: bs, hch, _, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx_tail
    · exact (List.isChain_cons_cons.1 hch).1.1
    · exact isChain_subAdj_ne_v (b :: bs) (List.isChain_cons_cons.1 hch).2
        (fun w hw => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact (List.isChain_cons_cons.1 hch).1.2.1)
        x hx_tail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem flagC_head_coef_le_gain (C : Heads.TypeC adj) (h : Fin 3) :
    (∑ R : LRecC C, starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
      (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) h.1) ≤
      starGainInt adj C.v (C.h ⟨h.1, by omega⟩) := by
  let S := starContextOfTypeC C
  let hf : Fin 4 := ⟨h.1, by omega⟩
  change _ ≤ starGainInt adj S.v (S.heads hf)
  rw [starGainInt_formula_four adj C.irr C.tour S hf]
  have hsum_coef :
      (∑ R : LRecC C, starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) h.1) =
        (((Finset.univ ×ˢ allPerms4.toFinset).filter fun rs : LRecC C × List ℕ =>
            posCondC C rs.1 h.1 rs.2 = true).card : ℤ) -
        (((Finset.univ ×ˢ allPerms4.toFinset).filter fun rs : LRecC C × List ℕ =>
            negCondC C rs.1 h.1 rs.2 = true).card : ℤ) := by
    have h1 : ∀ R : LRecC C, starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) h.1 =
        (∑ s ∈ allPerms4.toFinset, if posCondC C R h.1 s then (1 : ℤ) else 0) -
        (∑ s ∈ allPerms4.toFinset, if negCondC C R h.1 s then (1 : ℤ) else 0) := fun R => by
      rw [allPerms4_toFinset_sum_coef]
      simp_rw [seqStep_eq_pos_sub_neg, Finset.sum_sub_distrib]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_product']
    simp [Finset.sum_ite, Finset.filter_filter]
  rw [hsum_coef]
  let OutVert := {x : Fin n // x ∉ S.K}
  haveI : ∀ x : OutVert, Finite {l : List (Fin n) // l ∈ pathSet (M2.subAdj adj S.v) (S.heads hf) x.1} :=
    fun x => (pathSet_finite (M2.subAdj adj S.v) (S.heads hf) x.1).to_subtype
  letI : ∀ x : OutVert, Fintype {l : List (Fin n) // l ∈ pathSet (M2.subAdj adj S.v) (S.heads hf) x.1} :=
    fun x => Fintype.ofFinite _
  let PosPath := Σ x : OutVert, {l : List (Fin n) // l ∈ pathSet (M2.subAdj adj S.v) (S.heads hf) x.1}
  let posSet := (Finset.univ ×ˢ allPerms4.toFinset).filter fun rs : LRecC C × List ℕ =>
    posCondC C rs.1 h.1 rs.2 = true
  have hpos_le : posSet.card ≤
      ∑ x ∈ Finset.univ.filter (fun x => x ∉ S.K),
        pathCount (M2.subAdj adj S.v) (S.heads hf) x := by
    have hcard_target : Fintype.card PosPath =
        ∑ x ∈ Finset.univ.filter (fun x => x ∉ S.K),
          pathCount (M2.subAdj adj S.v) (S.heads hf) x := by
      rw [Fintype.card_sigma]
      have hbij : ∑ x : OutVert, Fintype.card {l : List (Fin n) // l ∈ pathSet (M2.subAdj adj S.v) (S.heads hf) x.1} =
          ∑ x ∈ Finset.univ.filter (fun x => x ∉ S.K),
            pathCount (M2.subAdj adj S.v) (S.heads hf) x := by
        rw [← Finset.sum_coe_sort (Finset.univ.filter fun x => x ∉ S.K)]
        refine Fintype.sum_equiv
          ⟨fun x => ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩⟩,
           fun y => ⟨y.1, (Finset.mem_filter.1 y.2).2⟩, fun _ => rfl, fun _ => rfl⟩
          _ _ fun x => by simp [pathCount, Set.ncard_def, Nat.card_eq_fintype_card]
      exact hbij
    rw [← hcard_target, ← Fintype.card_coe posSet]
    have hex : ∀ rs : posSet, ∃ p : PosPath, p.2.1 = expandSeq C rs.1.1 rs.1.2 := by
      rintro ⟨⟨R, seq⟩, hrs⟩
      simp only [posSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        List.mem_toFinset, true_and, posCondC, Bool.and_eq_true, beq_iff_eq] at hrs
      rcases hrs with ⟨hs_mem, ⟨⟨hval, hne_last⟩, hhd⟩⟩
      have hsp := mem_allPerms4_props hs_mem
      have hval' := hval
      unfold seqValid at hval
      simp only [Bool.and_eq_true] at hval
      have hepr := expandSeq_props C R seq hsp.1 hsp.2.2
      have hch := checkPairs_isChain_subAdj C R seq hsp.2.2 hval.2
      have hhd_eq : (expandSeq C R seq).head? = some (C.h hf) := by
        cases hseq : seq with
        | nil => exact absurd hseq hsp.2.1
        | cons a as =>
          rw [hseq] at hhd
          simp only [List.headD_cons] at hhd
          have ha_lt := hsp.2.2 a (by rw [hseq]; exact List.mem_cons_self)
          have hfin : (⟨a, ha_lt⟩ : Fin 4) = hf := Fin.ext hhd
          simpa [expandSeq, hseq, ha_lt] using congrArg (fun k => some (C.h k)) hfin
      have hlast_idx : seq.getLastD 0 < 4 := by
        cases hs_eq : seq.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.1 hs_eq) hsp.2.1
        | cons x xs =>
          have hx : x ∈ seq := List.mem_reverse.1 (by rw [hs_eq]; exact List.mem_cons_self)
          cases seq with
          | nil => exact absurd rfl hsp.2.1
          | cons y ys =>
            have hg : (y :: ys).getLastD 0 = (y :: ys).getLast (List.cons_ne_nil _ _) := by
              simp [List.getLastD, List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)]
            rw [hg, List.getLast_eq_head_reverse]
            simp [hs_eq]; exact hsp.2.2 x (by rw [← List.mem_reverse, hs_eq]; exact List.mem_cons_self)
      let lstf : Fin 4 := ⟨seq.getLastD 0, hlast_idx⟩
      have hsl_some : R.slot lstf ≠ none := by
        intro h0
        have := (eAtR_eq_zero_iff C R lstf).2 h0
        simp [lstf] at this
        simp [this] at hne_last
      obtain ⟨p_lst, hp_lst⟩ := Option.ne_none_iff_exists'.1 hsl_some
      have hp_ne := (R.valid lstf p_lst hp_lst).1.1
      let z := p_lst.getLast hp_ne
      have hzK : z ∉ S.K := (R.valid lstf p_lst hp_lst).1.2.2.2 z (List.getLast_mem hp_ne)
      have hlast_eq : (expandSeq C R seq).getLast? = some z := by
        obtain ⟨pref, hpref⟩ : ∃ pref, seq = pref ++ [lstf.1] := by
          cases seq with
          | nil => exact absurd rfl hsp.2.1
          | cons a as =>
            refine ⟨(a :: as).dropLast, ?_⟩
            have hget : (a :: as).getLast (List.cons_ne_nil a as) = lstf.1 := by
              change _ = (a :: as).getLastD 0
              simp [List.getLastD, List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]
            rw [← hget]
            exact (List.dropLast_concat_getLast (List.cons_ne_nil a as)).symm
        rw [hpref, expandSeq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, dif_pos lstf.2, show (⟨lstf.1, lstf.2⟩ : Fin 4) = lstf from rfl,
          hp_lst, Option.getD_some, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        cases hp_eq : p_lst with
        | nil => exact absurd hp_eq hp_ne
        | cons u us =>
          rw [List.getLast?_cons_cons, ← hp_eq, List.getLast?_eq_some_getLast hp_ne]
      exact ⟨⟨⟨z, hzK⟩, ⟨expandSeq C R seq, ⟨hepr.1, hch, hhd_eq, hlast_eq⟩⟩⟩, rfl⟩
    let f : posSet → PosPath := fun rs => (hex rs).choose
    have hf_inj : Function.Injective f := by
      intro ⟨⟨R₁, s₁⟩, h₁⟩ ⟨⟨R₂, s₂⟩, h₂⟩ heq
      have hexp_eq : expandSeq C R₁ s₁ = expandSeq C R₂ s₂ := by
        have h1 := (hex ⟨⟨R₁, s₁⟩, h₁⟩).choose_spec
        have h2 := (hex ⟨⟨R₂, s₂⟩, h₂⟩).choose_spec
        exact h1.symm.trans ((congrArg (fun x : PosPath => x.2.1) heq).trans h2)
      simp only [posSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        List.mem_toFinset, true_and, posCondC, Bool.and_eq_true] at h₁ h₂
      have hs1_p := mem_allPerms4_props h₁.1
      have hs2_p := mem_allPerms4_props h₂.1
      have hs_eq : s₁ = s₂ := by
        rw [← expandSeq_filterMap_findHeadIdx C R₁ s₁ hs1_p.2.2,
          ← expandSeq_filterMap_findHeadIdx C R₂ s₂ hs2_p.2.2, hexp_eq]
      subst hs_eq
      have hcov_fn : ∀ (R : LRecC C), seqValid (eAtR C R) s₁ = true →
          ∀ i : Fin 4, R.slot i ≠ none → i.1 ∈ s₁ := fun R hval i hne => by
        unfold seqValid at hval
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_true_eq] at hval
        have hocc : (eAtR C R i.1 != 0) = true := bne_iff_ne.2 (fun hz => hne ((eAtR_eq_zero_iff C R i).1 hz))
        fin_cases i
        · exact hval.1.1.1.1.resolve_left (by simp [hocc])
        · exact hval.1.1.1.2.resolve_left (by simp [hocc])
        · exact hval.1.1.2.resolve_left (by simp [hocc])
        · exact hval.1.2.resolve_left (by simp [hocc])
      have hR_eq : R₁ = R₂ := labelledRecord_ext (funext fun i => by
        rw [← blockAfter_expandSeq C R₁ i s₁ hs1_p.1 hs1_p.2.2 (hcov_fn R₁ h₁.2.1.1 i),
          ← blockAfter_expandSeq C R₂ i s₁ hs1_p.1 hs1_p.2.2 (hcov_fn R₂ h₂.2.1.1 i), hexp_eq])
      subst hR_eq; rfl
    exact Fintype.card_le_of_injective f hf_inj
  let OtherHead := {j : Fin 4 // j ≠ hf}
  haveI : ∀ j : OtherHead, Finite {l : List (Fin n) // l ∈ pathSet (M2.subAdj adj S.v) (S.heads j.1) (S.heads hf)} :=
    fun j => (pathSet_finite (M2.subAdj adj S.v) (S.heads j.1) (S.heads hf)).to_subtype
  letI : ∀ j : OtherHead, Fintype {l : List (Fin n) // l ∈ pathSet (M2.subAdj adj S.v) (S.heads j.1) (S.heads hf)} :=
    fun j => Fintype.ofFinite _
  let NegPath := Σ j : OtherHead, {l : List (Fin n) // l ∈ pathSet (M2.subAdj adj S.v) (S.heads j.1) (S.heads hf)}
  let negSet := (Finset.univ ×ˢ allPerms4.toFinset).filter fun rs : LRecC C × List ℕ =>
    negCondC C rs.1 h.1 rs.2 = true
  have hneg_ge : (∑ j ∈ Finset.univ.filter (fun j => j ≠ hf),
      pathCount (M2.subAdj adj S.v) (S.heads j) (S.heads hf)) ≤ negSet.card := by
    have hcard_src : Fintype.card NegPath =
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ hf),
          pathCount (M2.subAdj adj S.v) (S.heads j) (S.heads hf) := by
      rw [Fintype.card_sigma, ← Finset.sum_coe_sort (Finset.univ.filter fun j => j ≠ hf)]
      refine Fintype.sum_equiv
        ⟨fun j => ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩⟩,
         fun y => ⟨y.1, (Finset.mem_filter.1 y.2).2⟩, fun _ => rfl, fun _ => rfl⟩
        _ _ fun x => by simp [pathCount, Set.ncard_def, Nat.card_eq_fintype_card]
    rw [← hcard_src, ← Fintype.card_coe negSet]
    let g : NegPath → negSet := fun ⟨⟨j, hjne⟩, ⟨l, hnd, hch, hh, hlast⟩⟩ =>
      let hch_adj : l.IsChain adj := hch.imp fun _ _ hx => hx.2.2
      let hnv : ∀ x ∈ l, x ≠ C.v :=
        isChain_subAdj_ne_v l hch fun w hw => by
          rw [hh, Option.mem_def, Option.some.injEq] at hw; subst hw; exact C.hv j
      let R : LRecC C :=
        { slot := fun i => blockAfter S.K l (C.h i)
          card_le := (Finset.card_filter_le _ _).trans (by simp)
          valid := fun i p hp => blockAfter_isExterior adj S.K l (C.h i) p hnd hch_adj hp
          disjoint := fun i₁ i₂ p₁ p₂ hne hp₁ hp₂ =>
            blockAfter_disjoint S.K l (C.h i₁) (C.h i₂) p₁ p₂ hnd
              (fun e => hne (C.h.injective e)) (S.head_mem_K i₁) (S.head_mem_K i₂) hp₁ hp₂ }
      let seq := l.filterMap (findHeadIdx C)
      have hseq_nd : seq.Nodup := filterMap_findHeadIdx_nodup C l hnd
      have hseq_lt : ∀ x ∈ seq, x < 4 := fun x hx => by
        rw [List.mem_filterMap] at hx
        obtain ⟨y, _, hy⟩ := hx
        exact ((findHeadIdx_eq_some_iff C y x).1 hy).1
      have hseq_ne : seq ≠ [] := by
        obtain ⟨t, ht⟩ : ∃ t, l = C.h j :: t := by
          cases hl : l with
          | nil => rw [hl] at hh; cases hh
          | cons a as =>
            rw [hl] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
            subst hh; exact ⟨as, rfl⟩
        have : j.1 ∈ seq := by
          rw [show seq = (C.h j :: t).filterMap (findHeadIdx C) from
              congrArg (List.filterMap (findHeadIdx C)) ht,
            List.filterMap_cons, findHeadIdx_head C j]
          exact List.mem_cons_self
        intro h0; rw [h0] at this; simp at this
      have hseq_perm : seq ∈ allPerms4 := mem_allPerms4_of_nodup hseq_nd hseq_ne hseq_lt
      have hexp_eq : expandSeq C R seq = l := by
        have hl_ne : l ≠ [] := fun h0 => by rw [h0] at hh; simp at hh
        have hl_hh : ∀ w ∈ l.head?, w ∈ S.K := fun w hw => by
          rw [hh, Option.mem_def, Option.some.injEq] at hw; subst hw; exact S.head_mem_K j
        have hl_last : ∀ w ∈ l.getLast?, w ∈ S.K := fun w hw => by
          rw [hlast, Option.mem_def, Option.some.injEq] at hw; subst hw; exact S.head_mem_K hf
        exact blockAfter_expandSlots_eq C R.slot l.length l (le_refl _) hl_ne hnd hnv
          hl_hh hl_last (fun _ _ => rfl)
      have hcp : seqValid.checkPairs (eAtR C R) seq = true :=
        isChain_expandSeq_imp_checkPairs C R seq hseq_lt (by rw [hexp_eq]; exact hch_adj)
      have hcov : (!((eAtR C R 0) != 0) || seq.contains 0) = true ∧
          (!((eAtR C R 1) != 0) || seq.contains 1) = true ∧
          (!((eAtR C R 2) != 0) || seq.contains 2) = true ∧
          (!((eAtR C R 3) != 0) || seq.contains 3) = true := by
        have hmem_seq : ∀ i : Fin 4, eAtR C R i.1 ≠ 0 → i.1 ∈ seq := fun i hne => by
          have hsl : R.slot i ≠ none := fun h0 => hne ((eAtR_eq_zero_iff C R i).2 h0)
          obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hsl
          have hmem_l : C.h i ∈ l := blockAfter_mem_imp_mem_K C l i hp
          rw [List.mem_filterMap]
          exact ⟨C.h i, hmem_l, findHeadIdx_head C i⟩
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq]
        have hcov_i : ∀ i : Fin 4, ((eAtR C R i.1 != 0) = false) ∨ i.1 ∈ seq := fun i => by
          by_cases he : eAtR C R i.1 = 0
          · exact Or.inl (by simp [he])
          · exact Or.inr (hmem_seq i he)
        exact ⟨hcov_i 0, hcov_i 1, hcov_i 2, hcov_i 3⟩
      have hlast_seq : seq.getLastD 0 = h.1 := by
        obtain ⟨pref, hpref⟩ : ∃ pref, l = pref ++ [C.h hf] := by
          cases l with
          | nil => simp at hh
          | cons a as =>
            refine ⟨(a :: as).dropLast, ?_⟩
            have hget : (a :: as).getLast (List.cons_ne_nil a as) = C.h hf := by
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a as), Option.some.injEq] at hlast
              exact hlast
            rw [← hget]; exact (List.dropLast_concat_getLast (List.cons_ne_nil a as)).symm
        have hlast_s : seq.getLast? = some h.1 := by
          simp only [seq, hpref, List.filterMap_append, List.filterMap_cons,
            findHeadIdx_head C hf, List.filterMap_nil,
            List.getLast?_append_of_ne_nil (pref.filterMap (findHeadIdx C)) (List.cons_ne_nil _ _),
            List.getLast?_singleton]
          rfl
        rw [list_getLastD_eq_getLast?, hlast_s]; rfl
      have hlast_none : R.slot hf = none := by
        obtain ⟨pref, hpref⟩ : ∃ pref, l = pref ++ [C.h hf] := by
          cases l with
          | nil => simp at hh
          | cons a as =>
            refine ⟨(a :: as).dropLast, ?_⟩
            have hget : (a :: as).getLast (List.cons_ne_nil a as) = C.h hf := by
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a as), Option.some.injEq] at hlast
              exact hlast
            rw [← hget]; exact (List.dropLast_concat_getLast (List.cons_ne_nil a as)).symm
        have hnot_in_pref : C.h hf ∉ pref := fun hm => by
          rw [hpref] at hnd
          exact (List.nodup_append.1 hnd).2.2 (C.h hf) hm (C.h hf) List.mem_cons_self rfl
        change blockAfter S.K l (C.h hf) = none
        rw [hpref, blockAfter_append_not_mem _ _ _ _ hnot_in_pref]
        simp [blockAfter, splitORun]
      have hlen_ge2 : seq.length ≥ 2 := by
        have hj_in : j.1 ∈ seq := by
          obtain ⟨t, ht⟩ : ∃ t, l = C.h j :: t := by
            cases hl : l with
            | nil => rw [hl] at hh; cases hh
            | cons a as =>
              rw [hl] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
              subst hh; exact ⟨as, rfl⟩
          rw [show seq = (C.h j :: t).filterMap (findHeadIdx C) from
              congrArg (List.filterMap (findHeadIdx C)) ht,
            List.filterMap_cons, findHeadIdx_head C j]
          exact List.mem_cons_self
        have hh_in : h.1 ∈ seq := by
          have hg : seq.getLastD 0 = seq.getLast hseq_ne := by
            rw [list_getLastD_eq_getLast?, List.getLast?_eq_some_getLast hseq_ne]; rfl
          rw [← hlast_seq, hg]; exact List.getLast_mem hseq_ne
        have hne_jh : j.1 ≠ h.1 := fun e => hjne (Fin.ext e)
        rcases hsq : seq with _ | ⟨a, _ | ⟨b, bs⟩⟩
        · exact absurd hsq hseq_ne
        · rw [hsq] at hj_in hh_in
          simp only [List.mem_singleton] at hj_in hh_in
          exact absurd (hj_in.trans hh_in.symm) hne_jh
        · simp
      have hmem_neg : (R, seq) ∈ negSet := by
        simp only [negSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          List.mem_toFinset, true_and, negCondC, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, beq_iff_eq]
        have hseq_val : seqValid (eAtR C R) seq = true := by
          unfold seqValid
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨⟨hcov.1, hcov.2.1⟩, hcov.2.2.1⟩, hcov.2.2.2⟩, hcp⟩
        refine ⟨hseq_perm, ⟨⟨hseq_val, ?_⟩, hlen_ge2⟩, hlast_seq⟩
        rw [hlast_seq, show h.1 = hf.1 from rfl]; simp [(eAtR_eq_zero_iff C R hf).2 hlast_none]
      ⟨(R, seq), hmem_neg⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨⟨j₁, hj₁⟩, ⟨l₁, hnd₁, hch₁, hh₁, hlast₁⟩⟩
             ⟨⟨j₂, hj₂⟩, ⟨l₂, hnd₂, hch₂, hh₂, hlast₂⟩⟩ heq
      have hpair := congrArg (fun x => (x.1.1, x.1.2)) heq
      have hexp1 : expandSeq C (g ⟨⟨j₁, hj₁⟩, ⟨l₁, hnd₁, hch₁, hh₁, hlast₁⟩⟩).1.1
          (g ⟨⟨j₁, hj₁⟩, ⟨l₁, hnd₁, hch₁, hh₁, hlast₁⟩⟩).1.2 = l₁ := by
        have hnv : ∀ x ∈ l₁, x ≠ C.v :=
          isChain_subAdj_ne_v l₁ hch₁ fun w hw => by
            rw [hh₁, Option.mem_def, Option.some.injEq] at hw; subst hw; exact C.hv j₁
        exact blockAfter_expandSlots_eq C _ l₁.length l₁ (le_refl _) (fun h0 => by rw [h0] at hh₁; simp at hh₁)
          hnd₁ hnv (fun w hw => by rw [hh₁, Option.mem_def, Option.some.injEq] at hw; subst hw; exact S.head_mem_K j₁)
          (fun w hw => by rw [hlast₁, Option.mem_def, Option.some.injEq] at hw; subst hw; exact S.head_mem_K hf)
          (fun _ _ => rfl)
      have hexp2 : expandSeq C (g ⟨⟨j₂, hj₂⟩, ⟨l₂, hnd₂, hch₂, hh₂, hlast₂⟩⟩).1.1
          (g ⟨⟨j₂, hj₂⟩, ⟨l₂, hnd₂, hch₂, hh₂, hlast₂⟩⟩).1.2 = l₂ := by
        have hnv : ∀ x ∈ l₂, x ≠ C.v :=
          isChain_subAdj_ne_v l₂ hch₂ fun w hw => by
            rw [hh₂, Option.mem_def, Option.some.injEq] at hw; subst hw; exact C.hv j₂
        exact blockAfter_expandSlots_eq C _ l₂.length l₂ (le_refl _) (fun h0 => by rw [h0] at hh₂; simp at hh₂)
          hnd₂ hnv (fun w hw => by rw [hh₂, Option.mem_def, Option.some.injEq] at hw; subst hw; exact S.head_mem_K j₂)
          (fun w hw => by rw [hlast₂, Option.mem_def, Option.some.injEq] at hw; subst hw; exact S.head_mem_K hf)
          (fun _ _ => rfl)
      have hl_eq : l₁ = l₂ := by
        rw [← hexp1, ← hexp2, congrArg (fun x => expandSeq C x.1.1 x.1.2) heq]
      subst hl_eq
      have hj_eq : j₁ = j₂ := C.h.injective (Option.some.inj (hh₁.symm.trans hh₂))
      subst hj_eq; rfl
    exact Fintype.card_le_of_injective g hg_inj
  have hpos_z : (posSet.card : ℤ) ≤
      ∑ x ∈ Finset.univ.filter (fun x => x ∉ S.K),
        (pathCount (M2.subAdj adj S.v) (S.heads hf) x : ℤ) := by exact_mod_cast hpos_le
  have hneg_z : (∑ j ∈ Finset.univ.filter (fun j => j ≠ hf),
      (pathCount (M2.subAdj adj S.v) (S.heads j) (S.heads hf) : ℤ)) ≤ (negSet.card : ℤ) := by
    exact_mod_cast hneg_ge
  change (posSet.card : ℤ) - (negSet.card : ℤ) ≤ _
  omega

theorem flagC_h5 (C : Heads.TypeC adj) :
    (∑ u : Fin 390625, (X_flagC C u : ℤ) * rawBaseScore u) ≤
      36 * (starGainInt adj C.v (C.h 0) + starGainInt adj C.v (C.h 1) +
        starGainInt adj C.v (C.h 2)) := by
  have hfib : (∑ u : Fin 390625, (X_flagC C u : ℤ) * rawBaseScore u) =
      ∑ R : LRecC C, rawBaseScore (codeOfRecord C R) := by
    rw [← Finset.sum_fiberwise Finset.univ (codeOfRecord C) (fun R => rawBaseScore (codeOfRecord C R))]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Eq.symm ((Finset.sum_congr rfl fun R hR => by
      rw [show codeOfRecord C R = u from (Finset.mem_filter.1 hR).2]).trans ?_)
    simp [X_flagC]
  rw [hfib]
  simp only [rawBaseScore, starSumSpec]
  have hsum3 : (∑ R : LRecC C, 36 *
      (starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 0 +
       starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 1 +
       starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 2)) =
      36 * ((∑ R : LRecC C, starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 0) +
       (∑ R : LRecC C, starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 1) +
       (∑ R : LRecC C, starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
        (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 2)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsum3]
  have g0 : (∑ R : LRecC C, starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
      (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 0) ≤ starGainInt adj C.v (C.h 0) :=
    flagC_head_coef_le_gain C 0
  have g1 : (∑ R : LRecC C, starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
      (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 1) ≤ starGainInt adj C.v (C.h 1) :=
    flagC_head_coef_le_gain C 1
  have g2 : (∑ R : LRecC C, starCoefSpec (endAt (codeOfRecord C R).1 0) (endAt (codeOfRecord C R).1 1)
      (endAt (codeOfRecord C R).1 2) (endAt (codeOfRecord C R).1 3) 2) ≤ starGainInt adj C.v (C.h 2) :=
    flagC_head_coef_le_gain C 2
  exact Int.mul_le_mul_of_nonneg_left (add_le_add (add_le_add g0 g1) g2) (by decide)

/-! ### Inequality (6) via `double_count_parent_child` -/

private theorem slotDigit_eq_zero_iff (C : Heads.TypeC adj) (R : LRecC C) (i : Fin 4) :
    slotDigit C R i = 0 ↔ R.slot i = none := by
  by_cases h : ∃ p, R.slot i = some p
  · obtain ⟨p, hp⟩ := h
    rw [slotDigit_eq_of_some C R i hp, hp]
    constructor
    · intro h0
      split_ifs at h0 <;> omega
    · intro hnone; cases hnone
  · have hnone : R.slot i = none := Option.eq_none_iff_forall_ne_some.2 fun p hp => h ⟨p, hp⟩
    rw [slotDigit_eq_zero_of_none C R i hnone, hnone]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem splitBefore_fst_head (z : Fin n) :
    ∀ (p : List (Fin n)) {x : Fin n}, p.head? = some x → x ≠ z →
      (M2.splitBefore z p).1.head? = some x
  | [], _, hh, _ => by cases hh
  | a :: as, x, hh, hne => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp [M2.splitBefore, hne]

private theorem splitBefore_fst_ne_nil (z : Fin n) :
    ∀ (p : List (Fin n)), z ∈ p → p.head? ≠ some z → (M2.splitBefore z p).1 ≠ []
  | [], hz, _ => by simp at hz
  | a :: as, _, hh => by
    have hne : a ≠ z := fun h => hh (by simp [h])
    simp [M2.splitBefore, hne]

private theorem splitBefore_snd_head (z : Fin n) :
    ∀ (p : List (Fin n)), z ∈ p → (M2.splitBefore z p).2.head? = some z
  | [], hz => by simp at hz
  | a :: as, hz => by
    simp only [M2.splitBefore]
    by_cases h : a = z
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact splitBefore_snd_head z as ((List.mem_cons.1 hz).resolve_left (Ne.symm h))

private theorem splitBefore_snd_ne_nil (z : Fin n) (p : List (Fin n)) (hz : z ∈ p) :
    (M2.splitBefore z p).2 ≠ [] := fun h0 => by
  have := splitBefore_snd_head z p hz
  rw [h0] at this; simp at this

private theorem splitBefore_getLast (z : Fin n) (p : List (Fin n)) (hz : z ∈ p) (hp : p ≠ []) :
    (M2.splitBefore z p).2.getLast (splitBefore_snd_ne_nil z p hz) = p.getLast hp := by
  have happ := M2.splitBefore_append z p
  have hs := splitBefore_snd_ne_nil z p hz
  have hcongr : ∀ {a b : List (Fin n)} (ha : a ≠ []) (hb : b ≠ []), a = b → a.getLast ha = b.getLast hb :=
    fun ha hb e => by subst e; rfl
  exact (List.getLast_append_of_ne_nil _ hs).symm.trans (hcongr (by rw [happ]; exact hp) hp happ)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem flagC_h6 (C : Heads.TypeC adj)
    (hc0 : 3 ≤ C.outletCount 0) (hc1 : 3 ≤ C.outletCount 1)
    (hc2 : 3 ≤ C.outletCount 2) (hc3 : 4 ≤ C.outletCount 3)

    (t h0 i1 : ℕ) (ht : t < 390625) (hh0 : h0 < 4) (hi1 : i1 < 5)
    (hdig0 : digitAt t h0 = 0)
    (hbd_nz : i1 ≠ 0 → i1 - 1 ≠ h0 ∧
      ∃ m, decDigit (i1 - 1) (digitAt t (i1 - 1)) = some (false, m) ∧
        ((m >>> h0) &&& 1) = 1) :
    (if i1 == 0 then budgetAt t h0 else 1) * X_flagC C ⟨t, ht⟩ ≤
      ∑ w : Fin 390625, flagCInvBound t h0 i1 w.1 * X_flagC C w := by

  let h0f : Fin 4 := ⟨h0, hh0⟩
  let PSet : Finset (LRecC C) := Finset.univ.filter fun R : LRecC C => codeOfRecord C R = ⟨t, ht⟩
  have hP_card : PSet.card = X_flagC C ⟨t, ht⟩ := rfl
  let CSet : Finset (LRecC C) := Finset.univ
  have hX_fib : ∀ w : Fin 390625,
      (CSet.filter fun R : LRecC C => codeOfRecord C R = w).card = X_flagC C w := fun _ => rfl
  suffices hnat : (if i1 == 0 then budgetAt t h0 else 1) * PSet.card ≤
      ∑ w : Fin 390625, flagCInvBound t h0 i1 w.1 *
        (CSet.filter fun R : LRecC C => codeOfRecord C R = w).card by

    exact hnat

  have hslot_h0_none : ∀ R ∈ PSet, R.slot h0f = none := fun R hR => by
    have hcod := Fin.val_eq_of_eq (Finset.mem_filter.1 hR).2
    rw [← slotDigit_eq_zero_iff C R h0f, ← digitAt_codeOfRecord C R h0f, hcod]
    exact hdig0
  by_cases hi0 : i1 = 0
  · subst hi0
    simp only [beq_self_eq_true, ↓reduceIte]
    let MSet : Finset (Fin n) := C.outlets h0f
    let Pairs : LRecC C → Fin n → Prop := fun R z => ∀ j q, R.slot j = some q → q.head? ≠ some z
    let step : LRecC C → Fin n → LRecC C := fun R z =>
      if hp : R.slot h0f = none ∧ z ∈ MSet ∧ Pairs R z then
        if hex : ∃ j q, R.slot j = some q ∧ z ∈ q then
          let ip := Classical.choose hex
          let hspec := Classical.choose_spec hex
          let q := Classical.choose hspec
          let hq : R.slot ip = some q ∧ z ∈ q := Classical.choose_spec hspec
          let sp := M2.splitBefore z q
          { slot := fun k =>
              if k = h0f then some sp.2
              else if k = ip then some sp.1
              else R.slot k
            card_le := by
              have hne_ip : h0f ≠ ip := fun e => by
                rw [← e, hp.1] at hq; cases hq.1
              have hsub : (Finset.univ.filter fun k : Fin 4 =>
                  (if k = h0f then some sp.2 else if k = ip then some sp.1 else R.slot k).isSome) ⊆
                  insert h0f (Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome) := by
                intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hk ⊢
                by_cases kh : k = h0f
                · exact Or.inl kh
                · right
                  by_cases ki : k = ip
                  · subst ki; simp [hq.1]
                  · simp [kh, ki] at hk; exact hk
              have hni : h0f ∉ Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome := by
                simp [hp.1]
              have hle3 : (Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome).card ≤ 3 := by
                have hlt4 : (Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome) ⊆
                    Finset.univ.erase h0f := by
                  intro k hk
                  rw [Finset.mem_filter] at hk
                  refine Finset.mem_erase.2 ⟨fun e => hni (Finset.mem_filter.2 ⟨Finset.mem_univ _, e ▸ hk.2⟩), Finset.mem_univ _⟩
                have hc := Finset.card_le_card hlt4
                rw [Finset.card_erase_of_mem (Finset.mem_univ h0f), Finset.card_fin] at hc
                exact hc
              exact (Finset.card_le_card hsub).trans (by rw [Finset.card_insert_of_notMem hni]; omega)
            valid := fun k r hk => by
              have hne_ip : ip ≠ h0f := fun e => by rw [e, hp.1] at hq; cases hq.1
              have hvalid_ip := R.valid ip q hq.1
              have hsp := splitBefore_valid adj (starContextOfTypeC C).K z hvalid_ip.1 hq.2 (hp.2.2 ip q hq.1)
              by_cases kh : k = h0f
              · subst kh; simp only [↓reduceIte, Option.some.injEq] at hk; subst hk
                have hz_out := (C.mem_outlets_iff h0f z).1 hp.2.1
                exact ⟨hsp.2.1, z, splitBefore_snd_head z q hq.2, hz_out.2⟩
              · by_cases ki : k = ip
                · subst ki; simp only [kh, ↓reduceIte, Option.some.injEq] at hk; subst hk
                  obtain ⟨x, hxh, hadjx⟩ := hvalid_ip.2
                  exact ⟨hsp.1, x, splitBefore_fst_head z q hxh (fun e => hp.2.2 ip q hq.1 (e ▸ hxh)), hadjx⟩
                · simp only [kh, ki, ↓reduceIte] at hk
                  exact R.valid k r hk
            disjoint := fun k₁ k₂ r₁ r₂ hne hk₁ hk₂ => by
              have hvalid_ip := R.valid ip q hq.1
              have hsp := splitBefore_valid adj (starContextOfTypeC C).K z hvalid_ip.1 hq.2 (hp.2.2 ip q hq.1)
              have happ := M2.splitBefore_append z q
              have hmem_orig : ∀ k r,
                  (if k = h0f then some sp.2 else if k = ip then some sp.1 else R.slot k) = some r →
                  (k = h0f ∧ r = sp.2) ∨ (k = ip ∧ r = sp.1) ∨
                    (k ≠ h0f ∧ k ≠ ip ∧ R.slot k = some r) := fun k r hk => by
                by_cases c1 : k = h0f
                · rw [if_pos c1, Option.some.injEq] at hk; exact Or.inl ⟨c1, hk.symm⟩
                · by_cases c2 : k = ip
                  · rw [if_neg c1, if_pos c2, Option.some.injEq] at hk; exact Or.inr (Or.inl ⟨c2, hk.symm⟩)
                  · rw [if_neg c1, if_neg c2] at hk; exact Or.inr (Or.inr ⟨c1, c2, hk⟩)
              rcases hmem_orig k₁ r₁ hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hk1h, hk1i, hk1r⟩ <;>
              rcases hmem_orig k₂ r₂ hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hk2h, hk2i, hk2r⟩
              · exact absurd rfl hne
              · exact hsp.2.2.symm
              · intro x hx1 hx2
                exact R.disjoint ip k₂ q r₂ hk2i.symm hq.1 hk2r
                  (by rw [← happ]; exact List.mem_append_right _ hx1) hx2
              · exact hsp.2.2
              · exact absurd rfl hne
              · intro x hx1 hx2
                exact R.disjoint ip k₂ q r₂ hk2i.symm hq.1 hk2r
                  (by rw [← happ]; exact List.mem_append_left _ hx1) hx2
              · intro x hx1 hx2
                exact R.disjoint k₁ ip r₁ q hk1i hk1r hq.1 hx1
                  (by rw [← happ]; exact List.mem_append_right _ hx2)
              · intro x hx1 hx2
                exact R.disjoint k₁ ip r₁ q hk1i hk1r hq.1 hx1
                  (by rw [← happ]; exact List.mem_append_left _ hx2)
              · exact R.disjoint k₁ k₂ r₁ r₂ hne hk1r hk2r }
        else
          { slot := fun k => if k = h0f then some [z] else R.slot k
            card_le := by
              have hsub : (Finset.univ.filter fun k : Fin 4 =>
                  (if k = h0f then some [z] else R.slot k).isSome) ⊆
                  insert h0f (Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome) := by
                intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hk ⊢
                by_cases kh : k = h0f
                · exact Or.inl kh
                · simp [kh] at hk; exact Or.inr hk
              have hni : h0f ∉ Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome := by
                simp [hp.1]
              have hle3 : (Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome).card ≤ 3 := by
                have hlt4 : (Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome) ⊆
                    Finset.univ.erase h0f := by
                  intro k hk; rw [Finset.mem_filter] at hk
                  refine Finset.mem_erase.2 ⟨fun e => hni (Finset.mem_filter.2 ⟨Finset.mem_univ _, e ▸ hk.2⟩), Finset.mem_univ _⟩
                have hc := Finset.card_le_card hlt4
                rw [Finset.card_erase_of_mem (Finset.mem_univ h0f), Finset.card_fin] at hc; exact hc
              exact (Finset.card_le_card hsub).trans (by rw [Finset.card_insert_of_notMem hni]; omega)
            valid := fun k r hk => by
              by_cases kh : k = h0f
              · subst kh; simp only [↓reduceIte, Option.some.injEq] at hk; subst hk
                have hz_out := (C.mem_outlets_iff h0f z).1 hp.2.1
                have hzK : z ∉ (starContextOfTypeC C).K := by rw [starContext_K_eq]; exact hz_out.1
                exact ⟨⟨List.cons_ne_nil _ _, List.nodup_singleton z, List.isChain_singleton z,
                  fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hzK⟩, z, rfl, hz_out.2⟩
              · simp only [kh, ↓reduceIte] at hk; exact R.valid k r hk
            disjoint := fun k₁ k₂ r₁ r₂ hne hk₁ hk₂ => by
              by_cases c1 : k₁ = h0f <;> by_cases c2 : k₂ = h0f
              · exact absurd (c1.trans c2.symm) hne
              · subst c1; simp only [↓reduceIte, Option.some.injEq] at hk₁; subst hk₁
                simp only [c2, ↓reduceIte] at hk₂
                intro x hx1 hx2
                simp only [List.mem_singleton] at hx1; subst hx1
                exact hex ⟨k₂, r₂, hk₂, hx2⟩
              · subst c2; simp only [↓reduceIte, Option.some.injEq] at hk₂; subst hk₂
                simp only [c1, ↓reduceIte] at hk₁
                intro x hx1 hx2
                simp only [List.mem_singleton] at hx2; subst hx2
                exact hex ⟨k₁, r₁, hk₁, hx1⟩
              · simp only [c1, c2, ↓reduceIte] at hk₁ hk₂
                exact R.disjoint k₁ k₂ r₁ r₂ hne hk₁ hk₂ }
      else R
    refine double_count_parent_child PSet CSet MSet (codeOfRecord C) Finset.univ Pairs step
      (budgetAt t h0) (fun w => flagCInvBound t h0 0 w.1)
      (fun _ _ _ _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro R hR
      have hmin : minReq h0 ≤ MSet.card := by
        dsimp [minReq, MSet, h0f]
        have hh0' : h0 < 4 := hh0
        rcases (by omega : h0 = 0 ∨ h0 = 1 ∨ h0 = 2 ∨ h0 = 3) with h0eq | h0eq | h0eq | h0eq
        · subst h0eq; exact hc0
        · subst h0eq; exact hc1
        · subst h0eq; exact hc2
        · subst h0eq; exact hc3
      let usedList : List ℕ := [0, 1, 2, 3].map fun j =>
        match decDigit j (digitAt t j) with
        | none => 0
        | some (false, _) => 1
        | some (true, m) => if ((m >>> h0) &&& 1) == 1 then 1 else 0
      have hused_eq : [0, 1, 2, 3].foldl (fun acc j =>
          match decDigit j (digitAt t j) with
          | none => acc
          | some (false, _) => acc + 1
          | some (true, m) => if ((m >>> h0) &&& 1) == 1 then acc + 1 else acc) 0 = usedList.sum := by
        have hhom : ∀ (l : List ℕ) (acc : ℕ),
            l.foldl (fun acc j =>
              match decDigit j (digitAt t j) with
              | none => acc
              | some (false, _) => acc + 1
              | some (true, m) => if ((m >>> h0) &&& 1) == 1 then acc + 1 else acc) acc =
            acc + (l.map fun j =>
              match decDigit j (digitAt t j) with
              | none => 0
              | some (false, _) => 1
              | some (true, m) => if ((m >>> h0) &&& 1) == 1 then 1 else 0).sum := by
          intro l
          induction l with
          | nil => intro acc; simp
          | cons a as ih =>
            intro acc
            rw [List.foldl_cons, List.map_cons, List.sum_cons, ih]
            cases hd : decDigit a (digitAt t a) with
            | none => simp
            | some sm =>
              rcases sm with ⟨b, m⟩
              cases b
              · simp [Nat.add_assoc]
              · simp; split_ifs <;> omega
        simpa [usedList] using hhom [0, 1, 2, 3] 0
      have hbad_le : (MSet.filter fun z => ¬ Pairs R z).card ≤ usedList.sum := by
        let bad := MSet.filter fun z => ¬ Pairs R z
        let fBad : Fin 4 → Finset (Fin n) := fun j =>
          match R.slot j with
          | none => ∅
          | some q =>
            match q.head? with
            | none => ∅
            | some x => if x ∈ MSet then {x} else ∅
        have hsub_bad : bad ⊆ Finset.univ.biUnion fBad := by
          intro z hz
          simp only [bad, Finset.mem_filter, Pairs, not_forall, Classical.not_not] at hz
          obtain ⟨hzM, j, q, hjq, hhead⟩ := hz
          refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ?_⟩
          simp [fBad, hjq, hhead, hzM]
        have hcard_j : ∀ j : Fin 4, (fBad j).card ≤
            match decDigit j.1 (digitAt t j.1) with
            | none => 0
            | some (false, _) => 1
            | some (true, m) => if ((m >>> h0) &&& 1) == 1 then 1 else 0 := fun j => by
          have hcod : digitAt t j.1 = slotDigit C R j := by
            rw [show t = (codeOfRecord C R).1 from (congrArg Fin.val (Finset.mem_filter.1 hR).2).symm,
              digitAt_codeOfRecord]
          rw [hcod]
          dsimp [fBad]
          cases h : R.slot j with
          | none =>
            rw [decDigit_slotDigit_none C R j h]
            simp
          | some q =>
            rw [decDigit_slotDigit_some C R j h]
            dsimp only
            have hne_q := (R.valid j q h).1.1
            have hq_cons : ∀ (l : List (Fin n)), l ≠ [] →
                (match l.head? with | none => (∅ : Finset (Fin n)) | some x => if x ∈ MSet then {x} else ∅).card ≤ 1 := by
              intro l hl
              cases l with
              | nil => exact absurd rfl hl
              | cons x xs =>
                simp only [List.head?_cons]
                by_cases hxm : x ∈ MSet <;> simp [hxm]
            have hq_sing : ∀ (l : List (Fin n)) (hl : l ≠ []), l.length = 1 →
                l.head? = some (l.getLast hl) := by
              intro l hl hlen
              rcases l with _ | ⟨a, _ | ⟨b, bs⟩⟩
              · exact absurd rfl hl
              · rfl
              · simp at hlen
            by_cases hlen : q.length = 1
            · have hdecT : decide (q.length = 1) = true := decide_eq_true hlen
              simp only [hdecT, hq_sing q hne_q hlen, starContext_col_eq]
              set z := q.getLast hne_q
              by_cases hzm : z ∈ MSet
              · simp only [hzm, ↓reduceIte, Finset.card_singleton]
                have hz_out := (C.mem_outlets_iff h0f z).1 hzm
                have hbit := (C.col_bit_iff z h0f).2 hz_out.2
                have hbit1 : ((C.col z >>> h0) &&& 1) = 1 := by
                  rw [Nat.and_one_is_mod]; exact hbit
                simp [hbit1]
              · simp [hzm]
            · have hdecF : decide (q.length = 1) = false := decide_eq_false hlen
              simp only [hdecF]
              exact hq_cons q hne_q
        calc bad.card ≤ (Finset.univ.biUnion fBad).card := Finset.card_le_card hsub_bad
          _ ≤ ∑ j : Fin 4, (fBad j).card := Finset.card_biUnion_le
          _ ≤ ∑ j : Fin 4,
              match decDigit j.1 (digitAt t j.1) with
              | none => 0
              | some (false, _) => 1
              | some (true, m) => if ((m >>> h0) &&& 1) == 1 then 1 else 0 :=
            Finset.sum_le_sum fun j _ => hcard_j j
          _ = usedList.sum := by
            rw [Fin.sum_univ_four]
            simp only [usedList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have h0v : (0 : Fin 4).1 = 0 := rfl
            have h1v : (1 : Fin 4).1 = 1 := rfl
            have h2v : (2 : Fin 4).1 = 2 := rfl
            have h3v : (3 : Fin 4).1 = 3 := rfl
            rw [h0v, h1v, h2v, h3v]
            omega
      have hpart : (MSet.filter fun z => Pairs R z).card + (MSet.filter fun z => ¬ Pairs R z).card = MSet.card :=
        Finset.card_filter_add_card_filter_not (fun z => Pairs R z)
      have hbud : budgetAt t h0 = minReq h0 - usedList.sum := by
        unfold budgetAt
        exact congrArg (minReq h0 - ·) hused_eq
      rw [hbud]
      omega
    · intro R' _
      let w := codeOfRecord C R'
      let fib := (PSet ×ˢ MSet).filter fun pz : LRecC C × Fin n => Pairs pz.1 pz.2 ∧ step pz.1 pz.2 = R'
      let fibA := fib.filter fun pz => ¬ ∃ j q, pz.1.slot j = some q ∧ pz.2 ∈ q
      let fibB := fib.filter fun pz => ∃ j q, pz.1.slot j = some q ∧ pz.2 ∈ q
      have hfib_split : fib.card = fibA.card + fibB.card :=
        ((Finset.card_filter_add_card_filter_not (s := fib)
          (fun pz : LRecC C × Fin n => ∃ j q, pz.1.slot j = some q ∧ pz.2 ∈ q)).symm).trans
          (Nat.add_comm _ _)
      rw [hfib_split]
      have hA_le : fibA.card ≤
          (match decDigit h0 (digitAt w.1 h0) with
           | some (true, _) => if setDigit w.1 h0 0 == t then 1 else 0
           | _ => 0) := by
        by_cases hne : fibA.Nonempty
        · obtain ⟨⟨R₀, z₀⟩, hmem₀⟩ := hne
          have hmem' := Finset.mem_filter.1 hmem₀
          have hfib_mem := Finset.mem_filter.1 hmem'.1
          have hR₀ := (Finset.mem_product.1 hfib_mem.1).1
          have hz₀M := (Finset.mem_product.1 hfib_mem.1).2
          have hpairs := hfib_mem.2.1
          have hstep_eq := hfib_mem.2.2
          have hnone_h0 := hslot_h0_none R₀ hR₀
          have hnot_ex := hmem'.2
          have hstep_def : ∀ k, (step R₀ z₀).slot k = if k = h0f then some [z₀] else R₀.slot k :=
            fun k => by
              dsimp only [step]
              rw [dif_pos ⟨hnone_h0, hz₀M, hpairs⟩, dif_neg hnot_ex]
          have hR'_h0 : R'.slot h0f = some [z₀] := by
            rw [← hstep_eq, hstep_def h0f, if_pos rfl]
          have hsub_A : fibA ⊆ {(R₀, z₀)} := by
            rintro ⟨R₁, z₁⟩ hm₁
            have hm₁' := Finset.mem_filter.1 hm₁
            have hf₁ := Finset.mem_filter.1 hm₁'.1
            have hR₁ := (Finset.mem_product.1 hf₁.1).1
            have hz₁M := (Finset.mem_product.1 hf₁.1).2
            have hstep₁ : ∀ k, (step R₁ z₁).slot k =
                if k = h0f then some [z₁] else R₁.slot k := fun k => by
              dsimp only [step]
              rw [dif_pos ⟨hslot_h0_none R₁ hR₁, hz₁M, hf₁.2.1⟩, dif_neg hm₁'.2]
            have hR'1 : R'.slot h0f = some [z₁] := by rw [← hf₁.2.2, hstep₁ h0f, if_pos rfl]
            have hz_eq : z₁ = z₀ := by
              have := hR'1.symm.trans hR'_h0; simpa using this
            have hR_eq : R₁ = R₀ := labelledRecord_ext (funext fun k => by
              by_cases kh : k = h0f
              · subst kh; rw [hslot_h0_none R₁ hR₁, hnone_h0]
              · have hs1 : (step R₁ z₁).slot k = R₁.slot k := by rw [hstep₁ k, if_neg kh]
                have hs0 : (step R₀ z₀).slot k = R₀.slot k := by rw [hstep_def k, if_neg kh]
                rw [← hs1, hf₁.2.2, ← hstep_eq, hs0])
            simp [hz_eq, hR_eq]
          have hcardA : fibA.card ≤ 1 := (Finset.card_le_card hsub_A).trans (by simp)
          have hdec_w : ∃ m, decDigit h0 (digitAt w.1 h0) = some (true, m) := by
            have := digitAt_codeOfRecord C R' h0f
            rw [show w = codeOfRecord C R' from rfl, show h0 = h0f.1 from rfl, this,
              decDigit_slotDigit_some C R' h0f hR'_h0]
            exact ⟨_, rfl⟩
          obtain ⟨m, hm⟩ := hdec_w
          have hset_t : setDigit w.1 h0 0 = t := by
            have hcod0 : codeOfRecord C R₀ = ⟨t, ht⟩ := (Finset.mem_filter.1 hR₀).2
            rw [show t = (codeOfRecord C R₀).1 from (congrArg Fin.val hcod0).symm]
            refine setDigit_eq_of_digits (setDigit_lt w.2 hh0 (by decide)) (codeOfRecord C R₀).2
              fun j hj => ?_
            let jf : Fin 4 := ⟨j, hj⟩
            by_cases hjh : jf = h0f
            · rw [show j = h0 from congrArg Fin.val hjh,
                digitAt_setDigit_self w.2 hh0 (by decide), show h0 = h0f.1 from rfl,
                digitAt_codeOfRecord, slotDigit_eq_zero_of_none C R₀ h0f hnone_h0]
            · have hne_j : j ≠ h0 := fun e => hjh (Fin.ext e)
              rw [digitAt_setDigit_ne w.2 hh0 hj hne_j (by decide), show j = jf.1 from rfl,
                digitAt_codeOfRecord, digitAt_codeOfRecord]
              have hslot_eq : R'.slot jf = R₀.slot jf := by
                rw [← hstep_eq, hstep_def jf, if_neg hjh]
              by_cases hexj : ∃ pj, R₀.slot jf = some pj
              · obtain ⟨pj, hpj⟩ := hexj
                have hpj' : R'.slot jf = some pj := hslot_eq.trans hpj
                rw [slotDigit_eq_of_some C R' jf hpj', slotDigit_eq_of_some C R₀ jf hpj]
              · have hnone0 : R₀.slot jf = none :=
                  Option.eq_none_iff_forall_ne_some.2 fun pj hpj => hexj ⟨pj, hpj⟩
                have hnone' : R'.slot jf = none := hslot_eq.trans hnone0
                rw [slotDigit_eq_zero_of_none C R' jf hnone',
                  slotDigit_eq_zero_of_none C R₀ jf hnone0]
          rw [hm]
          simp [hset_t, hcardA]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty]
          exact Nat.zero_le _
      have hB_le : fibB.card ≤
          ([0, 1, 2, 3].filter fun i =>
            !(i == h0) && digitAt w.1 i != 0 &&
            match decDigit h0 (digitAt w.1 h0) with
            | some (_, m) => setDigit (setDigit w.1 h0 0) i (m + 1) == t
            | none => false).length := by
        let tgtList := [0, 1, 2, 3].filter fun i =>
          !(i == h0) && digitAt w.1 i != 0 &&
          match decDigit h0 (digitAt w.1 h0) with
          | some (_, m) => setDigit (setDigit w.1 h0 0) i (m + 1) == t
          | none => false
        have htgt_nd : tgtList.Nodup := (by decide : ([0, 1, 2, 3] : List ℕ).Nodup).filter _
        rw [← List.toFinset_card_of_nodup htgt_nd]
        have hex_slot : ∀ pz : LRecC C × Fin n, pz ∈ fibB →
            ∃ ip : Fin 4, ∃ q, pz.1.slot ip = some q ∧ pz.2 ∈ q := by
          intro pz hpz
          exact (Finset.mem_filter.1 hpz).2
        let slotOf : LRecC C × Fin n → ℕ := fun pz =>
          if h : pz ∈ fibB then (Classical.choose (hex_slot pz h)).1 else 0
        have hslot_step : ∀ (pz : LRecC C × Fin n) (hpz : pz ∈ fibB)
            (ip : Fin 4) (q : List (Fin n)) (hq : pz.1.slot ip = some q ∧ pz.2 ∈ q),
            (step pz.1 pz.2).slot h0f = some (M2.splitBefore pz.2 q).2 ∧
            (step pz.1 pz.2).slot ip = some (M2.splitBefore pz.2 q).1 ∧
            (∀ k : Fin 4, k ≠ h0f → k ≠ ip → (step pz.1 pz.2).slot k = pz.1.slot k) ∧
            ip ≠ h0f := by
          intro pz hpz ip q hq
          have hpz' := Finset.mem_filter.1 hpz
          have hfib_m := Finset.mem_filter.1 hpz'.1
          have hR := (Finset.mem_product.1 hfib_m.1).1
          have hzM := (Finset.mem_product.1 hfib_m.1).2
          have hpairs := hfib_m.2.1
          have hnone_h0 := hslot_h0_none pz.1 hR
          have hne_ip : ip ≠ h0f := fun e => by rw [e, hnone_h0] at hq; cases hq.1
          have hex : ∃ j q', pz.1.slot j = some q' ∧ pz.2 ∈ q' := hpz'.2
          set ip0 := Classical.choose hex
          set q0 := Classical.choose (Classical.choose_spec hex)
          have hq0 : pz.1.slot ip0 = some q0 ∧ pz.2 ∈ q0 := Classical.choose_spec (Classical.choose_spec hex)
          have huniq : ip0 = ip ∧ q0 = q := by
            by_contra hc
            have hjne : ip0 ≠ ip := fun e => by
              subst e; rw [hq0.1, Option.some.injEq] at hq; exact hc ⟨rfl, hq.1⟩
            exact pz.1.disjoint ip0 ip q0 q hjne hq0.1 hq.1 hq0.2 hq.2
          rcases huniq with ⟨hip_eq, hq_eq⟩
          have hs_eq : ∀ k, (step pz.1 pz.2).slot k =
              if k = h0f then some (M2.splitBefore pz.2 q0).2
              else if k = ip0 then some (M2.splitBefore pz.2 q0).1
              else pz.1.slot k := fun k => by
            dsimp only [step]
            rw [dif_pos ⟨hnone_h0, hzM, hpairs⟩, dif_pos hex]
          refine ⟨?_, ?_, ?_, hne_ip⟩
          · rw [hs_eq h0f, if_pos rfl, hq_eq]
          · rw [hs_eq ip, if_neg hne_ip, if_pos hip_eq.symm, hq_eq]
          · intro k kh ki
            rw [hs_eq k, if_neg kh, if_neg (hip_eq ▸ ki)]
        refine Finset.card_le_card_of_injOn slotOf ?_ ?_
        · intro pz hpz
          have hpz' := Finset.mem_filter.1 hpz
          have hfib_m := Finset.mem_filter.1 hpz'.1
          have hR := (Finset.mem_product.1 hfib_m.1).1
          have hstep_eq := hfib_m.2.2
          have hnone_h0 := hslot_h0_none pz.1 hR
          set ip := Classical.choose (hex_slot pz hpz)
          set q := Classical.choose (Classical.choose_spec (hex_slot pz hpz))
          have hq : pz.1.slot ip = some q ∧ pz.2 ∈ q := Classical.choose_spec (Classical.choose_spec (hex_slot pz hpz))
          have hss := hslot_step pz hpz ip q hq
          have hslotOf : slotOf pz = ip.1 := dif_pos (Finset.mem_coe.1 hpz)
          rw [hslotOf, Finset.mem_coe, List.mem_toFinset, List.mem_filter]
          refine ⟨by
            have := ip.2
            rcases (by omega : ip.1 = 0 ∨ ip.1 = 1 ∨ ip.1 = 2 ∨ ip.1 = 3) with h | h | h | h <;>
              simp [h], ?_⟩
          have hR'_h0 : R'.slot h0f = some (M2.splitBefore pz.2 q).2 := by
            rw [← hstep_eq]; exact hss.1
          have hR'_ip : R'.slot ip = some (M2.splitBefore pz.2 q).1 := by
            rw [← hstep_eq]; exact hss.2.1
          have hsp1_ne : (M2.splitBefore pz.2 q).1 ≠ [] :=
            splitBefore_fst_ne_nil pz.2 q hq.2 (hfib_m.2.1 ip q hq.1)
          have hsp2_ne : (M2.splitBefore pz.2 q).2 ≠ [] :=
            splitBefore_snd_ne_nil pz.2 q hq.2
          have hne_val : ip.1 ≠ h0 := fun e => hss.2.2.2 (Fin.ext e)
          have hdig_ip : (digitAt w.1 ip.1 != 0) = true := by
            apply bne_iff_ne.2
            rw [show ip.1 = ip.1 from rfl, show w = codeOfRecord C R' from rfl, digitAt_codeOfRecord]
            intro h0d
            have := (slotDigit_eq_zero_iff C R' ip).1 h0d
            rw [hR'_ip] at this; cases this
          have hdec_h0 : decDigit h0 (digitAt w.1 h0) =
              some (decide ((M2.splitBefore pz.2 q).2.length = 1),
                (starContextOfTypeC C).col ((M2.splitBefore pz.2 q).2.getLast hsp2_ne)) := by
            rw [show w = codeOfRecord C R' from rfl, show h0 = h0f.1 from rfl,
              digitAt_codeOfRecord, decDigit_slotDigit_some C R' h0f hR'_h0]
          have hm_col : (starContextOfTypeC C).col ((M2.splitBefore pz.2 q).2.getLast hsp2_ne) =
              (starContextOfTypeC C).col (q.getLast (pz.1.valid ip q hq.1).1.1) := by
            rw [splitBefore_getLast pz.2 q hq.2 (pz.1.valid ip q hq.1).1.1]
          set m := (starContextOfTypeC C).col ((M2.splitBefore pz.2 q).2.getLast hsp2_ne)
          have hm_lt16 : m < 16 := by
            dsimp only [m]; rw [starContext_col_eq]; exact C.col_lt_16 _
          have hset_t : setDigit (setDigit w.1 h0 0) ip.1 (m + 1) = t := by
            have hcod := (Finset.mem_filter.1 hR).2
            rw [show t = (codeOfRecord C pz.1).1 from (congrArg Fin.val hcod).symm]
            refine setDigit_eq_of_digits
              (setDigit_lt (setDigit_lt w.2 hh0 (by decide)) ip.2 (by omega))
              (codeOfRecord C pz.1).2 fun j hj => ?_
            let jf : Fin 4 := ⟨j, hj⟩
            by_cases hjh : jf = h0f
            · rw [show j = h0 from congrArg Fin.val hjh,
                digitAt_setDigit_ne (setDigit_lt w.2 hh0 (by decide)) ip.2 hh0
                  (fun e => hss.2.2.2 (Fin.ext e.symm)) (by omega),
                digitAt_setDigit_self w.2 hh0 (by decide),
                show h0 = h0f.1 from rfl, digitAt_codeOfRecord,
                slotDigit_eq_zero_of_none C pz.1 h0f hnone_h0]
            · by_cases hji : jf = ip
              · rw [show j = ip.1 from congrArg Fin.val hji,
                  digitAt_setDigit_self (setDigit_lt w.2 hh0 (by decide)) ip.2 (by omega),
                  digitAt_codeOfRecord, slotDigit_eq_of_some C pz.1 ip hq.1]
                have hlen_gt1 : ¬ q.length = 1 := by
                  have happ := M2.splitBefore_append pz.2 q
                  have hl1 := List.length_pos_of_ne_nil hsp1_ne
                  have hl2 := List.length_pos_of_ne_nil hsp2_ne
                  have := congrArg List.length happ
                  rw [List.length_append] at this
                  omega
                have hlenb : (q.length == 1) = false := beq_eq_false_iff_ne.2 hlen_gt1
                simp only [hlenb, Bool.false_eq_true, ↓reduceIte]
                rw [← hm_col]
              · have hne_j_ip : j ≠ ip.1 := fun e => hji (Fin.ext e)
                have hne_j_h0 : j ≠ h0 := fun e => hjh (Fin.ext e)
                rw [digitAt_setDigit_ne (setDigit_lt w.2 hh0 (by decide)) ip.2 hj hne_j_ip (by omega),
                  digitAt_setDigit_ne w.2 hh0 hj hne_j_h0 (by decide),
                  show j = jf.1 from rfl, digitAt_codeOfRecord, digitAt_codeOfRecord]
                have hslot_eq : R'.slot jf = pz.1.slot jf := by
                  rw [← hstep_eq]; exact hss.2.2.1 jf hjh hji
                by_cases hexj : ∃ pj, pz.1.slot jf = some pj
                · obtain ⟨pj, hpj⟩ := hexj
                  have hpj' : R'.slot jf = some pj := hslot_eq.trans hpj
                  rw [slotDigit_eq_of_some C R' jf hpj', slotDigit_eq_of_some C pz.1 jf hpj]
                · have hnone0 : pz.1.slot jf = none :=
                    Option.eq_none_iff_forall_ne_some.2 fun pj hpj => hexj ⟨pj, hpj⟩
                  have hnone' : R'.slot jf = none := hslot_eq.trans hnone0
                  rw [slotDigit_eq_zero_of_none C R' jf hnone',
                    slotDigit_eq_zero_of_none C pz.1 jf hnone0]
          simp only [Bool.and_eq_true, hdig_ip, hdec_h0, beq_iff_eq]
          simp [hne_val, hset_t]
        · intro pz₁ hpz₁ pz₂ hpz₂ heq_slot
          have h₁' := Finset.mem_filter.1 hpz₁
          have h₂' := Finset.mem_filter.1 hpz₂
          have hf₁ := Finset.mem_filter.1 h₁'.1
          have hf₂ := Finset.mem_filter.1 h₂'.1
          have hR₁ := (Finset.mem_product.1 hf₁.1).1
          have hR₂ := (Finset.mem_product.1 hf₂.1).1
          set ip₁ := Classical.choose (hex_slot pz₁ hpz₁)
          set q₁ := Classical.choose (Classical.choose_spec (hex_slot pz₁ hpz₁))
          have hq₁ := Classical.choose_spec (Classical.choose_spec (hex_slot pz₁ hpz₁))
          set ip₂ := Classical.choose (hex_slot pz₂ hpz₂)
          set q₂ := Classical.choose (Classical.choose_spec (hex_slot pz₂ hpz₂))
          have hq₂ := Classical.choose_spec (Classical.choose_spec (hex_slot pz₂ hpz₂))
          have hip_eq : ip₁ = ip₂ := Fin.ext (by
            have h_eq := heq_slot
            dsimp only [slotOf] at h_eq
            rw [dif_pos (Finset.mem_coe.1 hpz₁), dif_pos (Finset.mem_coe.1 hpz₂)] at h_eq
            exact h_eq)
          have hss₁ := hslot_step pz₁ hpz₁ ip₁ q₁ hq₁
          have hss₂ := hslot_step pz₂ hpz₂ ip₂ q₂ hq₂
          have hsp2_eq : some (M2.splitBefore pz₁.2 q₁).2 = some (M2.splitBefore pz₂.2 q₂).2 := by
            rw [← hss₁.1, ← hss₂.1, hf₁.2.2, hf₂.2.2]
          have hsp2_eq' : (M2.splitBefore pz₁.2 q₁).2 = (M2.splitBefore pz₂.2 q₂).2 :=
            Option.some.inj hsp2_eq
          have hz_eq : pz₁.2 = pz₂.2 := by
            have hs1 := splitBefore_snd_head pz₁.2 q₁ hq₁.2
            have hs2 := splitBefore_snd_head pz₂.2 q₂ hq₂.2
            rw [hsp2_eq', hs2] at hs1
            exact (Option.some.inj hs1).symm
          have hsp1_eq : (M2.splitBefore pz₁.2 q₁).1 = (M2.splitBefore pz₂.2 q₂).1 :=
            Option.some.inj (by rw [← hss₁.2.1, hf₁.2.2, ← hf₂.2.2, hip_eq, hss₂.2.1])
          have hq_eq : q₁ = q₂ := by
            rw [← M2.splitBefore_append pz₁.2 q₁, ← M2.splitBefore_append pz₂.2 q₂,
              hsp1_eq, hsp2_eq']
          have hR_eq : pz₁.1 = pz₂.1 := labelledRecord_ext (funext fun k => by
            by_cases kh : k = h0f
            · subst kh; rw [hslot_h0_none pz₁.1 hR₁, hslot_h0_none pz₂.1 hR₂]
            · by_cases ki : k = ip₁
              · rw [ki, hq₁.1, hip_eq, hq₂.1]; exact congrArg some hq_eq
              · have ki2 : k ≠ ip₂ := hip_eq ▸ ki
                rw [← hss₁.2.2.1 k kh ki, hf₁.2.2, ← hf₂.2.2, hss₂.2.2.1 k kh ki2])
          exact Prod.ext hR_eq hz_eq
      have hfin : fibA.card + fibB.card ≤ flagCInvBound t h0 0 w.1 := by
        unfold flagCInvBound
        simp only [beq_self_eq_true, ↓reduceIte]
        exact Nat.add_le_add hA_le hB_le
      exact hfin
  · have hi0b : (i1 == 0) = false := beq_eq_false_iff_ne.2 hi0
    simp only [hi0b, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hip_ne, m, hm_dec, hm_bit⟩ := hbd_nz hi0
    have hip_lt : i1 - 1 < 4 := by omega
    let ipf : Fin 4 := ⟨i1 - 1, hip_lt⟩
    have hip_ne_f : ipf ≠ h0f := fun e => hip_ne (Fin.val_eq_of_eq e)
    have hp_slot_info : ∀ R ∈ PSet,
        ∃ q : List (Fin n), R.slot ipf = some q ∧ 2 ≤ q.length ∧
          ∃ hne : q ≠ [], C.col (q.getLast hne) = m := fun R hR => by
      have hcod : digitAt t (i1 - 1) = slotDigit C R ipf := by
        rw [show t = (codeOfRecord C R).1 from (congrArg Fin.val (Finset.mem_filter.1 hR).2).symm,
          show i1 - 1 = ipf.1 from rfl, digitAt_codeOfRecord]
      rw [hcod] at hm_dec
      cases hq : R.slot ipf with
      | none =>
        rw [decDigit_slotDigit_none C R ipf hq] at hm_dec
        cases hm_dec
      | some q =>
        rw [decDigit_slotDigit_some C R ipf hq] at hm_dec
        simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_false_iff_not] at hm_dec
        have hne := (R.valid ipf q hq).1.1
        have hlen1 : q.length ≠ 1 := hm_dec.1
        have hlen_pos : 1 ≤ q.length := List.length_pos_of_ne_nil hne
        have hm_col : C.col (q.getLast hne) = m := by
          rw [← starContext_col_eq C]; exact hm_dec.2
        exact ⟨q, rfl, by omega, hne, hm_col⟩
    let MSet : Finset Unit := {()}
    let Pairs : LRecC C → Unit → Prop := fun _ _ => True
    let step : LRecC C → Unit → LRecC C := fun R _ =>
      if hR : R ∈ PSet then
        let q := Classical.choose (hp_slot_info R hR)
        let hq := Classical.choose_spec (hp_slot_info R hR)
        let z := q.getLast hq.2.2.1
        let q' := q.dropLast
        { slot := fun k =>
            if k = h0f then some [z]
            else if k = ipf then some q'
            else R.slot k
          card_le := by
            have hnone := hslot_h0_none R hR
            have hsub : (Finset.univ.filter fun k : Fin 4 =>
                (if k = h0f then some [z] else if k = ipf then some q' else R.slot k).isSome) ⊆
                insert h0f (Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome) := by
              intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hk ⊢
              by_cases kh : k = h0f
              · exact Or.inl kh
              · right; by_cases ki : k = ipf
                · rw [ki, hq.1]; rfl
                · simp [kh, ki] at hk; exact hk
            have hni : h0f ∉ Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome := by simp [hnone]
            have hle3 : (Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome).card ≤ 3 := by
              have hlt4 : (Finset.univ.filter fun k : Fin 4 => (R.slot k).isSome) ⊆
                  Finset.univ.erase h0f := by
                intro k hk; rw [Finset.mem_filter] at hk
                refine Finset.mem_erase.2 ⟨fun e => hni (Finset.mem_filter.2 ⟨Finset.mem_univ _, e ▸ hk.2⟩), Finset.mem_univ _⟩
              have hc := Finset.card_le_card hlt4
              rw [Finset.card_erase_of_mem (Finset.mem_univ h0f), Finset.card_fin] at hc; exact hc
            exact (Finset.card_le_card hsub).trans (by rw [Finset.card_insert_of_notMem hni]; omega)
          valid := fun k r hk => by
            have hv := (R.valid ipf q hq.1)
            have hq'_ne : q' ≠ [] := by
              intro h0
              have := congrArg List.length h0
              have hq_len : 2 ≤ q.length := hq.2.1
              simp only [q', List.length_dropLast, List.length_nil] at this
              omega
            have happ_q : q' ++ [z] = q := List.dropLast_concat_getLast hq.2.2.1
            by_cases kh : k = h0f
            · subst kh; simp only [↓reduceIte, Option.some.injEq] at hk; subst hk
              have hz_notK : z ∉ (starContextOfTypeC C).K := hv.1.2.2.2 z (List.getLast_mem hq.2.2.1)
              have hadj_h0z : adj (C.h h0f) z := by
                rw [← C.col_bit_iff z h0f]
                have hcol : C.col z = m := hq.2.2.2
                rw [hcol]
                change (m >>> h0) % 2 = 1
                rw [← Nat.and_one_is_mod]
                exact hm_bit
              exact ⟨⟨List.cons_ne_nil _ _, List.nodup_singleton z, List.isChain_singleton z,
                fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hz_notK⟩,
                z, rfl, hadj_h0z⟩
            · by_cases ki : k = ipf
              · subst ki; simp only [kh, ↓reduceIte, Option.some.injEq] at hk; subst hk
                have hnd_q' : q'.Nodup := by
                  have := hv.1.2.1; rw [← happ_q] at this; exact (List.nodup_append.1 this).1
                have hch_q' : q'.IsChain adj := by
                  have := hv.1.2.2.1; rw [← happ_q] at this; exact this.left_of_append
                have hnotK_q' : ∀ a ∈ q', a ∉ (starContextOfTypeC C).K := fun a ha =>
                  hv.1.2.2.2 a (by rw [← happ_q]; exact List.mem_append_left _ ha)
                obtain ⟨x, hx_head, hadjx⟩ := hv.2
                have hx_q' : q'.head? = some x := by
                  cases hqq : q' with
                  | nil => exact absurd hqq hq'_ne
                  | cons a as =>
                    rw [← happ_q, hqq, List.cons_append, List.head?_cons] at hx_head
                    simpa [hqq] using hx_head
                exact ⟨⟨hq'_ne, hnd_q', hch_q', hnotK_q'⟩, x, hx_q', hadjx⟩
              · simp only [kh, ki, ↓reduceIte] at hk; exact R.valid k r hk
          disjoint := fun k₁ k₂ r₁ r₂ hne hk₁ hk₂ => by
            have hv := (R.valid ipf q hq.1)
            have happ_q : q' ++ [z] = q := List.dropLast_concat_getLast hq.2.2.1
            have hmem_orig : ∀ k r,
                (if k = h0f then some [z] else if k = ipf then some q' else R.slot k) = some r →
                (k = h0f ∧ r = [z]) ∨ (k = ipf ∧ r = q') ∨
                  (k ≠ h0f ∧ k ≠ ipf ∧ R.slot k = some r) := fun k r hk => by
              by_cases c1 : k = h0f
              · rw [if_pos c1, Option.some.injEq] at hk; exact Or.inl ⟨c1, hk.symm⟩
              · by_cases c2 : k = ipf
                · rw [if_neg c1, if_pos c2, Option.some.injEq] at hk; exact Or.inr (Or.inl ⟨c2, hk.symm⟩)
                · rw [if_neg c1, if_neg c2] at hk; exact Or.inr (Or.inr ⟨c1, c2, hk⟩)
            rcases hmem_orig k₁ r₁ hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hk1h, hk1i, hk1r⟩ <;>
            rcases hmem_orig k₂ r₂ hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hk2h, hk2i, hk2r⟩
            · exact absurd rfl hne
            · have hnd := hv.1.2.1; rw [← happ_q] at hnd
              exact fun x hx1 hx2 => (List.nodup_append.1 hnd).2.2 x hx2 x hx1 rfl
            · intro x hx1 hx2
              exact R.disjoint ipf k₂ q r₂ hk2i.symm hq.1 hk2r
                (by rw [← happ_q, List.mem_append]; right; exact hx1) hx2
            · have hnd := hv.1.2.1; rw [← happ_q] at hnd
              exact fun x hx1 hx2 => (List.nodup_append.1 hnd).2.2 x hx1 x hx2 rfl
            · exact absurd rfl hne
            · intro x hx1 hx2
              exact R.disjoint ipf k₂ q r₂ hk2i.symm hq.1 hk2r
                (by rw [← happ_q, List.mem_append]; left; exact hx1) hx2
            · intro x hx1 hx2
              exact R.disjoint k₁ ipf r₁ q hk1i hk1r hq.1 hx1
                (by rw [← happ_q, List.mem_append]; right; exact hx2)
            · intro x hx1 hx2
              exact R.disjoint k₁ ipf r₁ q hk1i hk1r hq.1 hx1
                (by rw [← happ_q, List.mem_append]; left; exact hx2)
            · exact R.disjoint k₁ k₂ r₁ r₂ hne hk1r hk2r }
      else R
    refine double_count_parent_child PSet CSet MSet (codeOfRecord C) Finset.univ Pairs step
      1 (fun w => flagCInvBound t h0 i1 w.1)
      (fun _ _ _ _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => by simp [MSet, Pairs]) ?_
    · intro R' _
      let w := codeOfRecord C R'
      let fib := (PSet ×ˢ MSet).filter fun ru : LRecC C × Unit => Pairs ru.1 ru.2 ∧ step ru.1 ru.2 = R'
      by_cases hne : fib.Nonempty
      · obtain ⟨⟨R₀, u₀⟩, hmem₀⟩ := hne
        have hf0 := Finset.mem_filter.1 hmem₀
        have hR₀ := (Finset.mem_product.1 hf0.1).1
        have hstep₀ := hf0.2.2
        have hsub : fib ⊆ {(R₀, ())} := by
          rintro ⟨R₁, u₁⟩ hm₁
          have hf1 := Finset.mem_filter.1 hm₁
          have hR₁ := (Finset.mem_product.1 hf1.1).1
          have hstep₁ := hf1.2.2
          have hslots_eq : ∀ (R : LRecC C) (hR : R ∈ PSet),
              let q := Classical.choose (hp_slot_info R hR)
              let hq := Classical.choose_spec (hp_slot_info R hR)
              (step R ()).slot h0f = some [q.getLast hq.2.2.1] ∧
              (step R ()).slot ipf = some q.dropLast ∧
              (∀ k : Fin 4, k ≠ h0f → k ≠ ipf → (step R ()).slot k = R.slot k) := fun R hR => by
            simp only [step, dif_pos hR]; exact ⟨rfl, if_neg hip_ne_f, fun _ kh ki => by simp [kh, ki]⟩
          have hs0 := hslots_eq R₀ hR₀
          have hs1 := hslots_eq R₁ hR₁
          have hz_eq : (Classical.choose (hp_slot_info R₁ hR₁)).getLast
              (Classical.choose_spec (hp_slot_info R₁ hR₁)).2.2.1 =
              (Classical.choose (hp_slot_info R₀ hR₀)).getLast
              (Classical.choose_spec (hp_slot_info R₀ hR₀)).2.2.1 := by
            have h := hs1.1.symm.trans ((congrArg (fun R => R.slot h0f) (hstep₁.trans hstep₀.symm)).trans hs0.1)
            simpa using h
          have hq'_eq : (Classical.choose (hp_slot_info R₁ hR₁)).dropLast =
              (Classical.choose (hp_slot_info R₀ hR₀)).dropLast := by
            have h := hs1.2.1.symm.trans ((congrArg (fun R => R.slot ipf) (hstep₁.trans hstep₀.symm)).trans hs0.2.1)
            exact Option.some.inj h
          have hq_eq : Classical.choose (hp_slot_info R₁ hR₁) =
              Classical.choose (hp_slot_info R₀ hR₀) := by
            rw [← List.dropLast_concat_getLast (Classical.choose_spec (hp_slot_info R₁ hR₁)).2.2.1,
              ← List.dropLast_concat_getLast (Classical.choose_spec (hp_slot_info R₀ hR₀)).2.2.1,
              hq'_eq, hz_eq]
          have hR_eq : R₁ = R₀ := labelledRecord_ext (funext fun k => by
            by_cases kh : k = h0f
            · subst kh; rw [hslot_h0_none R₁ hR₁, hslot_h0_none R₀ hR₀]
            · by_cases ki : k = ipf
              · subst ki
                rw [(Classical.choose_spec (hp_slot_info R₁ hR₁)).1,
                  (Classical.choose_spec (hp_slot_info R₀ hR₀)).1, hq_eq]
              · rw [← hs1.2.2 k kh ki, hstep₁, ← hstep₀, hs0.2.2 k kh ki])
          simp [hR_eq]
        have hcard_le1 : fib.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        set q₀ := Classical.choose (hp_slot_info R₀ hR₀)
        have hq₀ := Classical.choose_spec (hp_slot_info R₀ hR₀)
        set z₀ := q₀.getLast hq₀.2.2.1
        have hR'_h0 : R'.slot h0f = some [z₀] := by
          rw [← hstep₀]; dsimp only [step]; rw [dif_pos hR₀]; dsimp only; rw [if_pos rfl]
        have hR'_ip : R'.slot ipf = some q₀.dropLast := by
          rw [← hstep₀]; dsimp only [step]; rw [dif_pos hR₀]; dsimp only; rw [if_neg hip_ne_f, if_pos rfl]
        have hdec_w : decDigit h0 (digitAt w.1 h0) = some (true, (starContextOfTypeC C).col z₀) := by
          rw [show w = codeOfRecord C R' from rfl, show h0 = h0f.1 from rfl,
            digitAt_codeOfRecord, decDigit_slotDigit_some C R' h0f hR'_h0]
          rfl
        have hq'_ne : q₀.dropLast ≠ [] := by
          intro h0; have := congrArg List.length h0
          have hq_len : 2 ≤ q₀.length := hq₀.2.1
          simp only [List.length_dropLast, List.length_nil] at this; omega
        have hdig_ip : (digitAt w.1 (i1 - 1) != 0) = true := by
          apply bne_iff_ne.2
          rw [show i1 - 1 = ipf.1 from rfl, show w = codeOfRecord C R' from rfl, digitAt_codeOfRecord]
          intro h0d
          have := (slotDigit_eq_zero_iff C R' ipf).1 h0d
          rw [hR'_ip] at this; cases this
        have hset_t : setDigit (setDigit w.1 h0 0) (i1 - 1) ((starContextOfTypeC C).col z₀ + 1) = t := by
          have hcod := (Finset.mem_filter.1 hR₀).2
          rw [show t = (codeOfRecord C R₀).1 from (congrArg Fin.val hcod).symm]
          have hm_lt : (starContextOfTypeC C).col z₀ < 16 := by
            rw [starContext_col_eq]; exact C.col_lt_16 z₀
          refine setDigit_eq_of_digits
            (setDigit_lt (setDigit_lt w.2 hh0 (by decide)) hip_lt (by omega))
            (codeOfRecord C R₀).2 fun j hj => ?_
          let jf : Fin 4 := ⟨j, hj⟩
          by_cases hjh : jf = h0f
          · rw [show j = h0 from congrArg Fin.val hjh,
              digitAt_setDigit_ne (setDigit_lt w.2 hh0 (by decide)) hip_lt hh0 hip_ne.symm (by omega),
              digitAt_setDigit_self w.2 hh0 (by decide),
              show h0 = h0f.1 from rfl, digitAt_codeOfRecord,
              slotDigit_eq_zero_of_none C R₀ h0f (hslot_h0_none R₀ hR₀)]
          · by_cases hji : jf = ipf
            · rw [show j = ipf.1 from congrArg Fin.val hji,
                digitAt_setDigit_self (setDigit_lt w.2 hh0 (by decide)) ipf.2 (by omega),
                digitAt_codeOfRecord, slotDigit_eq_of_some C R₀ ipf hq₀.1]
              have hlen1' : (Classical.choose (hp_slot_info R₀ hR₀)).length ≠ 1 := by
                have hq_len : 2 ≤ (Classical.choose (hp_slot_info R₀ hR₀)).length := hq₀.2.1
                omega
              simp [hlen1']; rfl
            · have hne_j_ip : j ≠ i1 - 1 := fun e => hji (Fin.ext e)
              have hne_j_h0 : j ≠ h0 := fun e => hjh (Fin.ext e)
              rw [digitAt_setDigit_ne (setDigit_lt w.2 hh0 (by decide)) hip_lt hj hne_j_ip (by omega),
                digitAt_setDigit_ne w.2 hh0 hj hne_j_h0 (by decide),
                show j = jf.1 from rfl, digitAt_codeOfRecord, digitAt_codeOfRecord]
              have hslot_eq : R'.slot jf = R₀.slot jf := by
                rw [← hstep₀]; dsimp only [step]; rw [dif_pos hR₀]; dsimp only; rw [if_neg hjh, if_neg hji]
              by_cases hexj : ∃ pj, R₀.slot jf = some pj
              · obtain ⟨pj, hpj⟩ := hexj
                have hpj' : R'.slot jf = some pj := hslot_eq.trans hpj
                rw [slotDigit_eq_of_some C R' jf hpj', slotDigit_eq_of_some C R₀ jf hpj]
              · have hnone0 : R₀.slot jf = none :=
                  Option.eq_none_iff_forall_ne_some.2 fun pj hpj => hexj ⟨pj, hpj⟩
                have hnone' : R'.slot jf = none := hslot_eq.trans hnone0
                rw [slotDigit_eq_zero_of_none C R' jf hnone', slotDigit_eq_zero_of_none C R₀ jf hnone0]
        have hbound1 : flagCInvBound t h0 i1 w.1 = 1 := by
          unfold flagCInvBound
          simp only [hi0b, Bool.false_eq_true, ↓reduceIte, hdec_w, hdig_ip]
          simp [hip_ne, hset_t]
        exact hbound1 ▸ hcard_le1
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        change fib.card ≤ _
        rw [hne, Finset.card_empty]
        exact Nat.zero_le _

end StarModelC
end GraphBridgeC

open Classical Finset Function
open OMA.Reid.M2 OMA.Reid.Four.FlagCKernel

private abbrev U4 := Fin 4 → Option (Bool × Fin 16)
private def eCF (a b : Fin 4) : Prop := a.1 < 3 ∧ (b = 3 ∨ (a.1 + 1) % 3 = b.1)
private def btF (m : Fin 16) (i : Fin 4) : ℕ := (m.1 >>> i.1) % 2
private noncomputable def c4F (p : Fin 4 → Prop) : ℕ := (Finset.univ.filter p).card

private theorem decDigit_snd_lt_16 {h d : ℕ} (hh : h < 4) (hd : d < 25) :
    ∀ {b m}, decDigit h d = some (b, m) → m < 16 := by
  intro b m hdec
  unfold decDigit at hdec
  by_cases h0 : d = 0
  · simp [h0] at hdec
  · have hb0 : (d == 0) = false := beq_eq_false_iff_ne.2 h0
    by_cases h16 : d ≤ 16
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16, Option.some.injEq, Prod.mk.injEq] at hdec
      omega
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16, Option.some.injEq, Prod.mk.injEq] at hdec
      rw [← hdec.2]
      exact smask_lt_16 hh (by omega)

private def decOpt (i : Fin 4) (d : ℕ) (hd : d < 25) : Option (Bool × Fin 16) :=
  match hdec : decDigit i.1 d with
  | none => none
  | some (b, m) => some (b, ⟨m, decDigit_snd_lt_16 i.2 hd hdec⟩)

def decodeU (t : Fin 390625) : U4 := fun i =>
  decOpt i (digitAt t.1 i.1) (digitAt_lt_25 t.1 i.1)

private def encOpt (i : Fin 4) : Option (Bool × Fin 16) → ℕ
  | none => 0
  | some (false, m) => m.1 + 1
  | some (true, m) => 17 + smaskIdx i.1 m.1

private theorem encOpt_lt_25 (i : Fin 4) (o : Option (Bool × Fin 16)) : encOpt i o < 25 := by
  cases o with
  | none => exact Nat.zero_lt_succ _
  | some bm =>
    rcases bm with ⟨b, m⟩
    cases b with
    | false => dsimp [encOpt]; omega
    | true =>
      dsimp [encOpt]
      have h8 := smaskIdx_lt_8 i.2 m.2
      omega

private def encodeU (u : U4) : Fin 390625 :=
  ⟨encOpt 0 (u 0) + 25 * (encOpt 1 (u 1) + 25 * (encOpt 2 (u 2) + 25 * encOpt 3 (u 3))), by
    have h0 := encOpt_lt_25 0 (u 0)
    have h1 := encOpt_lt_25 1 (u 1)
    have h2 := encOpt_lt_25 2 (u 2)
    have h3 := encOpt_lt_25 3 (u 3)
    omega⟩

private theorem digitAt_encodeU (u : U4) (i : Fin 4) :
    digitAt (encodeU u).1 i.1 = encOpt i (u i) := by
  have h0 := encOpt_lt_25 0 (u 0)
  have h1 := encOpt_lt_25 1 (u 1)
  have h2 := encOpt_lt_25 2 (u 2)
  have h3 := encOpt_lt_25 3 (u 3)
  have hd := digitAt_pack25 _ _ _ _ h0 h1 h2 h3
  fin_cases i <;> [exact hd.1; exact hd.2.1; exact hd.2.2.1; exact hd.2.2.2]

private theorem decDigit_encOpt (i : Fin 4) (o : Option (Bool × Fin 16))
    (hvalid : ∀ m, o = some (true, m) → btF m i = 1) :
    decDigit i.1 (encOpt i o) = o.map (fun bm => (bm.1, bm.2.1)) := by
  cases o with
  | none => rfl
  | some bm =>
    rcases bm with ⟨b, m⟩
    cases b with
    | false =>
      have hm := m.2
      unfold encOpt decDigit
      have hb0 : (m.1 + 1 == 0) = false := beq_eq_false_iff_ne.2 (by omega)
      have hle : m.1 + 1 ≤ 16 := by omega
      simp [hb0, hle]
    | true =>
      have hm := m.2
      have hbit : ((m.1 >>> i.1) &&& 1) = 1 := by
        have hv := hvalid m rfl
        rw [Nat.and_one_is_mod]; exact hv
      unfold encOpt decDigit
      have hb0 : (17 + smaskIdx i.1 m.1 == 0) = false := beq_eq_false_iff_ne.2 (by omega)
      have hle : ¬ (17 + smaskIdx i.1 m.1 ≤ 16) := by omega
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, hle, Option.map_some, Option.some.injEq,
        Prod.mk.injEq, true_and]
      have hsub : 17 + smaskIdx i.1 m.1 - 17 = smaskIdx i.1 m.1 := by omega
      rw [hsub]
      exact smask_smaskIdx i.2 hm hbit

private theorem encOpt_decOpt (i : Fin 4) (d : ℕ) (hd : d < 25) :
    encOpt i (decOpt i d hd) = d := by
  unfold decOpt
  split
  · rename_i hdec
    unfold decDigit at hdec
    by_cases h0 : d = 0
    · simpa [encOpt] using h0.symm
    · have hb0 : (d == 0) = false := beq_eq_false_iff_ne.2 h0
      by_cases h16 : d ≤ 16 <;> simp [hb0, h16] at hdec
  · rename_i b m hdec
    unfold decDigit at hdec
    by_cases h0 : d = 0
    · simp [h0] at hdec
    · have hb0 : (d == 0) = false := beq_eq_false_iff_ne.2 h0
      by_cases h16 : d ≤ 16
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16, Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨rfl, rfl⟩
        dsimp [encOpt]; omega
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16, Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨rfl, rfl⟩
        dsimp [encOpt]
        rw [smaskIdx_smask i.2 (by omega)]
        omega

private theorem encodeU_decodeU (t : Fin 390625) : encodeU (decodeU t) = t := by
  apply Fin.ext
  have hd : ∀ i : Fin 4, encOpt i (decodeU t i) = digitAt t.1 i.1 := fun i =>
    encOpt_decOpt i (digitAt t.1 i.1) (digitAt_lt_25 t.1 i.1)
  change encOpt 0 (decodeU t 0) + 25 * (encOpt 1 (decodeU t 1) +
    25 * (encOpt 2 (decodeU t 2) + 25 * encOpt 3 (decodeU t 3))) = t.1
  rw [hd 0, hd 1, hd 2, hd 3]
  exact (t_eq_digits t.2).symm

private theorem decodeU_inj : Function.Injective decodeU :=
  Function.LeftInverse.injective encodeU_decodeU

private theorem decOpt_eq_none_iff (i : Fin 4) (d : ℕ) (hd : d < 25) :
    decOpt i d hd = none ↔ d = 0 := by
  unfold decOpt
  split
  · rename_i hdec
    simp only [true_iff]
    unfold decDigit at hdec
    by_cases h0 : d = 0
    · exact h0
    · have hb0 : (d == 0) = false := beq_eq_false_iff_ne.2 h0
      by_cases h16 : d ≤ 16 <;> simp [hb0, h16] at hdec
  · rename_i b m hdec
    simp only [reduceCtorEq, false_iff]
    intro h0; subst h0; simp [decDigit] at hdec

private theorem decodeU_eq_none_iff (t : Fin 390625) (i : Fin 4) :
    decodeU t i = none ↔ digitAt t.1 i.1 = 0 :=
  decOpt_eq_none_iff i (digitAt t.1 i.1) (digitAt_lt_25 t.1 i.1)

private theorem decodeU_isSome_iff (t : Fin 390625) (i : Fin 4) :
    (decodeU t i).isSome ↔ digitAt t.1 i.1 ≠ 0 := by
  cases h : decodeU t i with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_not]
    exact (decodeU_eq_none_iff t i).1 h
  | some bm =>
    simp only [Option.isSome_some, true_iff]
    intro h0
    rw [(decodeU_eq_none_iff t i).2 h0] at h
    cases h

private theorem decOpt_eq_some_iff (i : Fin 4) (d : ℕ) (hd : d < 25) (b : Bool) (m : Fin 16) :
    decOpt i d hd = some (b, m) ↔ decDigit i.1 d = some (b, m.1) := by
  unfold decOpt
  split
  · rename_i hdec
    rw [hdec]; simp
  · rename_i b' m' hdec
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
    rw [hdec]; simp

private theorem decodeU_eq_some_iff (t : Fin 390625) (i : Fin 4) (b : Bool) (m : Fin 16) :
    decodeU t i = some (b, m) ↔ decDigit i.1 (digitAt t.1 i.1) = some (b, m.1) :=
  decOpt_eq_some_iff i (digitAt t.1 i.1) (digitAt_lt_25 t.1 i.1) b m

private theorem decodeU_encodeU (u : U4)
    (hvalid : ∀ i m, u i = some (true, m) → btF m i = 1) :
    decodeU (encodeU u) = u := by
  funext i
  have hd := decDigit_encOpt i (u i) (fun m hm => hvalid i m hm)
  cases hu : u i with
  | none => rw [decodeU_eq_none_iff, digitAt_encodeU, hu]; rfl
  | some p =>
    obtain ⟨b, m⟩ := p
    rw [decodeU_eq_some_iff, digitAt_encodeU, hd, hu]
    rfl

theorem decodeU_zero : decodeU 0 = fun _ => none := by
  funext i
  rw [decodeU_eq_none_iff]
  fin_cases i <;> rfl

theorem sum_U_eq_sum_fin {M : Type*} [AddCommMonoid M] (g : U4 → M)
    (hsupp : ∀ u, (∃ i m, u i = some (true, m) ∧ btF m i = 0) → g u = 0) :
    (∑ u : U4, g u) = ∑ t : Fin 390625, g (decodeU t) := by
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (g := decodeU) (fun a _ b _ h => decodeU_inj h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => ?_
  apply hsupp
  by_contra hno
  push Not at hno
  apply hnot
  refine Finset.mem_image.2 ⟨encodeU u, Finset.mem_univ _, decodeU_encodeU u fun i m hm => ?_⟩
  have hne : btF m i ≠ 0 := hno i m hm
  have hlt : btF m i < 2 := Nat.mod_lt _ (by decide)
  omega

private theorem decOpt_congr (i : Fin 4) {a b : ℕ} {ha : a < 25} {hb : b < 25}
    (h : a = b) : decOpt i a ha = decOpt i b hb := by subst h; rfl

private theorem decodeU_setDigit (t : Fin 390625) (r : Fin 4) (d : ℕ) (hd : d < 25) :
    decodeU ⟨setDigit t.1 r.1 d, setDigit_lt t.2 r.2 hd⟩ =
      update (decodeU t) r (decOpt r d hd) := by
  funext j
  by_cases hj : j = r
  · subst hj
    simp only [decodeU, update_self]
    have hdig := digitAt_setDigit_self t.2 j.2 hd
    exact decOpt_congr j hdig
  · simp only [decodeU, update_of_ne hj]
    have hne : j.1 ≠ r.1 := fun e => hj (Fin.ext e)
    have hdig := digitAt_setDigit_ne t.2 r.2 j.2 hne hd
    exact decOpt_congr j hdig

private theorem decodeU_setDigit_zero (t : Fin 390625) (r : Fin 4) :
    decodeU ⟨setDigit t.1 r.1 0, setDigit_lt t.2 r.2 (by decide)⟩ =
      update (decodeU t) r none := by
  rw [decodeU_setDigit t r 0 (by decide)]
  congr 1

private theorem decodeU_setDigit_ns (t : Fin 390625) (r : Fin 4) (m : Fin 16) :
    decodeU ⟨setDigit t.1 r.1 (m.1 + 1), setDigit_lt t.2 r.2 (by omega)⟩ =
      update (decodeU t) r (some (false, m)) := by
  rw [decodeU_setDigit t r (m.1 + 1) (by omega)]
  congr 1
  rw [decOpt_eq_some_iff]
  unfold decDigit
  have hb0 : (m.1 + 1 == 0) = false := beq_eq_false_iff_ne.2 (by omega)
  have hle : m.1 + 1 ≤ 16 := by omega
  simp [hb0, hle]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
private theorem budgetAt_eq_c4 (t : Fin 390625) (r : Fin 4) :
    budgetAt t.1 r.1 =
      (if r = 3 then 4 else 3) -
        c4F (fun j => (decodeU t j).any fun p => !p.1 || btF p.2 r == 1) := by
  let step := fun (acc j : ℕ) =>
    match decDigit j (digitAt t.1 j) with
    | none => acc
    | some (false, _) => acc + 1
    | some (true, m) => if ((m >>> r.1) &&& 1) == 1 then acc + 1 else acc
  let pred := fun j => (decodeU t j).any fun p => !p.1 || btF p.2 r == 1
  have hstep (a : ℕ) (j : Fin 4) :
      step a j.1 = a + (if pred j then 1 else 0) := by
    unfold step pred
    cases he : decodeU t j with
    | none =>
      have hd := (decodeU_eq_none_iff t j).1 he
      simp [hd, decDigit]
    | some x =>
      obtain ⟨b, m⟩ := x
      rw [(decodeU_eq_some_iff t j b m).1 he]
      cases b
      · rfl
      · simp [Option.any, btF, Nat.and_one_is_mod, apply_ite (a + ·)]
  have hmin : minReq r.1 = if r = 3 then 4 else 3 := by fin_cases r <;> decide
  change minReq r.1 - [0,1,2,3].foldl step 0 = _ - c4F (fun j => pred j)
  rw [hmin]
  unfold c4F
  rw [Finset.card_filter, Fin.sum_univ_four]
  simp only [List.foldl_cons, List.foldl_nil]
  have h3 : ∀ a, step a 3 = a + (if pred 3 then 1 else 0) := fun a => hstep a 3
  have h2 : ∀ a, step a 2 = a + (if pred 2 then 1 else 0) := fun a => hstep a 2
  have h1 : ∀ a, step a 1 = a + (if pred 1 then 1 else 0) := fun a => hstep a 1
  have h0 : ∀ a, step a 0 = a + (if pred 0 then 1 else 0) := fun a => hstep a 0
  rw [h3, h2, h1, h0, Nat.zero_add]
  <;> by_cases ha : pred 0 = true <;> by_cases hb : pred 1 = true <;>
    by_cases hc : pred 2 = true <;> by_cases hd : pred 3 = true <;> simp [ha, hb, hc, hd]

private theorem hasEdgeC_iff_eCF (a b : Fin 4) : hasEdgeC a.1 b.1 = true ↔ eCF a b := by
  unfold eCF; fin_cases a <;> fin_cases b <;> decide

private theorem list_map_fin_val_inj : Function.Injective (List.map (Fin.val : Fin 4 → ℕ)) :=
  List.map_injective_iff.2 Fin.val_injective

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem walkScore_eq_rawBaseScore (t : Fin 390625) :
    let u := decodeU t
    let W : Set (List (Fin 4)) := {l | l.Nodup ∧ l ≠ [] ∧ (∀ i, (u i).isSome → i ∈ l) ∧
      l.IsChain fun a b => match u a with | some (_, m) => btF m b = 0 | none => eCF a b}
    36 * (({l ∈ W | ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ a ≠ 3 ∧ (u b).isSome}.ncard : ℤ) -
      {l ∈ W | ∃ b, l.getLast? = some b ∧ 2 ≤ l.length ∧ b ≠ 3 ∧ u b = none}.ncard) =
    rawBaseScore t := by
  intro u W
  let eAt := eAt4 (endAt t.1 0) (endAt t.1 1) (endAt t.1 2) (endAt t.1 3)
  have heAt_eq : ∀ i : Fin 4, eAt i.1 = endAt t.1 i.1 := fun i => by fin_cases i <;> rfl
  have heAt_nz : ∀ i : Fin 4, (eAt i.1 != 0) = (u i).isSome := by
    intro i
    rw [heAt_eq i]
    unfold endAt
    cases hu : u i with
    | none =>
      rw [(decodeU_eq_none_iff t i).1 hu]
      rfl
    | some p =>
      obtain ⟨b, m⟩ := p
      rw [(decodeU_eq_some_iff t i b m).1 hu]
      simp
  have hcheck_step : ∀ (a b : Fin 4),
      (if eAt a.1 != 0 then (((eAt a.1 - 1) >>> b.1) &&& 1) == 0 else hasEdgeC a.1 b.1) = true ↔
      (match u a with | some (_, m) => btF m b = 0 | none => eCF a b) := by
    intro a b
    rw [heAt_eq a]
    unfold endAt
    cases hu : u a with
    | none =>
      rw [(decodeU_eq_none_iff t a).1 hu]
      exact hasEdgeC_iff_eCF a b
    | some p =>
      obtain ⟨q, m⟩ := p
      rw [(decodeU_eq_some_iff t a q m).1 hu]
      simp [btF, Nat.and_one_is_mod]
  have hvalid_iff : ∀ l : List (Fin 4), l.Nodup → l ≠ [] →
      (l ∈ W ↔ seqValid eAt (l.map Fin.val) = true) := by
    intro l hnd hne
    have hcov : ((!((eAt 0 != 0)) || (l.map Fin.val).contains 0) &&
        (!((eAt 1 != 0)) || (l.map Fin.val).contains 1) &&
        (!((eAt 2 != 0)) || (l.map Fin.val).contains 2) &&
        (!((eAt 3 != 0)) || (l.map Fin.val).contains 3)) = true ↔
        ∀ i : Fin 4, (u i).isSome → i ∈ l := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem,
        List.mem_map]
      have hmem_i : ∀ i : Fin 4, (∃ x ∈ l, x.1 = i.1) ↔ i ∈ l := fun i =>
        ⟨fun ⟨x, hx, he⟩ => by rwa [show i = x from Fin.ext he.symm], fun hi => ⟨i, hi, rfl⟩⟩
      constructor
      · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i hi
        have hnz : (eAt i.1 != 0) = true := by rw [heAt_nz i]; exact hi
        fin_cases i
        · exact (hmem_i 0).1 (h0.resolve_left (by intro hf; exact Bool.false_ne_true (hf.symm.trans hnz)))
        · exact (hmem_i 1).1 (h1.resolve_left (by intro hf; exact Bool.false_ne_true (hf.symm.trans hnz)))
        · exact (hmem_i 2).1 (h2.resolve_left (by intro hf; exact Bool.false_ne_true (hf.symm.trans hnz)))
        · exact (hmem_i 3).1 (h3.resolve_left (by intro hf; exact Bool.false_ne_true (hf.symm.trans hnz)))
      · intro hall
        have one : ∀ i : Fin 4, (eAt i.1 != 0) = false ∨ ∃ x ∈ l, x.1 = i.1 := fun i => by
          cases h : (eAt i.1 != 0)
          · exact Or.inl rfl
          · rw [heAt_nz i] at h; exact Or.inr ((hmem_i i).2 (hall i h))
        exact ⟨⟨⟨one 0, one 1⟩, one 2⟩, one 3⟩
    have hch : ∀ m : List (Fin 4),
        (m.IsChain fun a b => match u a with | some (_, c) => btF c b = 0 | none => eCF a b) ↔
        seqValid.checkPairs eAt (m.map Fin.val) = true := by
      intro m
      induction m with
      | nil => simp [seqValid.checkPairs]
      | cons a rest ih =>
        cases rest with
        | nil => simp [seqValid.checkPairs]
        | cons b bs =>
          rw [List.isChain_cons_cons, ← hcheck_step a b, ih]
          simp only [List.map_cons, seqValid.checkPairs]
          cases (if eAt a.1 != 0 then (((eAt a.1 - 1) >>> b.1) &&& 1) == 0 else hasEdgeC a.1 b.1) <;> simp
    dsimp only [W, Set.mem_setOf_eq, seqValid]
    rw [Bool.and_eq_true, hcov, ← hch]
    exact ⟨fun hh => hh.2.2, fun hh => ⟨hnd, hne, hh⟩⟩
  let P_pos : List ℕ → Bool := fun s =>
    seqValid eAt s && (eAt (s.getLastD 0) != 0) && (s.headD 0 < 3)
  let P_neg : List ℕ → Bool := fun s =>
    seqValid eAt s && !(eAt (s.getLastD 0) != 0) && (s.length ≥ 2) && (s.getLastD 0 < 3)
  have hheadD : ∀ {l : List (Fin 4)} {a : Fin 4}, l.head? = some a → (l.map Fin.val).headD 0 = a.1 := by
    intro l a h; cases l with | nil => simp at h | cons x xs => simp at h; subst h; rfl
  have hlastD : ∀ {l : List (Fin 4)} {b : Fin 4}, l.getLast? = some b → (l.map Fin.val).getLastD 0 = b.1 := by
    intro l b h
    have hne : l ≠ [] := fun e => by simp [e] at h
    have hm : (l.map Fin.val).getLast? = some b.1 := by rw [List.getLast?_map, h]; rfl
    rw [list_getLastD_eq_getLast?, hm]; rfl
  have hpos_card : ({l ∈ W | ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ a ≠ 3 ∧ (u b).isSome}).ncard =
      (allPerms4.filter P_pos).length := by
    let S := (allPerms4.filter P_pos).toFinset
    have hS_card : S.card = (allPerms4.filter P_pos).length :=
      List.toFinset_card_of_nodup (allPerms4_nodup.filter _)
    rw [← hS_card, ← Set.ncard_coe_finset S]
    refine Set.ncard_congr (fun l _ => l.map Fin.val) ?_ ?_ ?_
    · intro l hl
      rcases hl with ⟨hlW, a, b, ha, hb, ha3, hub⟩
      have hnd := hlW.1; have hne := hlW.2.1
      have hmem : l.map Fin.val ∈ allPerms4 :=
        mem_allPerms4_of_nodup (hnd.map Fin.val_injective) (by simp [hne])
          (fun x hx => by rcases List.mem_map.1 hx with ⟨y, _, rfl⟩; exact y.2)
      have hval : seqValid eAt (l.map Fin.val) = true := (hvalid_iff l hnd hne).1 hlW
      have ha_lt : a.1 < 3 := by
        have h4 := a.2; have hne3 : a.1 ≠ 3 := fun e => ha3 (Fin.ext e); omega
      simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_filter, P_pos, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨hmem, ⟨hval, ?_⟩, ?_⟩
      · rw [hlastD hb, heAt_nz b]; exact hub
      · rw [hheadD ha]; exact ha_lt
    · intro l₁ l₂ _ _ heq; exact list_map_fin_val_inj heq
    · intro s hs
      simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_filter, P_pos, Bool.and_eq_true,
        decide_eq_true_eq] at hs
      obtain ⟨hs_mem, ⟨hval, hlast_nz⟩, hhd3⟩ := hs
      obtain ⟨hs_nd, hs_ne, hs_lt⟩ := mem_allPerms4_props hs_mem
      let l : List (Fin 4) := s.pmap Fin.mk hs_lt
      have hmap : l.map Fin.val = s := by unfold l; rw [List.map_pmap, List.pmap_eq_self]; exact fun _ _ => rfl
      have hl_nd : l.Nodup := List.Nodup.of_map Fin.val (by rw [hmap]; exact hs_nd)
      have hl_ne : l ≠ [] := fun e => hs_ne (by rw [← hmap, e]; rfl)
      have hlW : l ∈ W := (hvalid_iff l hl_nd hl_ne).2 (by rw [hmap]; exact hval)
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (List.head?_eq_none_iff.not.2 hl_ne)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2 hl_ne)
      have ha3 : a ≠ 3 := by
        intro e; subst e; have := hheadD ha; rw [hmap] at this; omega
      have hub : (u b).isSome = true := by
        rw [← heAt_nz b, ← hlastD hb, hmap]; exact hlast_nz
      exact ⟨l, ⟨hlW, a, b, ha, hb, ha3, hub⟩, hmap⟩
  have hneg_card : ({l ∈ W | ∃ b, l.getLast? = some b ∧ 2 ≤ l.length ∧ b ≠ 3 ∧ u b = none}).ncard =
      (allPerms4.filter P_neg).length := by
    let S := (allPerms4.filter P_neg).toFinset
    have hS_card : S.card = (allPerms4.filter P_neg).length :=
      List.toFinset_card_of_nodup (allPerms4_nodup.filter _)
    rw [← hS_card, ← Set.ncard_coe_finset S]
    refine Set.ncard_congr (fun l _ => l.map Fin.val) ?_ ?_ ?_
    · intro l hl
      rcases hl with ⟨hlW, b, hb, hlen, hb3, hub⟩
      have hnd := hlW.1; have hne := hlW.2.1
      have hmem : l.map Fin.val ∈ allPerms4 :=
        mem_allPerms4_of_nodup (hnd.map Fin.val_injective) (by simp [hne])
          (fun x hx => by rcases List.mem_map.1 hx with ⟨y, _, rfl⟩; exact y.2)
      have hval : seqValid eAt (l.map Fin.val) = true := (hvalid_iff l hnd hne).1 hlW
      have hb_lt : b.1 < 3 := by
        have h4 := b.2; have hne3 : b.1 ≠ 3 := fun e => hb3 (Fin.ext e); omega
      simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_filter, P_neg, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, List.length_map]
      refine ⟨hmem, ⟨⟨hval, ?_⟩, hlen⟩, ?_⟩
      · rw [hlastD hb, heAt_nz b, hub]; rfl
      · rw [hlastD hb]; exact hb_lt
    · intro l₁ l₂ _ _ heq; exact list_map_fin_val_inj heq
    · intro s hs
      simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_filter, P_neg, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at hs
      obtain ⟨hs_mem, ⟨⟨hval, hlast_z⟩, hlen⟩, hlst3⟩ := hs
      obtain ⟨hs_nd, hs_ne, hs_lt⟩ := mem_allPerms4_props hs_mem
      let l : List (Fin 4) := s.pmap Fin.mk hs_lt
      have hmap : l.map Fin.val = s := by unfold l; rw [List.map_pmap, List.pmap_eq_self]; exact fun _ _ => rfl
      have hl_nd : l.Nodup := List.Nodup.of_map Fin.val (by rw [hmap]; exact hs_nd)
      have hl_ne : l ≠ [] := fun e => hs_ne (by rw [← hmap, e]; rfl)
      have hlW : l ∈ W := (hvalid_iff l hl_nd hl_ne).2 (by rw [hmap]; exact hval)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2 hl_ne)
      have hb3 : b ≠ 3 := by
        intro e; subst e; have := hlastD hb; rw [hmap] at this; omega
      have hub : u b = none := by
        have hnz : (u b).isSome = false := by rw [← heAt_nz b, ← hlastD hb, hmap]; exact hlast_z
        cases h : u b with | none => rfl | some _ => rw [h] at hnz; cases hnz
      have hlen_l : 2 ≤ l.length := by rw [← List.length_map (f := Fin.val), hmap]; exact hlen
      exact ⟨l, ⟨hlW, b, hb, hlen_l, hb3, hub⟩, hmap⟩
  rw [hpos_card, hneg_card]
  unfold rawBaseScore starSumSpec starCoefSpec
  rw [foldl_seqStep_eq_sum, foldl_seqStep_eq_sum, foldl_seqStep_eq_sum]
  simp only [zero_add]
  have hsum_step : ∀ (xs : List (List ℕ)), (∀ s ∈ xs, ∀ x ∈ s, x < 4) →
      ((xs.filter P_pos).length : ℤ) - ((xs.filter P_neg).length : ℤ) =
        (xs.map fun s => seqStep eAt 0 0 s).sum +
        (xs.map fun s => seqStep eAt 1 0 s).sum +
        (xs.map fun s => seqStep eAt 2 0 s).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons s ss ih =>
      have hs4 : ∀ x ∈ s, x < 4 := hxs s List.mem_cons_self
      have hih := ih (fun r hr => hxs r (List.mem_cons_of_mem _ hr))
      have hterm : ((if P_pos s then 1 else 0 : ℕ) : ℤ) - ((if P_neg s then 1 else 0 : ℕ) : ℤ) =
          seqStep eAt 0 0 s + seqStep eAt 1 0 s + seqStep eAt 2 0 s := by
        have hhd4 : s.headD 0 < 4 := by
          cases s with | nil => decide | cons a as => exact hs4 a (by simp)
        have hlst4 : s.getLastD 0 < 4 := by
          rw [list_getLastD_eq_getLast?]
          cases hl : s.getLast? with
          | none => exact Nat.zero_lt_succ _
          | some z => exact hs4 _ (List.mem_of_getLast? hl)
        by_cases hval : seqValid eAt s = true
        · by_cases hocc : (eAt (s.getLastD 0) != 0) = true
          · simp only [P_pos, P_neg, seqStep, hval, hocc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.true_and, Bool.false_and, Nat.cast_zero, sub_zero]
            rcases (show s.headD 0 = 0 ∨ s.headD 0 = 1 ∨ s.headD 0 = 2 ∨ s.headD 0 = 3 by omega)
              with h | h | h | h <;> rw [h] <;> decide
          · by_cases hlen : 2 ≤ s.length
            · rcases (show s.getLastD 0 = 0 ∨ s.getLastD 0 = 1 ∨ s.getLastD 0 = 2 ∨ s.getLastD 0 = 3 by omega)
                with h | h | h | h <;>
                simp only [P_pos, P_neg, seqStep, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Bool.eq_false_iff.mpr hocc, Bool.not_false, Bool.true_and, Bool.false_and] <;> rw [h] <;> simp [hlen]
            · simp only [P_pos, P_neg, seqStep, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Bool.eq_false_iff.mpr hocc, Bool.not_false, Bool.true_and, Bool.false_and]
              simp [hlen]
        · simp [P_pos, P_neg, seqStep, hval]
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : P_pos s <;> cases hn : P_neg s <;>
        simp only [hp, hn, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hterm ⊢ <;> omega
  rw [hsum_step allPerms4 (fun s hs => (mem_allPerms4_props hs).2.2)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
private theorem coeff0 (t h0 : ℕ) (ht : t < 390625) (hh0 : h0 < 4) :
    let tf : Fin 390625 := ⟨t, ht⟩
    let rf : Fin 4 := ⟨h0, hh0⟩
    ∀ w : Fin 390625,
    ((if ∃ m, decodeU w rf = some (true, m) ∧ update (decodeU w) rf none = decodeU tf then 1 else 0) +
      c4F fun i => i ≠ rf ∧ (decodeU w i).isSome ∧ ∃ q m, decodeU w rf = some (q, m) ∧
        update (update (decodeU w) rf none) i (some (false, m)) = decodeU tf) =
    flagCInvBound t h0 0 w.1 := by
  intro tf rf w
  unfold flagCInvBound
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  · cases hdec : decDigit h0 (digitAt w.1 h0) with
    | none =>
      have hno : ¬ ∃ m, decodeU w rf = some (true, m) ∧ update (decodeU w) rf none = decodeU tf := by
        rintro ⟨m, hm, _⟩; rw [decodeU_eq_some_iff] at hm; change decDigit h0 (digitAt w.1 h0) = _ at hm; rw [hdec] at hm; cases hm
      rw [if_neg hno] <;> rfl
    | some qm =>
      rcases qm with ⟨q, m⟩
      cases q with
      | false =>
        have hno : ¬ ∃ m', decodeU w rf = some (true, m') ∧ update (decodeU w) rf none = decodeU tf := by
          rintro ⟨m', hm', _⟩; rw [decodeU_eq_some_iff] at hm'; change decDigit h0 (digitAt w.1 h0) = _ at hm'; rw [hdec] at hm'; simp at hm'
        rw [if_neg hno] <;> rfl
      | true =>
        have hm16 : m < 16 := decDigit_snd_lt_16 hh0 (digitAt_lt_25 w.1 h0) hdec
        have hiff : (∃ m', decodeU w rf = some (true, m') ∧ update (decodeU w) rf none = decodeU tf) ↔
            setDigit w.1 h0 0 = t := by
          constructor
          · rintro ⟨m', _, hupd⟩
            rw [← decodeU_setDigit_zero w rf] at hupd
            exact congrArg Fin.val (decodeU_inj hupd)
          · intro heq
            refine ⟨⟨m, hm16⟩, (decodeU_eq_some_iff w rf true ⟨m, hm16⟩).2 hdec, ?_⟩
            rw [← decodeU_setDigit_zero w rf]
            exact congrArg decodeU (Fin.ext heq)
        simp only [beq_iff_eq, hiff]
  · have hfilt_i : ∀ i : Fin 4,
        (i ≠ rf ∧ (decodeU w i).isSome ∧ ∃ q m, decodeU w rf = some (q, m) ∧
          update (update (decodeU w) rf none) i (some (false, m)) = decodeU tf) ↔
        ((!(i.1 == h0) && digitAt w.1 i.1 != 0 &&
          match decDigit h0 (digitAt w.1 h0) with
          | some (_, m) => setDigit (setDigit w.1 h0 0) i.1 (m + 1) == t
          | none => false) = true) := by
      intro i
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne]
      have hne_iff : i ≠ rf ↔ i.1 ≠ h0 := ⟨fun h e => h (Fin.ext e), fun h e => h (congrArg Fin.val e)⟩
      rw [hne_iff, decodeU_isSome_iff]
      cases hdec : decDigit h0 (digitAt w.1 h0) with
      | none =>
        simp only [Bool.false_eq_true, and_false, iff_false, not_and, not_exists]
        intro _ _ q m hm _; rw [decodeU_eq_some_iff] at hm; change decDigit h0 (digitAt w.1 h0) = _ at hm; rw [hdec] at hm; cases hm
      | some qm =>
        rcases qm with ⟨q, m⟩
        have hm16 : m < 16 := decDigit_snd_lt_16 hh0 (digitAt_lt_25 w.1 h0) hdec
        simp only [beq_iff_eq]
        constructor
        · rintro ⟨hne, hdig, q', m', hm', hupd⟩
          rw [decodeU_eq_some_iff] at hm'; change decDigit h0 (digitAt w.1 h0) = _ at hm'; rw [hdec] at hm'
          simp only [Option.some.injEq, Prod.mk.injEq] at hm'
          rcases hm' with ⟨rfl, hm_eq⟩
          have hm_fin : m' = ⟨m, hm16⟩ := Fin.ext hm_eq.symm
          subst hm_fin
          rw [← decodeU_setDigit_zero w rf, ← decodeU_setDigit_ns _ i ⟨m, hm16⟩] at hupd
          exact ⟨⟨hne, hdig⟩, congrArg Fin.val (decodeU_inj hupd)⟩
        · rintro ⟨⟨hne, hdig⟩, hset⟩
          refine ⟨hne, hdig, q, ⟨m, hm16⟩, (decodeU_eq_some_iff w rf q ⟨m, hm16⟩).2 hdec, ?_⟩
          rw [← decodeU_setDigit_zero w rf, ← decodeU_setDigit_ns _ i ⟨m, hm16⟩]
          exact congrArg decodeU (Fin.ext hset)
    unfold c4F
    rw [Finset.card_filter, Fin.sum_univ_four]
    have len4 (p : ℕ → Bool) :
        ([0, 1, 2, 3].filter p).length =
          (if p 0 then 1 else 0) + (if p 1 then 1 else 0) +
          (if p 2 then 1 else 0) + (if p 3 then 1 else 0) := by
      simp only [List.filter_cons, List.filter_nil]
      cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> rfl
    rw [len4]
    simp only [hfilt_i, Nat.add_assoc] <;> rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
private theorem coeff1 (t h0 i1 : ℕ) (ht : t < 390625) (hh0 : h0 < 4)
    (hip_lt : i1 - 1 < 4) (hi0 : i1 ≠ 0) (hne_ip : i1 - 1 ≠ h0) :
    let tf : Fin 390625 := ⟨t, ht⟩
    let rf : Fin 4 := ⟨h0, hh0⟩
    let pf : Fin 4 := ⟨i1 - 1, hip_lt⟩
    ∀ w : Fin 390625,
    (if (decodeU w pf).isSome ∧ ∃ m', decodeU w rf = some (true, m') ∧
        update (update (decodeU w) rf none) pf (some (false, m')) = decodeU tf then 1 else 0) =
    flagCInvBound t h0 i1 w.1 := by
  intro tf rf pf w
  have hb_i1 : (i1 == 0) = false := beq_eq_false_iff_ne.2 hi0
  unfold flagCInvBound
  simp only [hb_i1, Bool.false_eq_true, ↓reduceIte]
  have hne_b : (!(i1 - 1 == h0)) = true := by simp [hne_ip]
  cases hdec : decDigit h0 (digitAt w.1 h0) with
  | none =>
    have hno : ¬ ((decodeU w pf).isSome ∧ ∃ m', decodeU w rf = some (true, m') ∧
        update (update (decodeU w) rf none) pf (some (false, m')) = decodeU tf) := by
      rintro ⟨_, m', hm', _⟩; rw [decodeU_eq_some_iff] at hm'; change decDigit h0 (digitAt w.1 h0) = _ at hm'; rw [hdec] at hm'; cases hm'
    rw [if_neg hno] <;> rfl
  | some qm =>
    rcases qm with ⟨q, m'⟩
    cases q with
    | false =>
      have hno : ¬ ((decodeU w pf).isSome ∧ ∃ m'', decodeU w rf = some (true, m'') ∧
          update (update (decodeU w) rf none) pf (some (false, m'')) = decodeU tf) := by
        rintro ⟨_, m'', hm'', _⟩; rw [decodeU_eq_some_iff] at hm''; change decDigit h0 (digitAt w.1 h0) = _ at hm''; rw [hdec] at hm''; simp at hm''
      rw [if_neg hno] <;> rfl
    | true =>
      have hm'16 : m' < 16 := decDigit_snd_lt_16 hh0 (digitAt_lt_25 w.1 h0) hdec
      have hiff : ((decodeU w pf).isSome ∧ ∃ m'', decodeU w rf = some (true, m'') ∧
          update (update (decodeU w) rf none) pf (some (false, m'')) = decodeU tf) ↔
          ((!(i1 - 1 == h0) && digitAt w.1 (i1 - 1) != 0 &&
            setDigit (setDigit w.1 h0 0) (i1 - 1) (m' + 1) == t) = true) := by
        simp only [hne_b, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
          decodeU_isSome_iff]
        constructor
        · rintro ⟨hdig, m'', hm'', hupd⟩
          rw [decodeU_eq_some_iff] at hm''; change decDigit h0 (digitAt w.1 h0) = _ at hm''; rw [hdec] at hm''
          simp only [Option.some.injEq, Prod.mk.injEq] at hm''
          have hm_fin : m'' = ⟨m', hm'16⟩ := Fin.ext hm''.2.symm
          subst hm_fin
          rw [← decodeU_setDigit_zero w rf, ← decodeU_setDigit_ns _ pf ⟨m', hm'16⟩] at hupd
          exact ⟨hdig, congrArg Fin.val (decodeU_inj hupd)⟩
        · rintro ⟨hdig, hset⟩
          refine ⟨hdig, ⟨m', hm'16⟩, (decodeU_eq_some_iff w rf true ⟨m', hm'16⟩).2 hdec, ?_⟩
          rw [← decodeU_setDigit_zero w rf, ← decodeU_setDigit_ns _ pf ⟨m', hm'16⟩]
          exact congrArg decodeU (Fin.ext hset)
      simp only [hiff]

private def Valid (u : U4) : Prop := ∀ i m, u i = some (true, m) → btF m i = 1

private theorem valid_decode (t : Fin 390625) : Valid (decodeU t) := by
  intro i m hm
  have hd := decDigit_some_true' ((decodeU_eq_some_iff t i true m).1 hm)
  unfold btF
  rw [hd.2, ← Nat.and_one_is_mod]
  exact smask_bit_self i.2 (by have := digitAt_lt_25 t.1 i.1; omega)

private noncomputable def counts {n : ℕ} {adj : Fin n → Fin n → Prop}
    (C : Heads.TypeC adj) (u : U4) : ℕ :=
  if Valid u then X_flagC C (encodeU u) else 0

private theorem counts_decode {n : ℕ} {adj : Fin n → Fin n → Prop}
    (C : Heads.TypeC adj) (t : Fin 390625) : counts C (decodeU t) = X_flagC C t := by
  rw [counts, if_pos (valid_decode t), encodeU_decodeU]

private def sing (u : U4) (i : Fin 4) : Option (Fin 16) :=
  match u i with
  | some (true, m) => some m
  | _ => none

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
private theorem sing_perm (u v : U4)
    (hs : ∀ m, c4F (fun i => u i = some (true, m)) = c4F (fun i => v i = some (true, m))) :
    List.Perm [sing u 0, sing u 1, sing u 2, sing u 3] [sing v 0, sing v 1, sing v 2, sing v 3] := by
  let ct := fun w x => c4F (fun i => sing w i = x)
  have hsome : ∀ m, ct u (some m) = ct v (some m) := by
    have he : ∀ (w : U4) i m, sing w i = some m ↔ w i = some (true, m) := by
      intro w i m
      unfold sing
      cases w i with
      | none => simp
      | some p => rcases p with ⟨b, a⟩; cases b <;> simp
    intro m
    simp only [ct, he]
    exact hs m
  have hct' : ∀ w x, ct w x = (Finset.univ.filter fun i => sing w i = x).card := by
    intro w x
    unfold ct c4F
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter]
  have total : ∀ w, ct w none + ∑ m, ct w (some m) = 4 := by
    intro w
    rw [← Fintype.sum_option (ct w)]
    have h := Finset.sum_fiberwise Finset.univ (sing w) (fun _ => (1 : ℕ))
    simp_rw [hct']
    simpa using h
  have hall : ∀ x, ct u x = ct v x := by
    rintro (_ | m)
    · have hu := total u
      simp only [hsome] at hu
      exact Nat.add_right_cancel (hu.trans (total v).symm)
    · exact hsome m
  have hct : ∀ w x, ct w x = [sing w 0, sing w 1, sing w 2, sing w 3].count x := by
    intro w x
    rw [hct', Finset.card_filter, Fin.sum_univ_four]
    simp [List.count_cons, beq_iff_eq, add_assoc, add_left_comm, add_comm]
  apply List.perm_iff_count.mpr
  intro x
  rw [← hct, ← hct, hall]

private def nsDigit (w : U4) (i : Fin 4) : ℕ :=
  let d := digitAt (encodeU w).1 i.1
  if 1 ≤ d && d ≤ 16 then d else 0

private def sDigit (w : U4) (i : Fin 4) : ℕ :=
  let d := digitAt (encodeU w).1 i.1
  if d ≥ 17 then smask i.1 (d - 17) + 1 else 17

private theorem ns_spec (w : U4) (i : Fin 4) :
    nsDigit w i = match w i with
      | some (false, m) => m.1 + 1
      | _ => 0 := by
  unfold nsDigit
  rw [digitAt_encodeU]
  cases w i with
  | none => rfl
  | some p =>
    rcases p with ⟨b, m⟩
    cases b
    · simp [encOpt, show m.1 + 1 ≤ 16 by omega]
    · simp [encOpt, show ¬ 17 + smaskIdx i.1 m.1 ≤ 16 by omega]

private theorem s_spec (w : U4) (hw : Valid w) (i : Fin 4) :
    sDigit w i = (sing w i).elim 17 (fun m => m.1 + 1) := by
  unfold sDigit sing
  rw [digitAt_encodeU]
  cases h : w i with
  | none => rfl
  | some p =>
    rcases p with ⟨b, m⟩
    cases b
    · simp [encOpt, show ¬ m.1 + 1 ≥ 17 by omega, Option.elim]
    · have hb : ((m.1 >>> i.1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; exact hw i m h
      simp [encOpt, show 17 + smaskIdx i.1 m.1 ≥ 17 by omega,
        show 17 + smaskIdx i.1 m.1 - 17 = smaskIdx i.1 m.1 by omega,
        smask_smaskIdx i.2 m.2 hb, Option.elim]

private theorem sorted4_eq (a b c d e f g h : ℕ)
    (hp : List.Perm [a,b,c,d] [e,f,g,h]) : sort4 a b c d = sort4 e f g h := by
  have sorted : ∀ x y z t : ℕ, let q := sort4 x y z t;
      [q.1, q.2.1, q.2.2.1, q.2.2.2].Pairwise (· ≤ ·) := by
    intro x y z t q
    obtain ⟨h1, h2, h3⟩ : q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.2.2.2 := sort4_sorted x y z t
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun z hz => by rcases hz with rfl | rfl | rfl <;> [exact h1; exact h1.trans h2; exact h1.trans (h2.trans h3)],
      fun z hz => by rcases hz with rfl | rfl <;> [exact h2; exact h2.trans h3],
      fun z hz => by rcases hz with rfl; exact h3, fun _ h => h.elim, List.Pairwise.nil⟩
  have hl := perm_sorted_eq ((sort4_perm a b c d).trans (hp.trans (sort4_perm e f g h).symm))
    (sorted a b c d) (sorted e f g h)
  simp only [List.cons.injEq, and_true] at hl
  ext <;> [exact hl.1; exact hl.2.1; exact hl.2.2.1; exact hl.2.2.2]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
private theorem group_eq (u v : U4) (hu : Valid u) (hv : Valid v)
    (hn : ∀ i m, u i = some (false, m) ↔ v i = some (false, m))
    (hs : ∀ m, c4F (fun i => u i = some (true, m)) = c4F (fun i => v i = some (true, m))) :
    groupCode (encodeU u).1 = groupCode (encodeU v).1 := by
  have hn' : ∀ i, nsDigit u i = nsDigit v i := by
    intro i
    rw [ns_spec, ns_spec]
    specialize hn i
    rcases hu' : u i with _ | ⟨_ | _, m⟩ <;>
      rcases hv' : v i with _ | ⟨_ | _, m'⟩ <;> simp [hu', hv'] at hn ⊢ <;> grind
  have hp : List.Perm [sDigit u 0, sDigit u 1, sDigit u 2, sDigit u 3]
      [sDigit v 0, sDigit v 1, sDigit v 2, sDigit v 3] := by
    simp only [s_spec u hu, s_spec v hv]
    exact (sing_perm u v hs).map (fun x => x.elim 17 (fun m => m.1 + 1))
  let pack := fun (q : ℕ × ℕ × ℕ × ℕ) =>
    let p := fun x : ℕ => if x == 17 then 0 else x
    p q.1 + 17 * (p q.2.1 + 17 * (p q.2.2.1 + 17 * p q.2.2.2))
  let code := fun w => nsDigit w 0 + 17 * (nsDigit w 1 + 17 * (nsDigit w 2 + 17 * nsDigit w 3)) +
    83521 * pack (sort4 (sDigit w 0) (sDigit w 1) (sDigit w 2) (sDigit w 3))
  change code u = code v
  dsimp only [code]
  rw [hn' 0, hn' 1, hn' 2, hn' 3, sorted4_eq _ _ _ _ _ _ _ _ hp]

end OMA.Reid.Four.FlagC

section Solution
open Classical Finset Function
open OMA.Reid.Four OMA.Reid.M2 OMA.Reid.Four.FlagCKernel OMA.Reid.Four.FlagC

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H1_R1.H1 := by
  intro n R hirr htour v h hv hout hind hd
  let C : Heads.TypeC R := {
    irr := hirr
    tour := htour
    v := v
    h := h
    hv := hv
    out := hout
    induced := fun i j => (hind i j).trans ((hasEdgeC_iff_eCF i j).symm.trans (hasEdgeC_iff_edgeC i j)) }
  have hc : ∀ i, (if i = 3 then 4 else 3) ≤ C.outletCount i := by
    intro i
    have he : C.outlets i = Finset.univ.filter fun x => x ∉ insert v (univ.image h) ∧ R (h i) x := by
      ext x
      rw [C.mem_outlets_iff, Finset.mem_filter, and_iff_right (Finset.mem_univ _)] <;> rfl
    unfold Heads.Star4.outletCount
    rw [he]
    exact hd i
  have h6 := flagC_h6 C (hc 0) (hc 1) (hc 2) (hc 3)
  have hsupp : ∀ u : U4, (∃ i m, u i = some (true, m) ∧ btF m i = 0) → counts C u = 0 := by
    rintro u ⟨i, m, hm, hb⟩
    rw [counts, if_neg (fun hv => Nat.zero_ne_one (hb.symm.trans (hv i m hm)))]
  refine ⟨counts C, hsupp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← decodeU_zero, counts_decode, flagC_hX_grp, show groupCode (0 : Fin 390625).1 = 0 by decide]
    exact flagC_hX_empty C
  · intro u w hu hw hn hs
    change Valid u at hu
    change Valid w at hw
    rw [counts, counts, if_pos hu, if_pos hw]
    exact flagC_group_card_eq C (group_eq u w hu hw hn (fun m => by
      convert hs m using 1 <;> (unfold c4F; congr 1; ext i; simp)))
  · intro u r hur b hb
    by_cases hu : Valid u
    · let t := encodeU u
      have he : decodeU t = u := decodeU_encodeU u hu
      have hd0 := (decodeU_eq_none_iff t r).1 (he.symm ▸ hur)
      have hh := h6 t.1 r.1 0 t.2 r.2 (by decide) hd0 (by simp)
      have hb' : budgetAt t.1 r.1 = b := by
        dsimp only [b]; rw [budgetAt_eq_c4, he]; unfold c4F btF; congr 2; ext j; simp
      rw [sum_U_eq_sum_fin _ (fun w hw => by rw [hsupp w hw, Nat.mul_zero])]
      rw [← hb', ← he, counts_decode]
      simp only [beq_self_eq_true, ↓reduceIte] at hh
      refine hh.trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
      rw [counts_decode, ← coeff0 t.1 r.1 t.2 r.2 w]
      simp only [Fin.eta]; congr 1; congr 1; unfold c4F; congr 1; ext i; simp
    · rw [counts, if_neg hu, Nat.mul_zero]
      exact Nat.zero_le _
  · intro u r p m hur hne hup hbit
    by_cases hu : Valid u
    · let t := encodeU u
      have he : decodeU t = u := decodeU_encodeU u hu
      have hd0 := (decodeU_eq_none_iff t r).1 (he.symm ▸ hur)
      have hp := (decodeU_eq_some_iff t p false m).1 (he.symm ▸ hup)
      have hpr : p.1 + 1 - 1 ≠ r.1 := fun e => hne (Fin.ext e)
      have hh := h6 t.1 r.1 (p.1 + 1) t.2 r.2 (by omega) hd0
        (fun _ => ⟨hpr, m.1, hp, by rw [Nat.and_one_is_mod]; exact hbit⟩)
      rw [sum_U_eq_sum_fin _ (fun w hw => by rw [hsupp w hw, Nat.mul_zero])]
      rw [← he, counts_decode]
      simp only [show (p.1 + 1 == 0) = false by simp, Bool.false_eq_true, ↓reduceIte, Nat.one_mul] at hh
      refine hh.trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
      rw [counts_decode, ← coeff1 t.1 r.1 (p.1 + 1) t.2 r.2 p.2 (by omega) hpr w] <;> rfl
    · rw [counts, if_neg hu]
      exact Nat.zero_le _
  · rw [Fin.sum_univ_three]
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < 36 by decide)
    refine le_trans (le_of_eq ?_) (flagC_h5 C)
    rw [sum_U_eq_sum_fin _ (fun u hu => by rw [hsupp u hu]; simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [counts_decode, ← walkScore_eq_rawBaseScore t, mul_left_comm] <;> rfl

end Solution
