import OMAReductions.R_opg_adams_conjecture_R3_H2_R1
import Mathlib

/-!
# Exact Arc-Connectivity 4 (`λ = 4`) Structural Reduction to Three Star-4 Regimes

Reduces `OMA.R_opg_adams_conjecture_R3_H2_R1.H1` (exact arc-connectivity `λ = 4`) to three
singleton 4-out-cut (`Star4`) regimes via:
- the path-difference gain identity and converse tournament duality;
- local endpoint-degree bounds, the no-bypass swap, and the unrestricted fork injection
  eliminating every two-sided 4-cut (`|Y| ≥ 2` and `|Yᶜ| ≥ 2`);
- classification of all 64 tournaments on 4 out-neighbours into a source (handled by the source
  lemma), `TypeC` (directed triangle beating a sink), or `TypeQ` (strong 4-tournament);
- outlet-count floors and `TypeC` cyclic rotation.

The three resulting obligations are:
- `H1`: `TypeC` with triangle outlet counts `≥ 3` and sink outlet count `≥ 4` (`FlagC`);
- `H2`: `TypeQ` with all four outlet counts `≥ 4` (`DenseQ`);
- `H3`: the named-outlet regimes (`TypeC` with `d₀ = 2`, `TypeQ` with `d₀ = 2 ∨ d₁ = 2`,
  and `TypeQ` with all `dᵢ ≥ 3` and some `dₛ = 3`).
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2

open Classical
open OMA.S_opg_adams_conjecture (cycles reverse)

private def outArcs {n : ℕ} (adj : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {p | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}




/-!
# Gain bridge for Adam's conjecture on tournaments

Reversing the arc `a -> b` of a tournament changes the number of directed cycles by the number of
simple paths from `b` to `a` minus the number of simple paths of length at least two from `a`
to `b`. The main results are `gain_identity` and `decrease_of_paths`.
-/



/-! ## Simple directed paths -/

/-- The simple directed paths from `x` to `y` in the digraph `adj`: the duplicate-free vertex
lists that start at `x`, end at `y`, and have every pair of consecutive vertices adjacent
(`List.IsChain` is the current name of `List.Chain'`). -/
private def pathSet {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : Set (List (Fin n)) :=
  {l | l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y}

/-- The number of simple directed paths from `x` to `y`. -/
private noncomputable def pathCount {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : ℕ :=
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

/-! ## Further path API -/

/-- The only path from a vertex to itself is the one-vertex list. -/
theorem pathSet_self (adj : Fin n → Fin n → Prop) (x : Fin n) : pathSet adj x x = {[x]} := by
  ext l
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnd, _, hh, hlast⟩
    obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
    rcases t with _ | ⟨z, t⟩
    · rfl
    · exfalso
      rw [List.getLast?_cons_cons] at hlast
      exact (List.nodup_cons.1 hnd).1 (List.mem_of_getLast? hlast)
  · rintro rfl
    exact ⟨List.nodup_singleton x, List.isChain_singleton x, rfl, rfl⟩

theorem pathCount_self (adj : Fin n → Fin n → Prop) (x : Fin n) : pathCount adj x x = 1 := by
  rw [pathCount, pathSet_self, Set.ncard_singleton]

/-- Splitting the paths from `x` to `y` by their first arc `x -> z`. -/
theorem pathSet_eq_iUnion_first (adj : Fin n → Fin n → Prop) (x y : Fin n) (hxy : x ≠ y) :
    pathSet adj x y = ⋃ z, List.cons x '' {l | l ∈ pathSet adj z y ∧ x ∉ l ∧ adj x z} := by
  ext l
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨hnd, hch, hh, hlast⟩
    obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
    rcases t with _ | ⟨z, t⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd hlast hxy
    · rw [List.getLast?_cons_cons] at hlast
      rw [List.isChain_cons_cons] at hch
      exact ⟨z, z :: t, ⟨⟨(List.nodup_cons.1 hnd).2, hch.2, rfl, hlast⟩,
        (List.nodup_cons.1 hnd).1, hch.1⟩, rfl⟩
  · rintro ⟨z, l, ⟨⟨hnd, hch, hh, hlast⟩, hx, hxz⟩, rfl⟩
    obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
    refine ⟨List.nodup_cons.2 ⟨hx, hnd⟩, List.isChain_cons_cons.2 ⟨hxz, hch⟩, rfl, ?_⟩
    rw [List.getLast?_cons_cons]
    exact hlast

/-- First-step form, with the adjacency `x -> z` as a condition inside each term. -/
theorem pathCount_eq_sum_first' (adj : Fin n → Fin n → Prop) (x y : Fin n) (hxy : x ≠ y) :
    pathCount adj x y = ∑ z, {l | l ∈ pathSet adj z y ∧ x ∉ l ∧ adj x z}.ncard := by
  rw [pathCount, pathSet_eq_iUnion_first adj x y hxy, Set.ncard_iUnion_of_finite,
    finsum_eq_sum_of_fintype]
  · exact Finset.sum_congr rfl fun z _ => Set.ncard_image_of_injective _ List.cons_injective
  · intro z
    exact ((pathSet_finite adj z y).subset fun l hl => hl.1).image _
  · intro z z' hzz'
    show Disjoint _ _
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨l, ⟨⟨_, _, hh, _⟩, _⟩, rfl⟩ ⟨l', ⟨⟨_, _, hh', _⟩, _⟩, heq⟩
    apply hzz'
    have hl : l' = l := List.cons_injective heq
    rw [hl, hh] at hh'
    exact Option.some.inj hh'

/-- First-step form: for `x` different from `y`, the paths from `x` to `y` are counted by the
out-neighbour `z` of `x` they visit second, each contributing the paths from `z` to `y` that
avoid `x`. -/
theorem pathCount_eq_sum_first (adj : Fin n → Fin n → Prop) [DecidableRel adj] (x y : Fin n)
    (hxy : x ≠ y) :
    pathCount adj x y =
      ∑ z ∈ Finset.univ.filter (fun z => adj x z), {l | l ∈ pathSet adj z y ∧ x ∉ l}.ncard := by
  rw [pathCount_eq_sum_first' adj x y hxy, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · congr 1
    ext l
    exact ⟨fun hl => ⟨hl.1, hl.2.1⟩, fun hl => ⟨hl.1, hl.2, h⟩⟩
  · have hempty : {l | l ∈ pathSet adj z y ∧ x ∉ l ∧ adj x z} = (∅ : Set (List (Fin n))) :=
      Set.eq_empty_of_forall_notMem fun l hl => h hl.2.2
    rw [hempty, Set.ncard_empty]

/-- Reversing a path gives a path of the converse digraph. -/
theorem reverse_mem_pathSet_iff (adj : Fin n → Fin n → Prop) (x y : Fin n) (l : List (Fin n)) :
    l.reverse ∈ pathSet (fun u v => adj v u) y x ↔ l ∈ pathSet adj x y := by
  show (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [List.nodup_reverse, List.isChain_reverse, List.head?_reverse, List.getLast?_reverse]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩⟩

theorem pathCount_flip (adj : Fin n → Fin n → Prop) (x y : Fin n) :
    pathCount (fun u v => adj v u) y x = pathCount adj x y := by
  have h : pathSet (fun u v => adj v u) y x = List.reverse '' pathSet adj x y := by
    ext l
    constructor
    · intro hl
      refine ⟨l.reverse, (reverse_mem_pathSet_iff adj x y l.reverse).1 ?_, List.reverse_reverse l⟩
      rw [List.reverse_reverse]
      exact hl
    · rintro ⟨l, hl, rfl⟩
      exact (reverse_mem_pathSet_iff adj x y l).2 hl
  rw [pathCount, pathCount, h, Set.ncard_image_of_injective _ List.reverse_injective]

theorem ncard_avoid_flip (adj : Fin n → Fin n → Prop) (w x y : Fin n) (P : Prop) :
    {l | l ∈ pathSet (fun u v => adj v u) y x ∧ w ∉ l ∧ P}.ncard =
      {l | l ∈ pathSet adj x y ∧ w ∉ l ∧ P}.ncard := by
  have h : {l | l ∈ pathSet (fun u v => adj v u) y x ∧ w ∉ l ∧ P} =
      List.reverse '' {l | l ∈ pathSet adj x y ∧ w ∉ l ∧ P} := by
    ext l
    constructor
    · rintro ⟨hl, hw, hP⟩
      refine ⟨l.reverse, ⟨(reverse_mem_pathSet_iff adj x y l.reverse).1 ?_, ?_, hP⟩,
        List.reverse_reverse l⟩
      · rw [List.reverse_reverse]
        exact hl
      · rw [List.mem_reverse]
        exact hw
    · rintro ⟨l, ⟨hl, hw, hP⟩, rfl⟩
      refine ⟨(reverse_mem_pathSet_iff adj x y l).2 hl, ?_, hP⟩
      rw [List.mem_reverse]
      exact hw
  rw [h, Set.ncard_image_of_injective _ List.reverse_injective]

/-- Last-step form, with the adjacency `z -> y` as a condition inside each term. -/
theorem pathCount_eq_sum_last' (adj : Fin n → Fin n → Prop) (x y : Fin n) (hxy : x ≠ y) :
    pathCount adj x y = ∑ z, {l | l ∈ pathSet adj x z ∧ y ∉ l ∧ adj z y}.ncard := by
  rw [← pathCount_flip, pathCount_eq_sum_first' _ y x hxy.symm]
  exact Finset.sum_congr rfl fun z _ => ncard_avoid_flip adj y x z (adj z y)

/-- Last-step form: for `x` different from `y`, the paths from `x` to `y` are counted by the
in-neighbour `z` of `y` they visit just before `y`, each contributing the paths from `x` to `z`
that avoid `y`. -/
theorem pathCount_eq_sum_last (adj : Fin n → Fin n → Prop) [DecidableRel adj] (x y : Fin n)
    (hxy : x ≠ y) :
    pathCount adj x y =
      ∑ z ∈ Finset.univ.filter (fun z => adj z y), {l | l ∈ pathSet adj x z ∧ y ∉ l}.ncard := by
  rw [pathCount_eq_sum_last' adj x y hxy, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · congr 1
    ext l
    exact ⟨fun hl => ⟨hl.1, hl.2.1⟩, fun hl => ⟨hl.1, hl.2, h⟩⟩
  · have hempty : {l | l ∈ pathSet adj x z ∧ y ∉ l ∧ adj z y} = (∅ : Set (List (Fin n))) :=
      Set.eq_empty_of_forall_notMem fun l hl => h hl.2.2
    rw [hempty, Set.ncard_empty]

/-- Relabelling: an equivalence `e` carrying `adj` to `adj'` carries the paths from `x` to `y`
onto the paths from `e x` to `e y`. -/
theorem pathSet_map_equiv (adj adj' : Fin n → Fin n → Prop) (e : Fin n ≃ Fin n)
    (he : ∀ i j, adj' (e i) (e j) ↔ adj i j) (x y : Fin n) :
    pathSet adj' (e x) (e y) = List.map e '' pathSet adj x y := by
  ext l
  constructor
  · rintro ⟨hnd, hch, hh, hlast⟩
    refine ⟨l.map e.symm, ⟨hnd.map e.symm.injective, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_map]
      exact hch.imp fun a b hab => (he _ _).1 (by simpa using hab)
    · rw [List.head?_map, hh]
      simp
    · rw [List.getLast?_map, hlast]
      simp
    · simp
  · rintro ⟨l, ⟨hnd, hch, hh, hlast⟩, rfl⟩
    refine ⟨hnd.map e.injective, ?_, ?_, ?_⟩
    · rw [List.isChain_map]
      exact hch.imp fun a b hab => (he a b).2 hab
    · rw [List.head?_map, hh]
      rfl
    · rw [List.getLast?_map, hlast]
      rfl

theorem pathCount_map_equiv (adj adj' : Fin n → Fin n → Prop) (e : Fin n ≃ Fin n)
    (he : ∀ i j, adj' (e i) (e j) ↔ adj i j) (x y : Fin n) :
    pathCount adj' (e x) (e y) = pathCount adj x y := by
  rw [pathCount, pathCount, pathSet_map_equiv adj adj' e he x y,
    Set.ncard_image_of_injective _ (List.map_injective_iff.2 e.injective)]

/-- Path counts are invariant under an automorphism of the digraph. -/
theorem pathCount_automorphism (adj : Fin n → Fin n → Prop) (e : Fin n ≃ Fin n)
    (he : ∀ i j, adj (e i) (e j) ↔ adj i j) (x y : Fin n) :
    pathCount adj (e x) (e y) = pathCount adj x y :=
  pathCount_map_equiv adj adj e he x y


/-!
# M2 Interface: connectivity-four targets, integer gain, and converse duality

Separates tournament, cut, path-count, and cycle-count hypotheses, defines `ExactFourStmt` and
`FivePlusStmt`, proves `splitFour` and `combinedConditional`, and packages the integer gain
bridge and converse tournament duality used across Modules 2-8.
-/



/-! ## Core predicates and statements -/

/-- A tournament relation on `Fin n`: irreflexive and asymmetric/complete off the diagonal. -/
private structure Tour {n : ℕ} (adj : Fin n → Fin n → Prop) : Prop where
  irr : ∀ i, ¬ adj i i
  tour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)

/-- Every nonempty proper vertex set has at least `k` outgoing arcs. -/
private def CutK {n : ℕ} (k : ℕ) (adj : Fin n → Fin n → Prop) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → k ≤ (outArcs adj S).ncard

/-- `Y` is a nonempty proper set with exactly 4 outgoing arcs. -/
private def Cut4 {n : ℕ} (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) : Prop :=
  Y.Nonempty ∧ Y ≠ Finset.univ ∧ (outArcs adj Y).ncard = 4

/-- Path-comparison target: some arc `a -> b` has at most as many `a -> b` paths as `b -> a` paths. -/
private def Good {n : ℕ} (adj : Fin n → Fin n → Prop) : Prop :=
  ∃ a b, adj a b ∧ pathCount adj a b ≤ pathCount adj b a

/-- Cycle-count target: some arc `a -> b` strictly decreases the number of directed cycles. -/
private def DecArc {n : ℕ} (adj : Fin n → Fin n → Prop) : Prop :=
  ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-- Integer gain of reversing `a -> b`: old cycle count minus new cycle count. -/
private noncomputable def gain {n : ℕ} (adj : Fin n → Fin n → Prop) (a b : Fin n) : ℤ :=
  ((cycles adj).ncard : ℤ) - (cycles (reverse adj a b)).ncard

/-- Exact arc-connectivity four: every nonempty proper set has at least 4 out-arcs and some set
has exactly 4 out-arcs. -/
private def ExactFourStmt : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 4 ≤ (outArcs adj S).ncard) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ (outArcs adj S).ncard = 4) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-! ## Gain and path-comparison bridge -/

theorem gain_eq_pathDiff {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj)
    {a b : Fin n} (hab : adj a b) :
    gain adj a b = (pathCount adj b a : ℤ) - pathCount adj a b + 1 := by
  unfold gain
  exact gain_identity_int adj ht.irr ht.tour a b hab

theorem decrease_of_pos_gain {n : ℕ} {adj : Fin n → Fin n → Prop} {a b : Fin n}
    (hpos : 0 < gain adj a b) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  unfold gain at hpos
  omega

theorem pos_gain_of_path_le {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj)
    {a b : Fin n} (hab : adj a b) (hle : pathCount adj a b ≤ pathCount adj b a) :
    0 < gain adj a b := by
  rw [gain_eq_pathDiff ht hab]
  omega

theorem path_le_of_pos_gain {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj)
    {a b : Fin n} (hab : adj a b) (hpos : 0 < gain adj a b) :
    pathCount adj a b ≤ pathCount adj b a := by
  rw [gain_eq_pathDiff ht hab] at hpos
  omega

theorem decArc_of_good {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj)
    (hg : Good adj) : DecArc adj := by
  obtain ⟨a, b, hab, hle⟩ := hg
  exact ⟨a, b, hab, decrease_of_paths adj ht.irr ht.tour a b hab hle⟩

theorem good_of_pos_gain {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj)
    {a b : Fin n} (hab : adj a b) (hpos : 0 < gain adj a b) : Good adj :=
  ⟨a, b, hab, path_le_of_pos_gain ht hab hpos⟩

theorem decArc_of_pos_gain {n : ℕ} {adj : Fin n → Fin n → Prop}
    (h : ∃ a b, adj a b ∧ 0 < gain adj a b) : DecArc adj := by
  obtain ⟨a, b, hab, hpos⟩ := h
  exact ⟨a, b, hab, decrease_of_pos_gain hpos⟩

/-- If a nonnegatively weighted sum of gains over a finset of arcs is positive, some arc in that
finset has positive gain. -/
theorem exists_pos_gain_of_weighted_sum {n : ℕ} {adj : Fin n → Fin n → Prop}
    {E : Finset (Fin n × Fin n)} {w : Fin n × Fin n → ℤ}
    (hw : ∀ e ∈ E, 0 ≤ w e) (hpos : 0 < ∑ e ∈ E, w e * gain adj e.1 e.2) :
    ∃ e ∈ E, 0 < gain adj e.1 e.2 := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ e ∈ E, w e * gain adj e.1 e.2 ≤ 0 := by
    refine Finset.sum_nonpos fun e he => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (hw e he) (hnone e he)
  omega

theorem decArc_of_weighted_sum {n : ℕ} {adj : Fin n → Fin n → Prop}
    {E : Finset (Fin n × Fin n)} {w : Fin n × Fin n → ℤ}
    (hadj : ∀ e ∈ E, adj e.1 e.2) (hw : ∀ e ∈ E, 0 ≤ w e)
    (hpos : 0 < ∑ e ∈ E, w e * gain adj e.1 e.2) : DecArc adj := by
  obtain ⟨e, he, hg⟩ := exists_pos_gain_of_weighted_sum hw hpos
  exact ⟨e.1, e.2, hadj e he, decrease_of_pos_gain hg⟩

/-! ## Tournament helpers and converse duality -/

theorem ne_of_adj {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj)
    {a b : Fin n} (h : adj a b) : a ≠ b := by
  rintro rfl
  exact ht.irr a h

theorem not_adj_of_adj {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj)
    {a b : Fin n} (h : adj a b) : ¬ adj b a :=
  (ht.tour a b (ne_of_adj ht h)).1 h

theorem adj_of_not_adj {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj)
    {a b : Fin n} (hab : a ≠ b) (h : ¬ adj a b) : adj b a :=
  (ht.tour b a hab.symm).2 h

theorem tour_flip {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj) :
    Tour (fun u v => adj v u) where
  irr i := ht.irr i
  tour i j h := ht.tour j i h.symm

theorem good_flip {n : ℕ} {adj : Fin n → Fin n → Prop}
    (h : Good (fun u v => adj v u)) : Good adj := by
  obtain ⟨a, b, hab, hle⟩ := h
  refine ⟨b, a, hab, ?_⟩
  rw [pathCount_flip adj b a, pathCount_flip adj a b] at hle
  exact hle

theorem decArc_flip {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj)
    (h : DecArc (fun u v => adj v u)) : DecArc adj := by
  obtain ⟨a, b, hab, hlt⟩ := h
  have hle : pathCount (fun u v => adj v u) a b ≤ pathCount (fun u v => adj v u) b a :=
    (decrease_iff (fun u v => adj v u) (tour_flip ht).irr (tour_flip ht).tour a b hab).1 hlt
  exact decArc_of_good ht (good_flip ⟨a, b, hab, hle⟩)

theorem gain_flip {n : ℕ} {adj : Fin n → Fin n → Prop} (ht : Tour adj)
    {a b : Fin n} (hab : adj a b) :
    gain (fun u v => adj v u) b a = gain adj a b := by
  rw [gain_eq_pathDiff (tour_flip ht) hab, gain_eq_pathDiff ht hab,
    pathCount_flip adj b a, pathCount_flip adj a b]

theorem mem_outArcs_flip {n : ℕ} (adj : Fin n → Fin n → Prop) (T : Finset (Fin n))
    (e : Fin n × Fin n) :
    e ∈ outArcs (fun u v => adj v u) T ↔ e.swap ∈ outArcs adj Tᶜ := by
  obtain ⟨a, b⟩ := e
  show (a ∈ T ∧ b ∉ T ∧ adj b a) ↔ (b ∈ Tᶜ ∧ a ∉ Tᶜ ∧ adj b a)
  rw [Finset.mem_compl, Finset.mem_compl, not_not]
  tauto

theorem outArcs_flip {n : ℕ} (adj : Fin n → Fin n → Prop) (T : Finset (Fin n)) :
    outArcs (fun u v => adj v u) T = Prod.swap '' outArcs adj Tᶜ := by
  ext e
  rw [mem_outArcs_flip, Set.mem_image]
  constructor
  · intro h
    exact ⟨e.swap, h, Prod.swap_swap e⟩
  · rintro ⟨f, hf, rfl⟩
    rw [Prod.swap_swap]
    exact hf

theorem ncard_outArcs_flip {n : ℕ} (adj : Fin n → Fin n → Prop) (T : Finset (Fin n)) :
    (outArcs (fun u v => adj v u) T).ncard = (outArcs adj Tᶜ).ncard := by
  rw [outArcs_flip, Set.ncard_image_of_injective _ Prod.swap_injective]

theorem cutK_flip {n : ℕ} {k : ℕ} {adj : Fin n → Fin n → Prop} (hcut : CutK k adj) :
    CutK k (fun u v => adj v u) := by
  intro T hT hTu
  rw [ncard_outArcs_flip]
  have hne : Tᶜ.Nonempty := by
    by_contra h
    apply hTu
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    exact h ⟨x, Finset.mem_compl.2 hx⟩
  exact hcut _ hne ((Finset.compl_ne_univ_iff_nonempty T).2 hT)

theorem cut4_flip {n : ℕ} {adj : Fin n → Fin n → Prop} {Y : Finset (Fin n)}
    (h : Cut4 adj Y) : Cut4 (fun u v => adj v u) Yᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    apply h.2.1
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    exact hne ⟨x, Finset.mem_compl.2 hx⟩
  · exact (Finset.compl_ne_univ_iff_nonempty Y).2 h.1
  · rw [ncard_outArcs_flip, compl_compl]
    exact h.2.2


/-!
# Local cut inequalities, no-bypass swap, and common-endpoint sum

Proves the endpoint degree floors from `CutK 4` after adding/deleting an endpoint, the
no-bypass endpoint-swap injection (`2 ≤ gain`), and the summed common-endpoint bound (`|H| ≤ ∑ gain`)
in both tail-sharing and head-sharing orientations.
-/



section Sets

open scoped Classical

variable {n : ℕ}

/-- Tails in `Y` of cut arcs entering `x`. -/
private noncomputable def tailsAt (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) :=
  Y.filter (fun y => adj y x)

/-- Heads outside `Y` of cut arcs leaving `y`. -/
private noncomputable def headsAt (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (y : Fin n) :
    Finset (Fin n) :=
  Yᶜ.filter (fun x => adj y x)

/-- In-neighbours of `y` inside `Y`. -/
private noncomputable def inInY (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (y : Fin n) :
    Finset (Fin n) :=
  Y.filter (fun w => adj w y)

/-- Out-neighbours of `x` outside `Y`. -/
private noncomputable def outInX (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) :=
  Yᶜ.filter (fun w => adj x w)

/-- Local degree inequalities (10.0) for a two-sided cut `Y`. -/
private def EndpointDegCond (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) : Prop :=
  (∀ x ∉ Y, (tailsAt adj Y x).card ≤ (outInX adj Y x).card) ∧
  (∀ y ∈ Y, (headsAt adj Y y).card ≤ (inInY adj Y y).card)

theorem mem_tailsAt {adj : Fin n → Fin n → Prop} {Y : Finset (Fin n)} {x y : Fin n} :
    y ∈ tailsAt adj Y x ↔ y ∈ Y ∧ adj y x := by
  classical
  simp [tailsAt]

theorem mem_headsAt {adj : Fin n → Fin n → Prop} {Y : Finset (Fin n)} {y x : Fin n} :
    x ∈ headsAt adj Y y ↔ x ∉ Y ∧ adj y x := by
  classical
  simp [headsAt]

theorem mem_inInY {adj : Fin n → Fin n → Prop} {Y : Finset (Fin n)} {y w : Fin n} :
    w ∈ inInY adj Y y ↔ w ∈ Y ∧ adj w y := by
  classical
  simp [inInY]

theorem mem_outInX {adj : Fin n → Fin n → Prop} {Y : Finset (Fin n)} {x w : Fin n} :
    w ∈ outInX adj Y x ↔ w ∉ Y ∧ adj x w := by
  classical
  simp [outInX]

theorem tailsAt_flip (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (y : Fin n) :
    tailsAt (fun u v => adj v u) Yᶜ y = headsAt adj Y y := by
  ext x
  rw [mem_tailsAt, mem_headsAt, Finset.mem_compl]

theorem outInX_flip (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (y : Fin n) :
    outInX (fun u v => adj v u) Yᶜ y = inInY adj Y y := by
  ext w
  rw [mem_outInX, mem_inInY, Finset.mem_compl, not_not]

theorem headsAt_flip (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (x : Fin n) :
    headsAt (fun u v => adj v u) Yᶜ x = tailsAt adj Y x := by
  ext y
  rw [mem_headsAt, mem_tailsAt, Finset.mem_compl, not_not]

theorem inInY_flip (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (x : Fin n) :
    inInY (fun u v => adj v u) Yᶜ x = outInX adj Y x := by
  ext w
  rw [mem_inInY, mem_outInX, Finset.mem_compl]

theorem endpointDegCond_flip {adj : Fin n → Fin n → Prop} {Y : Finset (Fin n)}
    (h : EndpointDegCond adj Y) : EndpointDegCond (fun u v => adj v u) Yᶜ := by
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · rw [Finset.mem_compl, not_not] at hy
    rw [tailsAt_flip, outInX_flip]
    exact h.2 y hy
  · rw [Finset.mem_compl] at hx
    rw [headsAt_flip, inInY_flip]
    exact h.1 x hx

end Sets

/-! ## Endpoint degree floors from `CutK 4` -/

section EndpointFloors

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

private theorem ncard_tailsAt_eq {Y : Finset (Fin n)} {x : Fin n} (hx : x ∉ Y) :
    (outArcs adj Y ∩ {p | p.2 = x}).ncard = (tailsAt adj Y x).card := by
  have himg : outArcs adj Y ∩ {p | p.2 = x} =
      (fun y => (y, x)) '' (tailsAt adj Y x : Set (Fin n)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_tailsAt]
    constructor
    · rintro ⟨⟨ha, _, hab⟩, rfl⟩
      exact ⟨a, ⟨ha, hab⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyx⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨hy, hx, hyx⟩, rfl⟩
  rw [himg, Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Set.ncard_coe_finset]

private theorem ncard_outInX_eq {Y : Finset (Fin n)} {x : Fin n} :
    ((fun w => (x, w)) '' (outInX adj Y x : Set (Fin n))).ncard = (outInX adj Y x).card := by
  rw [Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Set.ncard_coe_finset]

theorem ncard_outArcs_insert (ht : Tour adj) {Y : Finset (Fin n)} {x : Fin n} (hx : x ∉ Y) :
    (outArcs adj (insert x Y)).ncard + (tailsAt adj Y x).card =
      (outArcs adj Y).ncard + (outInX adj Y x).card := by
  let A : Set (Fin n × Fin n) := outArcs adj Y ∩ {p | p.2 = x}
  let B : Set (Fin n × Fin n) := outArcs adj Y \ {p | p.2 = x}
  let C : Set (Fin n × Fin n) := (fun w => (x, w)) '' (outInX adj Y x : Set (Fin n))
  have hAB_eq : outArcs adj Y = A ∪ B := by
    ext p
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    tauto
  have hAB_disj : Disjoint A B := Set.disjoint_left.2 fun _ ha hb => hb.2 ha.2
  have hBC_eq : outArcs adj (insert x Y) = B ∪ C := by
    ext ⟨a, b⟩
    simp only [B, C, outArcs, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_image,
      Finset.mem_coe, mem_outInX, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨rfl | ha, ⟨hbx, hbY⟩, hab⟩
      · right
        exact ⟨b, ⟨hbY, hab⟩, rfl⟩
      · left
        exact ⟨⟨ha, hbY, hab⟩, hbx⟩
    · rintro (⟨⟨ha, hbY, hab⟩, hbx⟩ | ⟨w, ⟨hwY, hxw⟩, heq⟩)
      · exact ⟨Or.inr ha, ⟨hbx, hbY⟩, hab⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨Or.inl rfl, ⟨(ne_of_adj ht hxw).symm, hwY⟩, hxw⟩
  have hBC_disj : Disjoint B C := by
    refine Set.disjoint_left.2 fun ⟨a, b⟩ hb hc => ?_
    rcases hc with ⟨w, _, heq⟩
    have ha : a = x := (Prod.mk.inj heq).1.symm
    exact hx (ha ▸ hb.1.1)
  have h1 := Set.ncard_union_eq hAB_disj (Set.toFinite A) (Set.toFinite B)
  have h2 := Set.ncard_union_eq hBC_disj (Set.toFinite B) (Set.toFinite C)
  rw [← hAB_eq] at h1
  rw [← hBC_eq] at h2
  have hA : A.ncard = (tailsAt adj Y x).card := ncard_tailsAt_eq hx
  have hC : C.ncard = (outInX adj Y x).card := ncard_outInX_eq
  omega

theorem endpointDegCond_of_cutK (ht : Tour adj) {k : ℕ} (hcut : CutK k adj)
    {Y : Finset (Fin n)} (hk : (outArcs adj Y).ncard ≤ k)
    (hY2 : 2 ≤ Y.card) (hX2 : 2 ≤ Yᶜ.card) : EndpointDegCond adj Y := by
  have head_part : ∀ (adj' : Fin n → Fin n → Prop), Tour adj' → CutK k adj' →
      ∀ (Y' : Finset (Fin n)), (outArcs adj' Y').ncard ≤ k → 2 ≤ Y'ᶜ.card →
        ∀ x ∉ Y', (tailsAt adj' Y' x).card ≤ (outInX adj' Y' x).card := by
    intro adj' ht' hcut' Y' hk' hX2' x hx'
    have hne_univ : insert x Y' ≠ Finset.univ := by
      have her := Finset.card_erase_of_mem (Finset.mem_compl.2 hx')
      have hpos : 0 < (Y'ᶜ.erase x).card := by omega
      obtain ⟨z, hz⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_erase, Finset.mem_compl] at hz
      intro hu
      have hz_in : z ∈ insert x Y' := hu ▸ Finset.mem_univ z
      rcases Finset.mem_insert.1 hz_in with rfl | hzY
      · exact hz.1 rfl
      · exact hz.2 hzY
    have h4 := hcut' (insert x Y') (Finset.insert_nonempty x Y') hne_univ
    have hsum := ncard_outArcs_insert ht' hx'
    omega
  refine ⟨head_part adj ht hcut Y hk hX2, fun y hy => ?_⟩
  rw [← tailsAt_flip adj Y y, ← outInX_flip adj Y y]
  refine head_part (fun u v => adj v u) (tour_flip ht) (cutK_flip hcut) Yᶜ ?_ ?_ y ?_
  · rwa [ncard_outArcs_flip, compl_compl]
  · simpa using hY2
  · simpa using hy

end EndpointFloors

/-! ## No-bypass endpoint-swap injection -/

section NoBypass

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

/-- A bypass of `y -> x` is a vertex `z` with `y -> z -> x`. -/
private def HasBypass (adj : Fin n → Fin n → Prop) (y x : Fin n) : Prop :=
  ∃ z, adj y z ∧ adj z x

private def swapEnds (x y : Fin n) (l : List (Fin n)) : List (Fin n) :=
  x :: (l.tail.dropLast ++ [y])

private theorem length_ge_four_of_no_bypass {y x : Fin n} (hyx_ne : y ≠ x)
    (hnb : ¬ HasBypass adj y x) {l : List (Fin n)} (hl : l ∈ pathSet adj y x)
    (hne : l ≠ [y, x]) : 4 ≤ l.length := by
  obtain ⟨_, hch, hh, hlast⟩ := hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hlast
    exact absurd (hh.symm.trans hlast) hyx_ne
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hh hlast
    subst a b
    exact absurd rfl hne
  · rcases t with _ | ⟨d, t'⟩
    · have ha : a = y := by simpa using hh
      have hc : c = x := by simpa using hlast
      subst a c
      rw [List.isChain_cons_cons, List.isChain_pair] at hch
      exact absurd ⟨b, hch⟩ hnb
    · simp

private theorem decomp_ge_four {y x : Fin n} {l : List (Fin n)}
    (hl : l ∈ pathSet adj y x) (hlen : 4 ≤ l.length) :
    ∃ a b K, l = y :: a :: (K ++ [b, x]) := by
  obtain ⟨_, _, hh, hlast⟩ := hl
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
  have htlen : 3 ≤ t.length := by simpa using hlen
  rcases List.eq_nil_or_concat t with rfl | ⟨L, x', hx'⟩
  · simp at htlen
  rw [List.concat_eq_append] at hx'
  subst hx'
  have hx'eq : x' = x := by
    rw [← List.cons_append, List.getLast?_concat] at hlast
    exact Option.some.inj hlast
  subst hx'eq
  rcases L with _ | ⟨a, L'⟩
  · simp at htlen
  rcases List.eq_nil_or_concat L' with rfl | ⟨K, b, hK⟩
  · simp at htlen
  rw [List.concat_eq_append] at hK
  subst hK
  exact ⟨a, b, K, by simp⟩

private theorem swapEnds_mem (ht : Tour adj) {y x : Fin n} (hyx_ne : y ≠ x)
    (hnb : ¬ HasBypass adj y x) {l : List (Fin n)} (hl : l ∈ pathSet adj y x)
    (hne : l ≠ [y, x]) :
    swapEnds x y l ∈ pathSet adj x y ∧ (swapEnds x y l).length = l.length := by
  have hlen := length_ge_four_of_no_bypass hyx_ne hnb hl hne
  obtain ⟨a, b, K, rfl⟩ := decomp_ge_four hl hlen
  obtain ⟨hnd, hch, _, _⟩ := hl
  have hswap : swapEnds x y (y :: a :: (K ++ [b, x])) = x :: a :: (K ++ [b, y]) := by
    unfold swapEnds
    rw [List.tail_cons, show a :: (K ++ [b, x]) = (a :: K ++ [b]) ++ [x] by simp,
      List.dropLast_concat]
    simp
  rw [hswap]
  have hya : adj y a := (List.isChain_cons_cons.1 hch).1
  have hch_tail : (a :: (K ++ [b, x])).IsChain adj := (List.isChain_cons_cons.1 hch).2
  have hch_mid : (a :: (K ++ [b])).IsChain adj := by
    rw [show a :: (K ++ [b, x]) = (a :: (K ++ [b])) ++ [x] by simp] at hch_tail
    exact (List.isChain_append.1 hch_tail).1
  have hbx : adj b x := by
    rw [show a :: (K ++ [b, x]) = (a :: K ++ [b]) ++ [x] by simp] at hch_tail
    exact (List.isChain_append.1 hch_tail).2.2 b
      (by rw [show a :: K ++ [b] = (a :: K) ++ [b] by simp, List.getLast?_concat]; rfl) x rfl
  have hax_ne : a ≠ x := by
    intro h
    subst h
    have h2 := (List.nodup_cons.1 hnd).2
    have hmem : a ∈ K ++ [b, a] := by simp
    exact (List.nodup_cons.1 h2).1 hmem
  have hxa : adj x a := by
    apply adj_of_not_adj ht hax_ne
    intro hax
    exact hnb ⟨a, hya, hax⟩
  have hby_ne : b ≠ y := by
    intro h
    subst h
    exact (List.nodup_cons.1 hnd).1 (by simp)
  have hby : adj b y := by
    apply adj_of_not_adj ht hby_ne.symm
    intro hyb
    exact hnb ⟨b, hyb, hbx⟩
  have hnd_out : (x :: a :: (K ++ [b, y])).Nodup := by
    have hp1 : (x :: a :: (K ++ [b, y])).Perm (y :: x :: a :: (K ++ [b])) := by
      have hp_inner : (a :: (K ++ [b, y])).Perm (y :: a :: (K ++ [b])) := by
        rw [show a :: (K ++ [b, y]) = (a :: K ++ [b]) ++ [y] by simp]
        exact List.perm_append_singleton y (a :: K ++ [b])
      exact List.Perm.trans (List.Perm.cons x hp_inner) (List.Perm.swap y x _)
    have hp2 : (y :: a :: (K ++ [b, x])).Perm (y :: x :: a :: (K ++ [b])) := by
      have hp_inner : (a :: (K ++ [b, x])).Perm (x :: a :: (K ++ [b])) := by
        rw [show a :: (K ++ [b, x]) = (a :: K ++ [b]) ++ [x] by simp]
        exact List.perm_append_singleton x (a :: K ++ [b])
      exact List.Perm.cons y hp_inner
    exact (hp1.trans hp2.symm).nodup_iff.2 hnd
  have hch_out : (x :: a :: (K ++ [b, y])).IsChain adj := by
    rw [List.isChain_cons_cons]
    refine ⟨hxa, ?_⟩
    rw [show a :: (K ++ [b, y]) = (a :: (K ++ [b])) ++ [y] by simp, List.isChain_append]
    refine ⟨hch_mid, List.isChain_singleton y, fun u hu v hv => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
    subst hv
    have hu_eq : u = b := by
      rw [Option.mem_def, show a :: (K ++ [b]) = (a :: K) ++ [b] by simp,
        List.getLast?_concat] at hu
      exact (Option.some.inj hu).symm
    subst hu_eq
    exact hby
  have hlast_out : (x :: a :: (K ++ [b, y])).getLast? = some y := by
    rw [show x :: a :: (K ++ [b, y]) = (x :: a :: K ++ [b]) ++ [y] by simp, List.getLast?_concat]
  refine ⟨⟨hnd_out, hch_out, rfl, hlast_out⟩, ?_⟩
  simp

private theorem swapEnds_injOn {y x : Fin n} (hyx_ne : y ≠ x) (hnb : ¬ HasBypass adj y x) :
    Set.InjOn (swapEnds x y) (pathSet adj y x \ {[y, x]}) := by
  intro l1 hl1 l2 hl2 heq
  have hlen1 := length_ge_four_of_no_bypass hyx_ne hnb hl1.1 hl1.2
  have hlen2 := length_ge_four_of_no_bypass hyx_ne hnb hl2.1 hl2.2
  obtain ⟨a1, b1, K1, rfl⟩ := decomp_ge_four hl1.1 hlen1
  obtain ⟨a2, b2, K2, rfl⟩ := decomp_ge_four hl2.1 hlen2
  have h1 : swapEnds x y (y :: a1 :: (K1 ++ [b1, x])) = x :: a1 :: (K1 ++ [b1, y]) := by
    unfold swapEnds
    rw [List.tail_cons, show a1 :: (K1 ++ [b1, x]) = (a1 :: K1 ++ [b1]) ++ [x] by simp,
      List.dropLast_concat]
    simp
  have h2 : swapEnds x y (y :: a2 :: (K2 ++ [b2, x])) = x :: a2 :: (K2 ++ [b2, y]) := by
    unfold swapEnds
    rw [List.tail_cons, show a2 :: (K2 ++ [b2, x]) = (a2 :: K2 ++ [b2]) ++ [x] by simp,
      List.dropLast_concat]
    simp
  rw [h1, h2] at heq
  have ht1 := List.cons.inj heq
  have ht2 := List.cons.inj ht1.2
  have heq' : (K1 ++ [b1]) ++ [y] = (K2 ++ [b2]) ++ [y] := by simpa using ht2.2
  have hk1 : K1 ++ [b1] = K2 ++ [b2] := List.append_cancel_right heq'
  obtain ⟨hk, hb⟩ := List.append_inj' hk1 (by simp)
  have hb1 : b1 = b2 := (List.cons.inj hb).1
  rw [ht2.1, hk, hb1]

theorem no_bypass_path_bound (ht : Tour adj) {Y : Finset (Fin n)} (hdeg : EndpointDegCond adj Y)
    {y x : Fin n} (hy : y ∈ Y) (hx : x ∉ Y) (hyx : adj y x) (hnb : ¬ HasBypass adj y x) :
    pathCount adj y x + 1 ≤ pathCount adj x y := by
  classical
  have hyx_ne : y ≠ x := fun h => hx (h ▸ hy)
  let surY : Finset (Fin n) := inInY adj Y y \ (tailsAt adj Y x).erase y
  let surX : Finset (Fin n) := outInX adj Y x \ (headsAt adj Y y).erase x
  let surSet : Set (List (Fin n)) :=
    (fun w => [x, w, y]) '' ((surY ∪ surX : Finset (Fin n)) : Set (Fin n))
  let imgSet : Set (List (Fin n)) := swapEnds x y '' (pathSet adj y x \ {[y, x]})
  have hsur_mem : surSet ⊆ pathSet adj x y := by
    rintro l ⟨w, hw, rfl⟩
    rw [Finset.mem_coe, Finset.mem_union] at hw
    have hxw_adj : adj x w := by
      rcases hw with hw1 | hw2
      · rw [Finset.mem_sdiff, mem_inInY, Finset.mem_erase] at hw1
        have hwx_ne : w ≠ x := fun h => hx (h ▸ hw1.1.1)
        apply adj_of_not_adj ht hwx_ne
        intro hwx
        exact hw1.2 ⟨fun h => ht.irr y (h ▸ hw1.1.2), mem_tailsAt.2 ⟨hw1.1.1, hwx⟩⟩
      · rw [Finset.mem_sdiff, mem_outInX] at hw2
        exact hw2.1.2
    have hwy_adj : adj w y := by
      rcases hw with hw1 | hw2
      · rw [Finset.mem_sdiff, mem_inInY] at hw1
        exact hw1.1.2
      · rw [Finset.mem_sdiff, mem_outInX, Finset.mem_erase] at hw2
        have hwy_ne : w ≠ y := fun h => hw2.1.1 (h ▸ hy)
        apply adj_of_not_adj ht hwy_ne.symm
        intro hyw
        exact hw2.2 ⟨fun h => ht.irr x (h ▸ hw2.1.2), mem_headsAt.2 ⟨hw2.1.1, hyw⟩⟩
    have hwx_ne : w ≠ x := (ne_of_adj ht hxw_adj).symm
    have hwy_ne : w ≠ y := ne_of_adj ht hwy_adj
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨fun h => h.elim (fun h => hwx_ne h.symm) (fun h => hyx_ne h.symm), hwy_ne⟩
    · rw [List.isChain_cons_cons, List.isChain_pair]
      exact ⟨hxw_adj, hwy_adj⟩
  have himg_mem : imgSet ⊆ pathSet adj x y := by
    rintro l ⟨π, ⟨hπ, hne⟩, rfl⟩
    exact (swapEnds_mem ht hyx_ne hnb hπ hne).1
  have hdisj : Disjoint imgSet surSet := by
    refine Set.disjoint_left.2 ?_
    rintro l ⟨π, ⟨hπ, hne⟩, rfl⟩ ⟨w, _, heq⟩
    have hlen1 := (swapEnds_mem ht hyx_ne hnb hπ hne).2
    have hlen2 := length_ge_four_of_no_bypass hyx_ne hnb hπ hne
    have hlen3 : [x, w, y].length = 3 := rfl
    dsimp only at heq; rw [heq] at hlen3
    omega
  have himg_card : imgSet.ncard = (pathSet adj y x \ {[y, x]}).ncard :=
    (swapEnds_injOn hyx_ne hnb).ncard_image
  have hsur_inj : Function.Injective (fun w : Fin n => [x, w, y]) := by
    intro w1 w2 h
    exact (List.cons.inj (List.cons.inj h).2).1
  have hsur_card : surSet.ncard = (surY ∪ surX).card := by
    rw [Set.ncard_image_of_injective _ hsur_inj, Set.ncard_coe_finset]
  have hdisjYX : Disjoint surY surX := by
    refine Finset.disjoint_left.2 fun w hwY hwX => ?_
    have h1 := (mem_inInY.1 (Finset.mem_sdiff.1 hwY).1).1
    have h2 := (mem_outInX.1 (Finset.mem_sdiff.1 hwX).1).1
    exact h2 h1
  have hy_mem : y ∈ tailsAt adj Y x := mem_tailsAt.2 ⟨hy, hyx⟩
  have hx_mem : x ∈ headsAt adj Y y := mem_headsAt.2 ⟨hx, hyx⟩
  have hsub_degY : (tailsAt adj Y x).card ≤ (outInX adj Y x).card := hdeg.1 x hx
  have hsub_degX : (headsAt adj Y y).card ≤ (inInY adj Y y).card := hdeg.2 y hy
  have hsurY_card : (inInY adj Y y).card - ((tailsAt adj Y x).card - 1) ≤ surY.card := by
    have h1 : surY.card + (inInY adj Y y ∩ (tailsAt adj Y x).erase y).card = (inInY adj Y y).card := Finset.card_sdiff_add_card_inter (inInY adj Y y) ((tailsAt adj Y x).erase y)
    have h2 : (inInY adj Y y ∩ (tailsAt adj Y x).erase y).card ≤ ((tailsAt adj Y x).erase y).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_erase_of_mem hy_mem] at h2
    omega
  have hsurX_card : (outInX adj Y x).card - ((headsAt adj Y y).card - 1) ≤ surX.card := by
    have h1 : surX.card + (outInX adj Y x ∩ (headsAt adj Y y).erase x).card = (outInX adj Y x).card := Finset.card_sdiff_add_card_inter (outInX adj Y x) ((headsAt adj Y y).erase x)
    have h2 : (outInX adj Y x ∩ (headsAt adj Y y).erase x).card ≤ ((headsAt adj Y y).erase x).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_erase_of_mem hx_mem] at h2
    omega
  have hpos_t : 1 ≤ (tailsAt adj Y x).card := Finset.card_pos.2 ⟨y, hy_mem⟩
  have hpos_h : 1 ≤ (headsAt adj Y y).card := Finset.card_pos.2 ⟨x, hx_mem⟩
  have hsur_ge2 : 2 ≤ (surY ∪ surX).card := by
    rw [Finset.card_union_of_disjoint hdisjYX]
    omega
  have hle_total : imgSet.ncard + surSet.ncard ≤ (pathSet adj x y).ncard := by
    rw [← Set.ncard_union_eq hdisj ((pathSet_finite adj y x).sdiff.image _)
      (Finset.finite_toSet _ |>.image _)]
    exact Set.ncard_le_ncard (Set.union_subset himg_mem hsur_mem) (pathSet_finite adj x y)
  have hpair := Set.ncard_sdiff_singleton_add_one (pair_mem_pathSet adj y x hyx hyx_ne)
    (pathSet_finite adj y x)
  unfold pathCount
  omega

theorem no_bypass_gain_ge_two (ht : Tour adj) {Y : Finset (Fin n)} (hdeg : EndpointDegCond adj Y)
    {y x : Fin n} (hy : y ∈ Y) (hx : x ∉ Y) (hyx : adj y x) (hnb : ¬ HasBypass adj y x) :
    2 ≤ gain adj y x ∧ Good adj := by
  have h := no_bypass_path_bound ht hdeg hy hx hyx hnb
  have hg := gain_eq_pathDiff ht hyx
  refine ⟨by omega, y, x, hyx, by omega⟩

end NoBypass

/-! ## Common-endpoint summed case -/

section SharedEndpoint

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

private def xPathsFrom (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (h : Fin n) :
    Set (List (Fin n)) :=
  {ρ | ρ.Nodup ∧ ρ.IsChain adj ∧ ρ.head? = some h ∧ ∀ z ∈ ρ, z ∉ Y}

private theorem xPathsFrom_finite (Y : Finset (Fin n)) (h : Fin n) :
    (xPathsFrom adj Y h).Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro ρ hρ
  simpa using hρ.1.length_le_card

private theorem sum_ncard_eq_ncard_biUnion {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Set β)
    (hdisj : (s : Set α).PairwiseDisjoint f) (hfin : ∀ a ∈ s, (f a).Finite) :
    ∑ a ∈ s, (f a).ncard = (⋃ a ∈ s, f a).ncard := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_s : (s : Set α).PairwiseDisjoint f :=
      hdisj.subset (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hfin_s : ∀ b ∈ s, (f b).Finite := fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    have hdisj_a : Disjoint (f a) (⋃ b ∈ s, f b) := by
      refine Set.disjoint_iUnion₂_right.2 fun b hb => ?_
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun e => ha (e ▸ hb))
    have hfin_u : (⋃ b ∈ s, f b).Finite :=
      s.finite_toSet.biUnion hfin_s
    have hbu : (⋃ a_1 ∈ insert a s, f a_1) = f a ∪ ⋃ b ∈ s, f b := by ext z; simp
    rw [Finset.sum_insert ha, ih hdisj_s hfin_s, hbu,
      Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a s)) hfin_u]

private theorem ncard_biUnion_le_sum {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Set β) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfin_s : ∀ b ∈ s, (f b).Finite := fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    have hfin_u : (⋃ b ∈ s, f b).Finite := s.finite_toSet.biUnion hfin_s
    have hbu : (⋃ a_1 ∈ insert a s, f a_1) = f a ∪ ⋃ b ∈ s, f b := by ext z; simp
    rw [Finset.sum_insert ha, hbu]
    have hle := Set.ncard_union_le (f a) (⋃ b ∈ s, f b)
    have ih' := ih hfin_s
    omega

private theorem all_not_mem_of_tail_shared {Y : Finset (Fin n)} {y h : Fin n}
    (hshared : ∀ a b, a ∈ Y → b ∉ Y → adj a b → a = y) (hh : h ∉ Y) :
    ∀ L : List (Fin n), y ∉ L → L.IsChain adj → L.getLast? = some h →
      ∀ z ∈ L, z ∉ Y := by
  intro L
  induction L with
  | nil => simp
  | cons a t ih =>
    intro hyL hch hlast z hz
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      simp only [List.mem_singleton] at hz
      subst a z
      exact hh
    | cons b t' =>
      have hy_bt : y ∉ b :: t' := fun hm => hyL (List.mem_cons_of_mem a hm)
      have hch_bt : (b :: t').IsChain adj := (List.isChain_cons_cons.1 hch).2
      have hlast_bt : (b :: t').getLast? = some h := by simpa using hlast
      have hrest := ih hy_bt hch_bt hlast_bt
      rcases List.mem_cons.1 hz with rfl | hz'
      · intro haY
        have hbY : b ∉ Y := hrest b (by simp)
        have hab : adj z b := (List.isChain_cons_cons.1 hch).1
        have hzy : z = y := hshared z b haY hbY hab
        exact hyL (hzy ▸ by simp)
      · exact hrest z hz'

theorem shared_tail_gain_sum (ht : Tour adj) {Y : Finset (Fin n)} {y : Fin n} (hy : y ∈ Y)
    (hshared : ∀ a b, a ∈ Y → b ∉ Y → adj a b → a = y)
    (hw : ∃ w ∈ Y, adj w y) (hH : (headsAt adj Y y).Nonempty) :
    ((headsAt adj Y y).card : ℤ) ≤ ∑ h ∈ headsAt adj Y y, gain adj y h ∧ Good adj := by
  classical
  obtain ⟨w, hwY, hwy⟩ := hw
  have hwy_ne : w ≠ y := ne_of_adj ht hwy
  have hX_to_w : ∀ v ∉ Y, adj v w := by
    intro v hv
    apply adj_of_not_adj ht (fun h => by subst h; exact hv hwY)
    intro hwv
    exact hwy_ne (hshared w v hwY hv hwv)
  let H := headsAt adj Y y
  let LongXTo (h : Fin n) : Set (List (Fin n)) :=
    {ρ | ρ.Nodup ∧ ρ.IsChain adj ∧ 2 ≤ ρ.length ∧ (∃ b ∈ H, ρ.head? = some b) ∧
      ρ.getLast? = some h ∧ ∀ z ∈ ρ, z ∉ Y}
  have hlong_finite : ∀ h, (LongXTo h).Finite := fun h => by
    apply (List.finite_length_le (Fin n) n).subset
    intro ρ hρ
    simpa using hρ.1.length_le_card
  have hnew_bound : ∀ h ∈ H, (pathSet adj y h \ {[y, h]}).ncard ≤ (LongXTo h).ncard := by
    intro h hhH
    have hhY : h ∉ Y := (mem_headsAt.1 hhH).1
    refine Set.ncard_le_ncard_of_injOn List.tail ?_ ?_ (hlong_finite h)
    · rintro π ⟨⟨hnd, hch, hhπ, hlast⟩, hne⟩
      obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hhπ
      rcases t with _ | ⟨b, t'⟩
      · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact absurd (hlast ▸ hy) hhY
      · have hnd' := (List.nodup_cons.1 hnd)
        have hch' := (List.isChain_cons_cons.1 hch)
        have hlast_t : (b :: t').getLast? = some h := by simpa using hlast
        have hnotY : ∀ z ∈ b :: t', z ∉ Y :=
          all_not_mem_of_tail_shared hshared hhY (b :: t') hnd'.1 hch'.2 hlast_t
        have hbH : b ∈ H := mem_headsAt.2 ⟨hnotY b (by simp), hch'.1⟩
        have hlen2 : 2 ≤ (b :: t').length := by
          rcases t' with _ | ⟨c, t''⟩
          · simp only [List.getLast?_singleton, Option.some.injEq] at hlast_t
            subst b
            exact absurd rfl hne
          · simp
        exact ⟨hnd'.2, hch'.2, hlen2, ⟨b, hbH, rfl⟩, hlast_t, hnotY⟩
    · intro π1 hπ1 π2 hπ2 heq
      obtain ⟨t1, rfl⟩ := exists_eq_cons_of_head? hπ1.1.2.2.1
      obtain ⟨t2, rfl⟩ := exists_eq_cons_of_head? hπ2.1.2.2.1
      simp only [List.tail_cons] at heq
      rw [heq]
  have hdisj_long : (H : Set (Fin n)).PairwiseDisjoint LongXTo := by
    intro h1 _ h2 _ hne
    refine Set.disjoint_left.2 fun ρ hρ1 hρ2 => hne ?_
    have e := hρ1.2.2.2.2.1.symm.trans hρ2.2.2.2.2.1
    exact Option.some.inj e
  have hunion_sub : (⋃ h ∈ H, LongXTo h) ⊆
      ⋃ b ∈ H, {ρ ∈ xPathsFrom adj Y b | 2 ≤ ρ.length} := by
    intro ρ hρ
    simp only [Set.mem_iUnion, exists_prop] at hρ ⊢
    obtain ⟨h, _, hnd, hch, hlen, ⟨b, hbH, hbhead⟩, _, hnotY⟩ := hρ
    exact ⟨b, hbH, ⟨hnd, hch, hbhead, hnotY⟩, hlen⟩
  have hsum_new : (∑ h ∈ H, (pathSet adj y h \ {[y, h]}).ncard) ≤
      ∑ b ∈ H, {ρ ∈ xPathsFrom adj Y b | 2 ≤ ρ.length}.ncard := by
    calc ∑ h ∈ H, (pathSet adj y h \ {[y, h]}).ncard
        ≤ ∑ h ∈ H, (LongXTo h).ncard := Finset.sum_le_sum hnew_bound
      _ = (⋃ h ∈ H, LongXTo h).ncard :=
          sum_ncard_eq_ncard_biUnion H LongXTo hdisj_long (fun h _ => hlong_finite h)
      _ ≤ (⋃ b ∈ H, {ρ ∈ xPathsFrom adj Y b | 2 ≤ ρ.length}).ncard := by
          refine Set.ncard_le_ncard hunion_sub ?_
          exact H.finite_toSet.biUnion fun b _ => (xPathsFrom_finite Y b).subset fun _ h => h.1
      _ ≤ ∑ b ∈ H, {ρ ∈ xPathsFrom adj Y b | 2 ≤ ρ.length}.ncard :=
          ncard_biUnion_le_sum H _ fun b _ => (xPathsFrom_finite Y b).subset fun _ h => h.1
  have hold_bound : ∀ b ∈ H, {ρ ∈ xPathsFrom adj Y b | 2 ≤ ρ.length}.ncard + 1 ≤
      pathCount adj b y := by
    intro b hbH
    have hbY : b ∉ Y := (mem_headsAt.1 hbH).1
    have hsingle : [b] ∈ xPathsFrom adj Y b :=
      ⟨List.nodup_singleton b, List.isChain_singleton b, rfl, fun z hz => by
        simp only [List.mem_singleton] at hz; exact hz ▸ hbY⟩
    have hsplit : {ρ ∈ xPathsFrom adj Y b | 2 ≤ ρ.length} ⊆ xPathsFrom adj Y b \ {[b]} := by
      intro ρ hρ
      refine ⟨hρ.1, ?_⟩
      rintro rfl
      have := hρ.2
      simp at this
    have h1 := Set.ncard_le_ncard hsplit (xPathsFrom_finite Y b).sdiff
    have h2 := Set.ncard_sdiff_singleton_add_one hsingle (xPathsFrom_finite Y b)
    have h3 : (xPathsFrom adj Y b).ncard ≤ pathCount adj b y := by
      unfold pathCount
      refine Set.ncard_le_ncard_of_injOn (fun ρ => ρ ++ [w, y]) ?_
        (fun _ _ _ _ h => List.append_cancel_right h) (pathSet_finite adj b y)
      rintro ρ ⟨hnd, hch, hh, hnotY⟩
      have hnd_out : (ρ ++ [w, y]).Nodup := by
        refine List.nodup_append.2 ⟨hnd, ?_, ?_⟩
        · simp [hwy_ne]
        · intro u hu v hv e
          subst e
          rcases List.mem_cons.1 hv with rfl | hv'
          · exact hnotY u hu hwY
          · simp only [List.mem_singleton] at hv'
            subst hv'
            exact hnotY u hu hy
      have hch_out : (ρ ++ [w, y]).IsChain adj := by
        refine hch.append (List.isChain_pair.2 hwy) fun u hu v hv => ?_
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        subst hv
        exact hX_to_w u (hnotY u (List.mem_of_getLast? hu))
      have hh_out : (ρ ++ [w, y]).head? = some b := by
        rw [List.head?_append, hh]
        rfl
      have hlast_out : (ρ ++ [w, y]).getLast? = some y := by
        rw [show ρ ++ [w, y] = (ρ ++ [w]) ++ [y] by simp, List.getLast?_concat]
      exact ⟨hnd_out, hch_out, hh_out, hlast_out⟩
    omega
  have hsum_old : (∑ b ∈ H, {ρ ∈ xPathsFrom adj Y b | 2 ≤ ρ.length}.ncard) + H.card ≤
      ∑ b ∈ H, pathCount adj b y := by
    have hle := Finset.sum_le_sum hold_bound
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle
    exact hle
  have hsum_pair : (∑ h ∈ H, (pathCount adj y h - 1)) + H.card ≤ ∑ h ∈ H, pathCount adj h y := by
    have heq : ∀ h ∈ H, (pathSet adj y h \ {[y, h]}).ncard = pathCount adj y h - 1 := by
      intro h hhH
      have hh := mem_headsAt.1 hhH
      have hp := Set.ncard_sdiff_singleton_add_one
        (pair_mem_pathSet adj y h hh.2 (fun e => hh.1 (e ▸ hy))) (pathSet_finite adj y h)
      unfold pathCount
      omega
    rw [← Finset.sum_congr rfl heq]
    omega
  have hsum_gain : (H.card : ℤ) ≤ ∑ h ∈ H, gain adj y h := by
    have hge : ∀ h ∈ H, 1 ≤ pathCount adj y h := fun h hhH =>
      one_le_pathCount adj ht.irr y h (mem_headsAt.1 hhH).2
    have hcongr : ∑ h ∈ H, gain adj y h =
        ∑ h ∈ H, ((pathCount adj h y : ℤ) - ((pathCount adj y h - 1 : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun h hhH => ?_
      have h1 := hge h hhH
      rw [gain_eq_pathDiff ht (mem_headsAt.1 hhH).2]
      omega
    rw [hcongr, Finset.sum_sub_distrib]
    have hnat : (∑ h ∈ H, (pathCount adj y h - 1) + H.card : ℤ) ≤
        (∑ h ∈ H, pathCount adj h y : ℤ) := by exact_mod_cast hsum_pair
    push_cast at hnat
    omega
  have hpos_card : (0 : ℤ) < H.card := by exact_mod_cast hH.card_pos
  have hpos_sum : 0 < ∑ h ∈ H, (1 : ℤ) * gain adj y h := by
    simp only [one_mul]
    omega
  have hgood : Good adj := by
    let E : Finset (Fin n × Fin n) := H.image (fun h => (y, h))
    have hsum_E : ∑ e ∈ E, (1 : ℤ) * gain adj e.1 e.2 = ∑ h ∈ H, (1 : ℤ) * gain adj y h := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact (Prod.mk.inj hab).2
    have hpos_E : 0 < ∑ e ∈ E, (1 : ℤ) * gain adj e.1 e.2 := hsum_E ▸ hpos_sum
    obtain ⟨⟨a, b⟩, he, hg⟩ := exists_pos_gain_of_weighted_sum (fun _ _ => by norm_num) hpos_E
    rw [Finset.mem_image] at he
    obtain ⟨h, hhH, hab⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    exact good_of_pos_gain ht (mem_headsAt.1 hhH).2 hg
  exact ⟨hsum_gain, hgood⟩

theorem shared_head_gain_sum (ht : Tour adj) {Y : Finset (Fin n)} {x : Fin n} (hx : x ∉ Y)
    (hshared : ∀ a b, a ∈ Y → b ∉ Y → adj a b → b = x)
    (hw : ∃ w ∉ Y, adj x w) (hT : (tailsAt adj Y x).Nonempty) :
    ((tailsAt adj Y x).card : ℤ) ≤ ∑ y ∈ tailsAt adj Y x, gain adj y x ∧ Good adj := by
  let adj' : Fin n → Fin n → Prop := fun u v => adj v u
  have hshared' : ∀ a b, a ∈ Yᶜ → b ∉ Yᶜ → adj' a b → a = x := by
    intro a b ha hb hba
    rw [Finset.mem_compl] at ha
    rw [Finset.mem_compl, not_not] at hb
    exact hshared b a hb ha hba
  have hw' : ∃ w ∈ Yᶜ, adj' w x := by
    obtain ⟨w, hw1, hw2⟩ := hw
    exact ⟨w, Finset.mem_compl.2 hw1, hw2⟩
  have hH' : (headsAt adj' Yᶜ x).Nonempty := by
    rwa [headsAt_flip]
  obtain ⟨hsum, hgood⟩ := shared_tail_gain_sum (adj := adj') (tour_flip ht)
    (Finset.mem_compl.2 hx) hshared' hw' hH'
  rw [headsAt_flip] at hsum
  have hcongr : ∑ y ∈ tailsAt adj Y x, gain adj' x y =
      ∑ y ∈ tailsAt adj Y x, gain adj y x := by
    refine Finset.sum_congr rfl fun y hy => ?_
    exact gain_flip ht (mem_tailsAt.1 hy).2
  rw [hcongr] at hsum
  exact ⟨hsum, good_flip hgood⟩

end SharedEndpoint


/-!
# Unrestricted fork injection and 4-edge bipartite cut classification

Proves the unrestricted-orientation fork theorem (`fork_good`) via product of disjoint ordered
path pairs, recovery of maximal side segments, exceptional direct path `[u, y]`, and extra
missed old path `[x0, c, u]`; then classifies all 4-edge bipartite cut shapes including `K_{2,2}`
and the converse fork (`two_sided_cut_good`).
-/



section SplitWhile

private def splitWhile {α : Type*} (p : α → Prop) [DecidablePred p] :
    List α → List α × List α
  | [] => ([], [])
  | a :: l => if p a then let q := splitWhile p l; (a :: q.1, q.2) else ([], a :: l)

private theorem splitWhile_append {α : Type*} (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, (splitWhile p l).1 ++ (splitWhile p l).2 = l
  | [] => rfl
  | a :: l => by
    unfold splitWhile
    split
    · simp [splitWhile_append p l]
    · rfl

private theorem splitWhile_fst {α : Type*} (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, ∀ x ∈ (splitWhile p l).1, p x
  | [] => by simp [splitWhile]
  | a :: l => by
    intro x hx
    unfold splitWhile at hx
    split at hx
    · next ha =>
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ha
      · exact splitWhile_fst p l x hx'
    · simp at hx

private theorem splitWhile_snd_head {α : Type*} (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, ∀ r ∈ (splitWhile p l).2.head?, ¬ p r
  | [] => by simp [splitWhile]
  | a :: l => by
    intro r hr
    unfold splitWhile at hr
    split at hr
    · exact splitWhile_snd_head p l r hr
    · next ha =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
      exact hr ▸ ha

private theorem splitWhile_eq_of {α : Type*} (p : α → Prop) [DecidablePred p] :
    ∀ (A B : List α), (∀ x ∈ A, p x) → (∀ r ∈ B.head?, ¬ p r) →
      splitWhile p (A ++ B) = (A, B)
  | [], B, _, hB => by
    cases B with
    | nil => rfl
    | cons b t =>
      have hb : ¬ p b := hB b rfl
      simp [splitWhile, hb]
  | a :: A, B, hA, hB => by
    have ha : p a := hA a (by simp)
    have ih := splitWhile_eq_of p A B (fun x hx => hA x (by simp [hx])) hB
    rw [List.cons_append, splitWhile, if_pos ha, ih]

private theorem head?_append_of_some {α : Type*} :
    ∀ {L1 L2 : List α} {a : α}, L1.head? = some a → (L1 ++ L2).head? = some a
  | [], _, _, h => by simp at h
  | x :: _, _, _, h => by simpa using h

end SplitWhile

/-! ## Unrestricted fork theorem -/

section Fork

/-- Configuration of an unrestricted fork cut `y -> x0, x1, x2` and `u -> x0`. -/
private structure ForkCfg {n : ℕ} (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) where
  ht : Tour adj
  y : Fin n
  u : Fin n
  x0 : Fin n
  x1 : Fin n
  x2 : Fin n
  hy : y ∈ Y
  hu : u ∈ Y
  huy : u ≠ y
  hx0 : x0 ∉ Y
  hx1 : x1 ∉ Y
  hx2 : x2 ∉ Y
  hx01 : x0 ≠ x1
  hx02 : x0 ≠ x2
  hx12 : x1 ≠ x2
  hcut : ∀ a b, a ∈ Y → b ∉ Y →
    (adj a b ↔ (a = y ∧ (b = x0 ∨ b = x1 ∨ b = x2)) ∨ (a = u ∧ b = x0))
  hdy : 3 ≤ (inInY adj Y y).card
  hdu : 1 ≤ (inInY adj Y u).card
  hdx0 : 2 ≤ (outInX adj Y x0).card

namespace ForkCfg

variable {n : ℕ} {adj : Fin n → Fin n → Prop} {Y : Finset (Fin n)} (F : ForkCfg adj Y)

theorem adj_ux0 : adj F.u F.x0 :=
  (F.hcut F.u F.x0 F.hu F.hx0).2 (Or.inr ⟨rfl, rfl⟩)

theorem adj_yx0 : adj F.y F.x0 :=
  (F.hcut F.y F.x0 F.hy F.hx0).2 (Or.inl ⟨rfl, Or.inl rfl⟩)

theorem adj_yx1 : adj F.y F.x1 :=
  (F.hcut F.y F.x1 F.hy F.hx1).2 (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)

theorem adj_yx2 : adj F.y F.x2 :=
  (F.hcut F.y F.x2 F.hy F.hx2).2 (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)

theorem ne_ux0 : F.u ≠ F.x0 := fun h => F.hx0 (h ▸ F.hu)

private def yPaths : Set (List (Fin n)) :=
  {U | U ∈ pathSet adj F.u F.y ∧ ∀ v ∈ U, v ∈ Y}

private def xPaths : Set (List (Fin n)) :=
  {V | V = [F.x0] ∨
    (V ∈ pathSet adj F.x1 F.x0 ∧ ∀ v ∈ V, v ∉ Y) ∨
    (V ∈ pathSet adj F.x2 F.x0 ∧ ∀ v ∈ V, v ∉ Y)}

private def rPairs : Set (List (Fin n) × List (Fin n)) :=
  {p | p.1.Nodup ∧ p.1.IsChain adj ∧ 2 ≤ p.1.length ∧ p.1.getLast? = some F.y ∧
    (∀ v ∈ p.1, v ∈ Y) ∧ p.2.Nodup ∧ p.2.IsChain adj ∧ p.2.getLast? = some F.u ∧
    (∀ v ∈ p.2, v ∈ Y) ∧ List.Disjoint p.1 p.2}

private def sPairs : Set (List (Fin n) × List (Fin n)) :=
  {p | p.1.Nodup ∧ p.1.IsChain adj ∧ p.1.head? = some F.x0 ∧ (∀ v ∈ p.1, v ∉ Y) ∧
    p.2.Nodup ∧ p.2.IsChain adj ∧ (p.2.head? = some F.x1 ∨ p.2.head? = some F.x2) ∧
    (∀ v ∈ p.2, v ∉ Y) ∧ List.Disjoint p.1 p.2}

private theorem nodup_set_finite : ({l : List (Fin n) | l.Nodup}).Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro l hl
  simpa using hl.length_le_card

private theorem yPaths_finite : F.yPaths.Finite :=
  nodup_set_finite.subset fun _ h => h.1.1

private theorem xPaths_finite : F.xPaths.Finite := by
  refine nodup_set_finite.subset ?_
  rintro V (rfl | ⟨h, _⟩ | ⟨h, _⟩)
  · simp
  · exact h.1
  · exact h.1

private theorem rPairs_finite : F.rPairs.Finite :=
  (nodup_set_finite.prod nodup_set_finite).subset fun _ h => ⟨h.1, h.2.2.2.2.2.1⟩

private theorem sPairs_finite : F.sPairs.Finite :=
  (nodup_set_finite.prod nodup_set_finite).subset fun _ h => ⟨h.1, h.2.2.2.2.1⟩

private theorem no_tail_in_suffix {L : List (Fin n)} (hch : L.IsChain adj)
    (hyL : F.y ∉ L) (huL : F.u ∉ L) (hL_last : ∀ z ∈ L.getLast?, z ∉ Y) :
    ∀ v ∈ L, v ∉ Y := by
  induction L with
  | nil => simp
  | cons a t ih =>
    intro v hv
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hv
      subst v
      exact hL_last a (by simp)
    | cons b t' =>
      have hrest := ih (List.isChain_cons_cons.1 hch).2
        (fun h => hyL (List.mem_cons_of_mem a h))
        (fun h => huL (List.mem_cons_of_mem a h))
        (fun z hz => hL_last z (by simpa using hz))
      rcases List.mem_cons.1 hv with rfl | hv'
      · intro haY
        have hbY : b ∉ Y := hrest b (by simp)
        have hab : adj v b := (List.isChain_cons_cons.1 hch).1
        rcases (F.hcut v b haY hbY).1 hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hyL (by simp)
        · exact huL (by simp)
      · exact hrest v hv'

private theorem new_le_mul :
    (pathSet adj F.u F.x0 \ {[F.u, F.x0]}).ncard ≤ F.yPaths.ncard * F.xPaths.ncard := by
  classical
  have himg : Set.InjOn (splitWhile (· ∈ Y)) (pathSet adj F.u F.x0 \ {[F.u, F.x0]}) := by
    intro π1 _ π2 _ heq
    rw [← splitWhile_append (· ∈ Y) π1, ← splitWhile_append (· ∈ Y) π2, heq]
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (splitWhile (· ∈ Y)) ?_ himg
    (F.yPaths_finite.prod F.xPaths_finite)
  rintro π ⟨⟨hnd, hch, hh, hlast⟩, hne⟩
  let U := (splitWhile (· ∈ Y) π).1
  let V := (splitWhile (· ∈ Y) π).2
  have hUV : U ++ V = π := splitWhile_append (· ∈ Y) π
  have hUY : ∀ v ∈ U, v ∈ Y := splitWhile_fst (· ∈ Y) π
  have hV_head : ∀ r ∈ V.head?, r ∉ Y := splitWhile_snd_head (· ∈ Y) π
  have hU_ne : U ≠ [] := by
    intro h
    have hπ : π = V := by rw [← hUV, h, List.nil_append]
    rw [hπ] at hh
    exact hV_head F.u (by simpa using hh) F.hu
  have hV_ne : V ≠ [] := by
    intro h
    have hπ : π = U := by rw [← hUV, h, List.append_nil]
    rw [hπ] at hlast
    exact F.hx0 (hUY F.x0 (List.mem_of_getLast? hlast))
  obtain ⟨z, hz⟩ : ∃ z, U.getLast? = some z :=
    ⟨U.getLast hU_ne, List.getLast?_eq_some_getLast hU_ne⟩
  obtain ⟨x', tV, htV⟩ : ∃ x' tV, V = x' :: tV := by
    cases hV : V with
    | nil => exact absurd hV hV_ne
    | cons x' tV => exact ⟨x', tV, rfl⟩
  have hzY : z ∈ Y := hUY z (List.mem_of_getLast? hz)
  have hx'Y : x' ∉ Y := hV_head x' (by simp [htV])
  have hπ' := hnd
  rw [← hUV] at hπ'
  have hnd_UV := List.nodup_append.1 hπ'
  have hch' := hch
  rw [← hUV] at hch'
  have hch_UV := List.isChain_append.1 hch'
  have hzx' : adj z x' := hch_UV.2.2 z hz x' (by simp [htV])
  have hU_head : U.head? = some F.u := by
    rw [← hUV, List.head?_append] at hh
    rcases U with _ | ⟨a, ta⟩
    · exact absurd rfl hU_ne
    · simpa using hh
  have hz_ne_u : z ≠ F.u := by
    rintro rfl
    have hU_eq : U = [F.u] := by
      have hU_ps : U ∈ pathSet adj F.u F.u := ⟨hnd_UV.1, hch_UV.1, hU_head, hz⟩
      rw [pathSet_self] at hU_ps
      exact hU_ps
    rcases (F.hcut F.u x' F.hu hx'Y).1 hzx' with ⟨huy, _⟩ | ⟨_, rfl⟩
    · exact F.huy huy
    · have hV_last : V.getLast? = some F.x0 := by
        rw [← hUV, List.getLast?_append] at hlast
        cases hV2 : V.getLast? with
        | none =>
          exfalso
          simp [htV] at hV2
        | some w =>
          rw [hV2] at hlast
          exact hlast
      have hV_ps : V ∈ pathSet adj F.x0 F.x0 :=
        ⟨hnd_UV.2.1, hch_UV.2.1, by simp [htV], hV_last⟩
      rw [pathSet_self] at hV_ps
      have hV_eq : V = [F.x0] := hV_ps
      have hπ_eq : π = [F.u, F.x0] := by rw [← hUV, hU_eq, hV_eq]; rfl
      exact hne hπ_eq
  have hzx'_cases := (F.hcut z x' hzY hx'Y).1 hzx'
  have hzy : z = F.y := by
    rcases hzx'_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rfl
    · exact absurd rfl hz_ne_u
  subst hzy
  have hU_mem : U ∈ F.yPaths := ⟨⟨hnd_UV.1, hch_UV.1, hU_head, hz⟩, hUY⟩
  have hy_not_V : F.y ∉ V := fun h => hnd_UV.2.2 F.y (List.mem_of_getLast? hz) F.y h rfl
  have hu_not_V : F.u ∉ V := fun h => hnd_UV.2.2 F.u (List.mem_of_mem_head? hU_head) F.u h rfl
  have hV_last : V.getLast? = some F.x0 := by
    rw [← hUV, List.getLast?_append] at hlast
    cases hV2 : V.getLast? with
    | none => exfalso; simp [htV] at hV2
    | some w => rw [hV2] at hlast; exact hlast
  have hV_notY : ∀ v ∈ V, v ∉ Y :=
    F.no_tail_in_suffix hch_UV.2.1 hy_not_V hu_not_V fun w hw => by
      rw [hV_last, Option.mem_def, Option.some.injEq] at hw
      exact hw ▸ F.hx0
  have hV_mem : V ∈ F.xPaths := by
    rcases hzx'_cases with ⟨_, rfl | rfl | rfl⟩ | ⟨hzu, _⟩
    · left
      have hV_ps : V ∈ pathSet adj F.x0 F.x0 := ⟨hnd_UV.2.1, hch_UV.2.1, by simp [htV], hV_last⟩
      rwa [pathSet_self] at hV_ps
    · right; left
      exact ⟨⟨hnd_UV.2.1, hch_UV.2.1, by simp [htV], hV_last⟩, hV_notY⟩
    · right; right
      exact ⟨⟨hnd_UV.2.1, hch_UV.2.1, by simp [htV], hV_last⟩, hV_notY⟩
    · exact absurd hzu hz_ne_u
  exact ⟨hU_mem, hV_mem⟩

private theorem exists_out_x0_ne_x1 : ∃ c ∈ outInX adj Y F.x0, c ≠ F.x1 := by
  classical
  by_cases h1 : F.x1 ∈ outInX adj Y F.x0
  · have hcard := Finset.card_erase_of_mem h1
    have hdx := F.hdx0
    have hpos : 0 < ((outInX adj Y F.x0).erase F.x1).card := by omega
    obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_erase] at hc
    exact ⟨c, hc.2, hc.1⟩
  · have hdx := F.hdx0
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < (outInX adj Y F.x0).card)
    exact ⟨c, hc, fun h => h1 (h ▸ hc)⟩

private theorem old_ge_mul_add_one :
    F.rPairs.ncard * F.sPairs.ncard + 1 ≤ pathCount adj F.x0 F.u := by
  classical
  obtain ⟨c, hc_mem, _⟩ := F.exists_out_x0_ne_x1
  rw [mem_outInX] at hc_mem
  obtain ⟨hcY, hx0c⟩ := hc_mem
  have hc_ne0 : c ≠ F.x0 := (ne_of_adj F.ht hx0c).symm
  have hcu : adj c F.u := by
    apply adj_of_not_adj F.ht (fun h => by subst h; exact hcY F.hu)
    intro huc
    rcases (F.hcut F.u c F.hu hcY).1 huc with ⟨huy, _⟩ | ⟨_, hcx0⟩
    · exact F.huy huy
    · exact hc_ne0 hcx0
  have hshort : [F.x0, c, F.u] ∈ pathSet adj F.x0 F.u := by
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨fun h => h.elim (fun h => hc_ne0 h.symm) (fun h => F.ne_ux0 h.symm),
        fun h => hcY (h ▸ F.hu)⟩
    · rw [List.isChain_cons_cons, List.isChain_pair]
      exact ⟨hx0c, hcu⟩
  let glue (q : (List (Fin n) × List (Fin n)) × (List (Fin n) × List (Fin n))) : List (Fin n) :=
    q.2.1 ++ q.1.1 ++ q.2.2 ++ q.1.2
  let imgSet : Set (List (Fin n)) := glue '' (F.rPairs ×ˢ F.sPairs)
  have hglue_mem : ∀ q ∈ F.rPairs ×ˢ F.sPairs,
      glue q ∈ pathSet adj F.x0 F.u ∧ 4 ≤ (glue q).length := by
    rintro ⟨⟨U, V'⟩, ⟨L, M⟩⟩ ⟨hR, hS⟩
    obtain ⟨hUnd, hUch, hUlen, hUlast, hUY, hVnd, hVch, hVlast, hVY, hUVdisj⟩ := hR
    obtain ⟨hLnd, hLch, hLhead, hLY, hMnd, hMch, hMhead, hMY, hLMdisj⟩ := hS
    have hU_ne : U ≠ [] := by rintro rfl; simp at hUlen
    have hV_ne : V' ≠ [] := by rintro rfl; simp at hVlast
    have hL_ne : L ≠ [] := by rintro rfl; simp at hLhead
    have hM_ne : M ≠ [] := by rintro rfl; rcases hMhead with h1 | h1 <;> simp at h1
    obtain ⟨lLast, hlLast⟩ : ∃ lLast, L.getLast? = some lLast :=
      ⟨L.getLast hL_ne, List.getLast?_eq_some_getLast hL_ne⟩
    obtain ⟨uHead, huHead⟩ : ∃ uHead, U.head? = some uHead :=
      ⟨U.head hU_ne, List.head?_eq_some_head hU_ne⟩
    obtain ⟨mHead, hmHead⟩ : ∃ mHead, M.head? = some mHead := by
      rcases hMhead with h1 | h1
      · exact ⟨F.x1, h1⟩
      · exact ⟨F.x2, h1⟩
    obtain ⟨mLast, hmLast⟩ : ∃ mLast, M.getLast? = some mLast :=
      ⟨M.getLast hM_ne, List.getLast?_eq_some_getLast hM_ne⟩
    obtain ⟨vHead, hvHead⟩ : ∃ vHead, V'.head? = some vHead :=
      ⟨V'.head hV_ne, List.head?_eq_some_head hV_ne⟩
    have hlLast_X : lLast ∉ Y := hLY lLast (List.mem_of_getLast? hlLast)
    have huHead_Y : uHead ∈ Y := hUY uHead (List.mem_of_mem_head? huHead)
    have hmLast_X : mLast ∉ Y := hMY mLast (List.mem_of_getLast? hmLast)
    have hvHead_Y : vHead ∈ Y := hVY vHead (List.mem_of_mem_head? hvHead)
    have huHead_ne_y : uHead ≠ F.y := by
      intro h
      have huHead' : U.head? = some F.y := h ▸ huHead
      have hlen1 := (pathSet_self adj F.y).subset ⟨hUnd, hUch, huHead', hUlast⟩
      rw [Set.mem_singleton_iff] at hlen1
      rw [hlen1] at hUlen
      simp at hUlen
    have huHead_ne_u : uHead ≠ F.u := by
      intro h
      exact hUVdisj (h ▸ List.mem_of_mem_head? huHead) (List.mem_of_getLast? hVlast)
    have hLU_adj : adj lLast uHead := by
      apply adj_of_not_adj F.ht (fun h => by subst h; exact hlLast_X huHead_Y)
      intro hUL
      rcases (F.hcut uHead lLast huHead_Y hlLast_X).1 hUL with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huHead_ne_y h1
      · exact huHead_ne_u h1
    have hUM_adj : adj F.y mHead := by
      rcases hMhead with h1 | h1
      · rw [h1] at hmHead
        obtain rfl := Option.some.inj hmHead
        exact F.adj_yx1
      · rw [h1] at hmHead
        obtain rfl := Option.some.inj hmHead
        exact F.adj_yx2
    have hvHead_ne_y : vHead ≠ F.y := by
      intro h
      exact hUVdisj (List.mem_of_getLast? hUlast) (h ▸ List.mem_of_mem_head? hvHead)
    have hmLast_ne_x0 : mLast ≠ F.x0 := by
      intro h
      exact hLMdisj (List.mem_of_mem_head? hLhead) (h ▸ List.mem_of_getLast? hmLast)
    have hMV_adj : adj mLast vHead := by
      apply adj_of_not_adj F.ht (fun h => by subst h; exact hmLast_X hvHead_Y)
      intro hVM
      rcases (F.hcut vHead mLast hvHead_Y hmLast_X).1 hVM with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hvHead_ne_y h1
      · exact hmLast_ne_x0 h2
    have hnd_out : (L ++ U ++ M ++ V').Nodup := by
      have hLM_nd : (L ++ M).Nodup :=
        List.nodup_append.2 ⟨hLnd, hMnd, fun a ha b hb e => hLMdisj ha (e ▸ hb)⟩
      have hUV_nd : (U ++ V').Nodup :=
        List.nodup_append.2 ⟨hUnd, hVnd, fun a ha b hb e => hUVdisj ha (e ▸ hb)⟩
      have h1 : (L ++ U ++ M ++ V').Perm ((L ++ M) ++ (U ++ V')) := by
        simpa [List.append_assoc] using List.Perm.append_left L
          (List.Perm.append_right V' (List.perm_append_comm (l₁ := U) (l₂ := M)))
      refine h1.nodup_iff.2 (List.nodup_append.2 ⟨hLM_nd, hUV_nd, fun a ha b hb e => ?_⟩)
      subst e
      have haX : a ∉ Y := by
        rcases List.mem_append.1 ha with h | h
        · exact hLY a h
        · exact hMY a h
      have haY : a ∈ Y := by
        rcases List.mem_append.1 hb with h | h
        · exact hUY a h
        · exact hVY a h
      exact haX haY
    have hch_UMV : (U ++ M ++ V').IsChain adj := by
      rw [List.append_assoc]
      refine hUch.append (hMch.append hVch fun a ha b hb => ?_) fun a ha b hb => ?_
      · rw [hmLast, Option.mem_def, Option.some.injEq] at ha
        rw [hvHead, Option.mem_def, Option.some.injEq] at hb
        subst a b
        exact hMV_adj
      · rw [hUlast, Option.mem_def, Option.some.injEq] at ha
        rw [head?_append_of_some hmHead, Option.mem_def, Option.some.injEq] at hb
        subst a b
        exact hUM_adj
    have hch_out : (L ++ U ++ M ++ V').IsChain adj := by
      rw [List.append_assoc, List.append_assoc]
      refine hLch.append ?_ fun a ha b hb => ?_
      · rw [← List.append_assoc]
        exact hch_UMV
      · rw [hlLast, Option.mem_def, Option.some.injEq] at ha
        rw [← List.append_assoc, head?_append_of_some (head?_append_of_some huHead),
          Option.mem_def, Option.some.injEq] at hb
        subst a b
        exact hLU_adj
    have hh_out : (L ++ U ++ M ++ V').head? = some F.x0 := by
      rw [List.append_assoc, List.append_assoc]
      exact head?_append_of_some hLhead
    have hlast_out : (L ++ U ++ M ++ V').getLast? = some F.u := by
      rw [List.getLast?_append, hVlast]
      rfl
    have hlen_out : 4 ≤ (L ++ U ++ M ++ V').length := by
      have h1 : 1 ≤ L.length := List.length_pos_of_ne_nil hL_ne
      have h2 : 1 ≤ M.length := List.length_pos_of_ne_nil hM_ne
      have h3 : 1 ≤ V'.length := List.length_pos_of_ne_nil hV_ne
      dsimp only at hUlen
      simp only [List.length_append]
      omega
    exact ⟨⟨hnd_out, hch_out, hh_out, hlast_out⟩, hlen_out⟩
  have hinj : Set.InjOn glue (F.rPairs ×ˢ F.sPairs) := by
    rintro ⟨⟨U1, V1⟩, ⟨L1, M1⟩⟩ h1 ⟨⟨U2, V2⟩, ⟨L2, M2⟩⟩ h2 heq
    have rec_split : ∀ (U V' L M : List (Fin n)),
        ((U, V'), (L, M)) ∈ F.rPairs ×ˢ F.sPairs →
          ((splitWhile (· ∉ Y) (L ++ U ++ M ++ V')).1,
           (splitWhile (· ∈ Y) (splitWhile (· ∉ Y) (L ++ U ++ M ++ V')).2).1,
           (splitWhile (· ∉ Y) (splitWhile (· ∈ Y) (splitWhile (· ∉ Y) (L ++ U ++ M ++ V')).2).2).1,
           (splitWhile (· ∉ Y) (splitWhile (· ∈ Y) (splitWhile (· ∉ Y) (L ++ U ++ M ++ V')).2).2).2) =
            (L, U, M, V') := by
      intro U V' L M ⟨hR, hS⟩
      have hU_ne : U ≠ [] := by intro h; have := hR.2.2.1; simp [h] at this
      have hM_ne : M ≠ [] := by
        intro h
        rcases hS.2.2.2.2.2.2.1 with h1 | h1 <;> simp [h] at h1
      have hU_h : ∀ r ∈ (U ++ M ++ V').head?, r ∈ Y := by
        intro r hr
        cases hU : U with
        | nil => exact absurd hU hU_ne
        | cons u0 tu =>
          rw [List.append_assoc, head?_append_of_some (by rw [hU]; rfl : U.head? = some u0),
            Option.mem_def, Option.some.injEq] at hr
          subst r
          exact hR.2.2.2.2.1 u0 (by rw [hU]; simp)
      have hM_h : ∀ r ∈ (M ++ V').head?, r ∉ Y := by
        intro r hr
        cases hM : M with
        | nil => exact absurd hM hM_ne
        | cons m0 tm =>
          rw [head?_append_of_some (by rw [hM]; rfl : M.head? = some m0),
            Option.mem_def, Option.some.injEq] at hr
          subst r
          exact hS.2.2.2.2.2.2.2.1 m0 (by rw [hM]; simp)
      have hV_h : ∀ r ∈ V'.head?, r ∈ Y := fun r hr =>
        hR.2.2.2.2.2.2.2.2.1 r (List.mem_of_mem_head? hr)
      have hs1 : splitWhile (· ∉ Y) (L ++ U ++ M ++ V') = (L, U ++ M ++ V') := by
        rw [show L ++ U ++ M ++ V' = L ++ (U ++ M ++ V') by simp [List.append_assoc]]
        exact splitWhile_eq_of (· ∉ Y) L (U ++ M ++ V') hS.2.2.2.1
          (fun r hr => not_not.2 (hU_h r hr))
      have hs2 : splitWhile (· ∈ Y) (U ++ M ++ V') = (U, M ++ V') := by
        rw [List.append_assoc]
        exact splitWhile_eq_of (· ∈ Y) U (M ++ V') hR.2.2.2.2.1 hM_h
      have hs3 : splitWhile (· ∉ Y) (M ++ V') = (M, V') :=
        splitWhile_eq_of (· ∉ Y) M V' hS.2.2.2.2.2.2.2.1 (fun r hr => not_not.2 (hV_h r hr))
      rw [hs1, hs2, hs3]
    have r1 := rec_split U1 V1 L1 M1 h1
    have r2 := rec_split U2 V2 L2 M2 h2
    dsimp only [glue] at heq
    rw [heq] at r1
    rw [r1] at r2
    simp only [Prod.mk.injEq] at r2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := r2
    rfl
  have hnot : [F.x0, c, F.u] ∉ imgSet := by
    rintro ⟨q, hq, heq⟩
    have hlen := (hglue_mem q hq).2
    rw [heq] at hlen
    simp at hlen
  have hsub : insert [F.x0, c, F.u] imgSet ⊆ pathSet adj F.x0 F.u := by
    rintro l (rfl | ⟨q, hq, rfl⟩)
    · exact hshort
    · exact (hglue_mem q hq).1
  have himg_fin : imgSet.Finite := (F.rPairs_finite.prod F.sPairs_finite).image glue
  have h1 := Set.ncard_le_ncard hsub (pathSet_finite adj F.x0 F.u)
  rw [Set.ncard_insert_of_notMem hnot himg_fin, hinj.ncard_image, Set.ncard_prod] at h1
  exact h1

private theorem yPaths_le_rPairs : F.yPaths.ncard ≤ F.rPairs.ncard := by
  classical
  let f (U0 : List (Fin n)) : List (Fin n) × List (Fin n) := (U0.tail, [F.u])
  have hf_sub : f '' (F.yPaths \ {[F.u, F.y]}) ⊆ {p ∈ F.rPairs | p.2.length = 1} := by
    rintro p ⟨U0, ⟨⟨⟨hnd, hch, hh, hlast⟩, hUY⟩, hne⟩, rfl⟩
    dsimp only [f]
    obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
    have htlen : 2 ≤ t.length := by
      rcases t with _ | ⟨a, _ | ⟨b, t'⟩⟩
      · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact absurd hlast F.huy
      · have ha : a = F.y := by simpa using hlast
        subst a
        exact absurd rfl hne
      · simp
    rcases t with _ | ⟨a, t'⟩
    · simp at htlen
    have hnd' := List.nodup_cons.1 hnd
    have hch' := List.isChain_cons_cons.1 hch
    have hlast_t : (a :: t').getLast? = some F.y := by simpa using hlast
    refine ⟨⟨hnd'.2, hch'.2, htlen, hlast_t,
      fun v hv => hUY v (List.mem_cons_of_mem F.u (by simpa using hv)),
      List.nodup_singleton F.u, List.isChain_singleton F.u, rfl,
      fun v hv => by simp only [List.mem_singleton] at hv; exact hv ▸ F.hu,
      fun v hv1 hv2 => ?_⟩, rfl⟩
    simp only [List.mem_singleton] at hv2
    exact hnd'.1 (hv2 ▸ hv1)
  have hf_inj : Set.InjOn f (F.yPaths \ {[F.u, F.y]}) := by
    intro U1 h1 U2 h2 heq
    obtain ⟨t1, rfl⟩ := exists_eq_cons_of_head? h1.1.1.2.2.1
    obtain ⟨t2, rfl⟩ := exists_eq_cons_of_head? h2.1.1.2.2.1
    have ht := (Prod.mk.inj heq).1
    simp only [List.tail_cons] at ht
    rw [ht]
  have h1 : (F.yPaths \ {[F.u, F.y]}).ncard ≤ {p ∈ F.rPairs | p.2.length = 1}.ncard := by
    rw [← hf_inj.ncard_image]
    exact Set.ncard_le_ncard hf_sub (F.rPairs_finite.subset fun _ h => h.1)
  by_cases hdir : [F.u, F.y] ∈ F.yPaths
  · have huy_adj : adj F.u F.y := List.isChain_pair.1 hdir.1.2.1
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.1 F.hdu
    rw [mem_inInY] at hw_mem
    obtain ⟨hwY, hwu⟩ := hw_mem
    have hwy : w ≠ F.y := by
      rintro rfl
      exact not_adj_of_adj F.ht huy_adj hwu
    have hwu_ne : w ≠ F.u := ne_of_adj F.ht hwu
    have hz_pos : 0 < (((inInY adj Y F.y).erase F.u).erase w).card := by
      have ha : (inInY adj Y F.y).card - 1 ≤ ((inInY adj Y F.y).erase F.u).card := by
        by_cases hu : F.u ∈ inInY adj Y F.y
        · rw [Finset.card_erase_of_mem hu]
        · rw [Finset.erase_eq_self.2 hu]; omega
      have hb : ((inInY adj Y F.y).erase F.u).card - 1 ≤
          (((inInY adj Y F.y).erase F.u).erase w).card := by
        by_cases hw' : w ∈ (inInY adj Y F.y).erase F.u
        · rw [Finset.card_erase_of_mem hw']
        · rw [Finset.erase_eq_self.2 hw']; omega
      have hdy' := F.hdy
      omega
    obtain ⟨z, hz_mem⟩ := Finset.card_pos.1 hz_pos
    rw [Finset.mem_erase, Finset.mem_erase, mem_inInY] at hz_mem
    obtain ⟨hzw, hzu, hzY, hzy⟩ := hz_mem
    have hzy_ne : z ≠ F.y := ne_of_adj F.ht hzy
    let p0 : List (Fin n) × List (Fin n) := ([z, F.y], [w, F.u])
    have hp0_mem : p0 ∈ F.rPairs := by
      refine ⟨?_, List.isChain_pair.2 hzy, by simp [p0], rfl, ?_,
        ?_, List.isChain_pair.2 hwu, rfl, ?_, ?_⟩
      · dsimp [p0]; simp [hzy_ne]
      · intro v hv; dsimp [p0] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hzY
        · exact F.hy
      · dsimp [p0]; simp [hwu_ne]
      · intro v hv; dsimp [p0] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hwY
        · exact F.hu
      · intro v hv1 hv2
        dsimp [p0] at hv1 hv2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
        · exact hzw h
        · exact hzu h
        · exact hwy h.symm
        · exact F.huy h.symm
    have hp0_not : p0 ∉ {p ∈ F.rPairs | p.2.length = 1} := by
      intro h
      have := h.2
      dsimp [p0] at this
      omega
    have hsub2 : insert p0 {p ∈ F.rPairs | p.2.length = 1} ⊆ F.rPairs := by
      rintro p (rfl | hp)
      · exact hp0_mem
      · exact hp.1
    have h2 := Set.ncard_le_ncard hsub2 F.rPairs_finite
    rw [Set.ncard_insert_of_notMem hp0_not (F.rPairs_finite.subset fun _ h => h.1)] at h2
    have h3 := Set.ncard_sdiff_singleton_add_one hdir F.yPaths_finite
    omega
  · have hdiff : F.yPaths \ {[F.u, F.y]} = F.yPaths := Set.sdiff_singleton_eq_self hdir
    rw [hdiff] at h1
    have h2 := Set.ncard_le_ncard (fun _ (h : _ ∈ {p ∈ F.rPairs | p.2.length = 1}) => h.1)
      F.rPairs_finite
    omega

private theorem xPaths_le_sPairs : F.xPaths.ncard ≤ F.sPairs.ncard := by
  classical
  obtain ⟨c, hc_mem, hc_ne1⟩ := F.exists_out_x0_ne_x1
  rw [mem_outInX] at hc_mem
  obtain ⟨hcY, hx0c⟩ := hc_mem
  have hc_ne0 : c ≠ F.x0 := (ne_of_adj F.ht hx0c).symm
  let f (V : List (Fin n)) : List (Fin n) × List (Fin n) := ([F.x0], V.dropLast)
  have hf_sub : f '' (F.xPaths \ {[F.x0]}) ⊆ {p ∈ F.sPairs | p.1.length = 1} := by
    rintro p ⟨V, ⟨hV, hne⟩, rfl⟩
    dsimp only [f]
    have hV_ps : (V ∈ pathSet adj F.x1 F.x0 ∨ V ∈ pathSet adj F.x2 F.x0) ∧ ∀ v ∈ V, v ∉ Y := by
      rcases hV with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd rfl hne
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr h1, h2⟩
    obtain ⟨hVps, hVnotY⟩ := hV_ps
    have hnd : V.Nodup := by rcases hVps with h | h <;> exact h.1
    have hch : V.IsChain adj := by rcases hVps with h | h <;> exact h.2.1
    have hh : V.head? = some F.x1 ∨ V.head? = some F.x2 := by
      rcases hVps with h | h
      · exact Or.inl h.2.2.1
      · exact Or.inr h.2.2.1
    have hlast : V.getLast? = some F.x0 := by rcases hVps with h | h <;> exact h.2.2.2
    obtain ⟨M, b, hMb⟩ : ∃ M b, V = M ++ [b] := by
      rcases List.eq_nil_or_concat V with rfl | ⟨M, b, hMb⟩
      · simp at hlast
      · exact ⟨M, b, by simpa [List.concat_eq_append] using hMb⟩
    have hb : b = F.x0 := by
      rw [hMb, List.getLast?_concat] at hlast
      exact Option.some.inj hlast
    subst hb
    rw [hMb] at hnd hch hh hVnotY
    have hM_ne : M ≠ [] := by
      rintro rfl
      rcases hh with h1 | h1
      · simp only [List.nil_append, List.head?_singleton, Option.some.injEq] at h1
        exact F.hx01 h1
      · simp only [List.nil_append, List.head?_singleton, Option.some.injEq] at h1
        exact F.hx02 h1
    have hM_head : M.head? = some F.x1 ∨ M.head? = some F.x2 := by
      rcases M with _ | ⟨m0, tm⟩
      · exact absurd rfl hM_ne
      · simpa using hh
    have hx0_not_M : F.x0 ∉ M := fun h =>
      (List.nodup_append.1 hnd).2.2 F.x0 h F.x0 (by simp) rfl
    have hdrop : (M ++ [F.x0]).dropLast = M := List.dropLast_concat
    rw [hMb, hdrop]
    refine ⟨⟨List.nodup_singleton F.x0, List.isChain_singleton F.x0, rfl,
      fun v hv => by simp only [List.mem_singleton] at hv; exact hv ▸ F.hx0,
      (List.nodup_append.1 hnd).1, (List.isChain_append.1 hch).1, hM_head,
      fun v hv => hVnotY v (List.mem_append_left _ hv), ?_⟩, rfl⟩
    · intro v hv1 hv2
      simp only [List.mem_singleton] at hv1
      exact hx0_not_M (hv1 ▸ hv2)
  have hf_inj : Set.InjOn f (F.xPaths \ {[F.x0]}) := by
    intro V1 h1 V2 h2 heq
    have hrec : ∀ V ∈ F.xPaths \ {[F.x0]}, V.dropLast ++ [F.x0] = V := by
      intro V hV
      have hlast : V.getLast? = some F.x0 := by
        rcases hV.1 with rfl | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd rfl hV.2
        · exact h.2.2.2
        · exact h.2.2.2
      rcases List.eq_nil_or_concat V with rfl | ⟨M, b, hMb⟩
      · simp at hlast
      · rw [List.concat_eq_append] at hMb
        rw [hMb, List.getLast?_concat] at hlast
        obtain rfl := Option.some.inj hlast
        rw [hMb, List.dropLast_concat]
    have hd : V1.dropLast = V2.dropLast := (Prod.mk.inj heq).2
    rw [← hrec V1 h1, ← hrec V2 h2, hd]
  have h1 : (F.xPaths \ {[F.x0]}).ncard ≤ {p ∈ F.sPairs | p.1.length = 1}.ncard := by
    rw [← hf_inj.ncard_image]
    exact Set.ncard_le_ncard hf_sub (F.sPairs_finite.subset fun _ h => h.1)
  let p0 : List (Fin n) × List (Fin n) := ([F.x0, c], [F.x1])
  have hp0_mem : p0 ∈ F.sPairs := by
    refine ⟨?_, List.isChain_pair.2 hx0c, rfl, ?_,
      List.nodup_singleton F.x1, List.isChain_singleton F.x1, Or.inl rfl,
      fun v hv => by dsimp [p0] at hv; simp only [List.mem_singleton] at hv; exact hv ▸ F.hx1, ?_⟩
    · show ([F.x0, c] : List (Fin n)).Nodup
      simp [hc_ne0.symm]
    · intro v hv
      dsimp [p0] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact F.hx0
      · exact hcY
    · intro v hv1 hv2
      dsimp [p0] at hv1 hv2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
      rcases hv2 with rfl
      rcases hv1 with h | h
      · exact F.hx01 h.symm
      · exact hc_ne1 h.symm
  have hp0_not : p0 ∉ {p ∈ F.sPairs | p.1.length = 1} := by
    intro h
    have := h.2
    dsimp [p0] at this
    omega
  have hsub2 : insert p0 {p ∈ F.sPairs | p.1.length = 1} ⊆ F.sPairs := by
    rintro p (rfl | hp)
    · exact hp0_mem
    · exact hp.1
  have h2 := Set.ncard_le_ncard hsub2 F.sPairs_finite
  rw [Set.ncard_insert_of_notMem hp0_not (F.sPairs_finite.subset fun _ h => h.1)] at h2
  have hx0_mem : [F.x0] ∈ F.xPaths := Or.inl rfl
  have h3 := Set.ncard_sdiff_singleton_add_one hx0_mem F.xPaths_finite
  omega

theorem fork_good : pathCount adj F.u F.x0 ≤ pathCount adj F.x0 F.u ∧ Good adj := by
  have hnew := F.new_le_mul
  have hold := F.old_ge_mul_add_one
  have hy := F.yPaths_le_rPairs
  have hx := F.xPaths_le_sPairs
  have hmul : F.yPaths.ncard * F.xPaths.ncard ≤ F.rPairs.ncard * F.sPairs.ncard :=
    Nat.mul_le_mul hy hx
  have hpair := Set.ncard_sdiff_singleton_add_one
    (pair_mem_pathSet adj F.u F.x0 F.adj_ux0 F.ne_ux0) (pathSet_finite adj F.u F.x0)
  have hle : pathCount adj F.u F.x0 ≤ pathCount adj F.x0 F.u := by
    unfold pathCount at hold ⊢
    omega
  exact ⟨hle, F.u, F.x0, F.adj_ux0, hle⟩

end ForkCfg

end Fork

/-! ## Classification of 4-edge bipartite cut shapes -/

section Classification

open scoped Classical

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

/-- `y` prefers its out-neighbour `x` across the cut when `x` beats all other heads of `y`. -/
private def PrefersHead (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (y x : Fin n) : Prop :=
  ∀ x' ∉ Y, x' ≠ x → adj y x' → adj x x'

/-- `x` prefers its in-neighbour `y` across the cut when every other tail of `x` beats `y`. -/
private def PrefersTail (adj : Fin n → Fin n → Prop) (Y : Finset (Fin n)) (x y : Fin n) : Prop :=
  ∀ y' ∈ Y, y' ≠ y → adj y' x → adj y' y

theorem no_bypass_of_prefers (ht : Tour adj) {Y : Finset (Fin n)} {y x : Fin n}
    (_hy : y ∈ Y) (_hx : x ∉ Y) (hph : PrefersHead adj Y y x) (hpt : PrefersTail adj Y x y) :
    ¬ HasBypass adj y x := by
  rintro ⟨z, hyz, hzx⟩
  by_cases hz : z ∈ Y
  · exact not_adj_of_adj ht hyz (hpt z hz (ne_of_adj ht hyz).symm hzx)
  · exact not_adj_of_adj ht hzx (hph z hz (ne_of_adj ht hzx) hyz)

private theorem cut_sum_heads {Y : Finset (Fin n)} :
    ∑ y ∈ Y, (headsAt adj Y y).card = (outArcs adj Y).ncard := by
  classical
  let B : Finset (Fin n × Fin n) := (Set.toFinite (outArcs adj Y)).toFinset
  have hB_card : B.card = (outArcs adj Y).ncard := by
    rw [← Set.ncard_coe_finset B]
    congr 1
    ext p
    simp [B]
  rw [← hB_card]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := B) (t := Y)
    (fun e he => by
      have he' : e ∈ outArcs adj Y := (Set.Finite.mem_toFinset _).1 he
      exact he'.1)
  rw [hfib]
  refine Finset.sum_congr rfl fun y hy => ?_
  symm
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_filter] at hab
    have he' : (a, b) ∈ outArcs adj Y := (Set.Finite.mem_toFinset _).1 hab.1
    obtain ⟨_, rfl⟩ := hab
    exact mem_headsAt.2 ⟨he'.2.1, he'.2.2⟩
  · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hb
    rw [Finset.mem_filter] at h1 h2
    exact Prod.ext (h1.2.trans h2.2.symm) hb
  · intro x hx
    rw [mem_headsAt] at hx
    refine ⟨(y, x), Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨hy, hx.1, hx.2⟩, rfl⟩, rfl⟩

private theorem cut_sum_tails {Y : Finset (Fin n)} :
    ∑ x ∈ Yᶜ, (tailsAt adj Y x).card = (outArcs adj Y).ncard := by
  have h := cut_sum_heads (adj := fun u v => adj v u) (Y := Yᶜ)
  rw [ncard_outArcs_flip, compl_compl] at h
  have hcongr : ∑ x ∈ Yᶜ, (headsAt (fun u v => adj v u) Yᶜ x).card =
      ∑ x ∈ Yᶜ, (tailsAt adj Y x).card := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [headsAt_flip]
  rw [← hcongr]
  exact h

private theorem badHead_bound (ht : Tour adj) {Y : Finset (Fin n)} {y : Fin n}
    (h2 : (headsAt adj Y y).card ≤ 2) :
    ((headsAt adj Y y).filter (fun x => ¬ PrefersHead adj Y y x)).card ≤
      if (headsAt adj Y y).card = 2 then 1 else 0 := by
  classical
  by_cases h0 : (headsAt adj Y y).card = 0
  · rw [h0, if_neg (by decide)]
    rw [Finset.card_eq_zero.1 h0]
    simp
  by_cases h1 : (headsAt adj Y y).card = 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    rw [h1, if_neg (by decide)]
    refine Nat.le_zero.2 (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x' hx' => ?_))
    rw [hx, Finset.mem_singleton] at hx'
    subst hx'
    intro hph
    apply hph
    intro z hz hne hyz
    have hz_mem : z ∈ headsAt adj Y y := mem_headsAt.2 ⟨hz, hyz⟩
    rw [hx, Finset.mem_singleton] at hz_mem
    exact absurd hz_mem hne
  have hc2 : (headsAt adj Y y).card = 2 := by omega
  rw [if_pos hc2]
  obtain ⟨x1, x2, hne, hset⟩ := Finset.card_eq_two.1 hc2
  have hpref_one : PrefersHead adj Y y x1 ∨ PrefersHead adj Y y x2 := by
    by_cases h12 : adj x1 x2
    · left
      intro z hz hzx1 hyz
      have hz_mem : z ∈ headsAt adj Y y := mem_headsAt.2 ⟨hz, hyz⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl
      · exact absurd rfl hzx1
      · exact h12
    · right
      have h21 : adj x2 x1 := adj_of_not_adj ht hne h12
      intro z hz hzx2 hyz
      have hz_mem : z ∈ headsAt adj Y y := mem_headsAt.2 ⟨hz, hyz⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl
      · exact h21
      · exact absurd rfl hzx2
  rcases hpref_one with hp1 | hp2
  · have hsub : (headsAt adj Y y).filter (fun x => ¬ PrefersHead adj Y y x) ⊆ {x2} := by
      intro x hx
      rw [Finset.mem_filter, hset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.1 with rfl | rfl
      · exact absurd hp1 hx.2
      · simp
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : (headsAt adj Y y).filter (fun x => ¬ PrefersHead adj Y y x) ⊆ {x1} := by
      intro x hx
      rw [Finset.mem_filter, hset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.1 with rfl | rfl
      · simp
      · exact absurd hp2 hx.2
    exact (Finset.card_le_card hsub).trans (by simp)

private theorem three_tail_good (ht : Tour adj) {Y : Finset (Fin n)} (hdeg : EndpointDegCond adj Y)
    (h4 : (outArcs adj Y).ncard = 4) {y : Fin n} (hy : y ∈ Y)
    (h3 : (headsAt adj Y y).card = 3) : Good adj := by
  classical
  have hsum := cut_sum_heads (adj := adj) (Y := Y)
  rw [h4] at hsum
  have her : ∑ a ∈ Y.erase y, (headsAt adj Y a).card = 1 := by
    have := Finset.add_sum_erase Y (fun a => (headsAt adj Y a).card) hy
    omega
  have hex : ∃ u ∈ Y.erase y, (headsAt adj Y u).card ≠ 0 := by
    by_contra h
    push Not at h
    have hz : ∑ a ∈ Y.erase y, (headsAt adj Y a).card = 0 := Finset.sum_eq_zero h
    omega
  obtain ⟨u, hu_er, hu_ne0⟩ := hex
  rw [Finset.mem_erase] at hu_er
  obtain ⟨huy, huY⟩ := hu_er
  have hu_le : (headsAt adj Y u).card ≤ 1 := by
    have hle := Finset.single_le_sum (fun a _ => Nat.zero_le (headsAt adj Y a).card)
      (Finset.mem_erase.2 ⟨huy, huY⟩)
    omega
  have hu1 : (headsAt adj Y u).card = 1 := by omega
  obtain ⟨x0, hx0_eq⟩ := Finset.card_eq_one.1 hu1
  have hx0_mem : x0 ∈ headsAt adj Y u := by rw [hx0_eq]; simp
  rw [mem_headsAt] at hx0_mem
  obtain ⟨hx0Y, hux0⟩ := hx0_mem
  have hother0 : ∀ a ∈ Y, a ≠ y → a ≠ u → (headsAt adj Y a).card = 0 := by
    intro a ha hay hau
    have ha_er : a ∈ (Y.erase y).erase u := Finset.mem_erase.2 ⟨hau, Finset.mem_erase.2 ⟨hay, ha⟩⟩
    have hsum2 := Finset.add_sum_erase (Y.erase y) (fun b => (headsAt adj Y b).card)
      (Finset.mem_erase.2 ⟨huy, huY⟩)
    rw [her, hu1] at hsum2
    have hle := Finset.single_le_sum (fun b _ => Nat.zero_le (headsAt adj Y b).card) ha_er
    omega
  by_cases hx0_y : x0 ∈ headsAt adj Y y
  · have her_y : ((headsAt adj Y y).erase x0).card = 2 := by
      rw [Finset.card_erase_of_mem hx0_y, h3]
    obtain ⟨x1, x2, hx12, hx_set⟩ := Finset.card_eq_two.1 her_y
    have hx1_mem : x1 ∈ headsAt adj Y y := by
      have : x1 ∈ (headsAt adj Y y).erase x0 := by rw [hx_set]; simp
      exact (Finset.mem_erase.1 this).2
    have hx2_mem : x2 ∈ headsAt adj Y y := by
      have : x2 ∈ (headsAt adj Y y).erase x0 := by rw [hx_set]; simp
      exact (Finset.mem_erase.1 this).2
    have hx01 : x0 ≠ x1 := by
      intro h
      have : x1 ∈ (headsAt adj Y y).erase x0 := by rw [hx_set]; simp
      exact (Finset.mem_erase.1 this).1 h.symm
    have hx02 : x0 ≠ x2 := by
      intro h
      have : x2 ∈ (headsAt adj Y y).erase x0 := by rw [hx_set]; simp
      exact (Finset.mem_erase.1 this).1 h.symm
    have hcut_eq : ∀ a b, a ∈ Y → b ∉ Y →
        (adj a b ↔ (a = y ∧ (b = x0 ∨ b = x1 ∨ b = x2)) ∨ (a = u ∧ b = x0)) := by
      intro a b haY hbY
      constructor
      · intro hab
        have hb_mem : b ∈ headsAt adj Y a := mem_headsAt.2 ⟨hbY, hab⟩
        by_cases hay : a = y
        · subst a
          left
          refine ⟨rfl, ?_⟩
          by_cases hbx0 : b = x0
          · exact Or.inl hbx0
          · have hb_er : b ∈ (headsAt adj Y y).erase x0 := Finset.mem_erase.2 ⟨hbx0, hb_mem⟩
            rw [hx_set, Finset.mem_insert, Finset.mem_singleton] at hb_er
            exact Or.inr hb_er
        · by_cases hau : a = u
          · subst a
            right
            rw [hx0_eq, Finset.mem_singleton] at hb_mem
            exact ⟨rfl, hb_mem⟩
          · exfalso
            have hc0 := hother0 a haY hay hau
            rw [Finset.card_eq_zero.1 hc0] at hb_mem
            simp at hb_mem
      · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩)
        · exact (mem_headsAt.1 hx0_y).2
        · exact (mem_headsAt.1 hx1_mem).2
        · exact (mem_headsAt.1 hx2_mem).2
        · exact hux0
    have ht_x0 : 2 ≤ (tailsAt adj Y x0).card := by
      have hsub : ({y, u} : Finset (Fin n)) ⊆ tailsAt adj Y x0 := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mem_tailsAt.2 ⟨hy, (mem_headsAt.1 hx0_y).2⟩
        · exact mem_tailsAt.2 ⟨huY, hux0⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair huy.symm] at h2
      exact h2
    let F : ForkCfg adj Y :=
      { ht := ht
        y := y
        u := u
        x0 := x0
        x1 := x1
        x2 := x2
        hy := hy
        hu := huY
        huy := huy
        hx0 := hx0Y
        hx1 := (mem_headsAt.1 hx1_mem).1
        hx2 := (mem_headsAt.1 hx2_mem).1
        hx01 := hx01
        hx02 := hx02
        hx12 := hx12
        hcut := hcut_eq
        hdy := by have := hdeg.2 y hy; omega
        hdu := by have := hdeg.2 u huY; omega
        hdx0 := by have := hdeg.1 x0 hx0Y; omega }
    exact F.fork_good.2
  · have hph_u : PrefersHead adj Y u x0 := by
      intro x' hx' hne hux'
      have hx'_mem : x' ∈ headsAt adj Y u := mem_headsAt.2 ⟨hx', hux'⟩
      rw [hx0_eq, Finset.mem_singleton] at hx'_mem
      exact absurd hx'_mem hne
    have hpt_x0 : PrefersTail adj Y x0 u := by
      intro y' hy' hy'u hy'x0
      by_cases hy'y : y' = y
      · subst y'
        exact absurd (mem_headsAt.2 ⟨hx0Y, hy'x0⟩) hx0_y
      · exfalso
        have hc0 := hother0 y' hy' hy'y hy'u
        have hm : x0 ∈ headsAt adj Y y' := mem_headsAt.2 ⟨hx0Y, hy'x0⟩
        rw [Finset.card_eq_zero.1 hc0] at hm
        simp at hm
    exact (no_bypass_gain_ge_two ht hdeg huY hx0Y hux0
      (no_bypass_of_prefers ht huY hx0Y hph_u hpt_x0)).2

theorem two_sided_cut_good (ht : Tour adj) (hcut : CutK 4 adj) {Y : Finset (Fin n)}
    (h4 : (outArcs adj Y).ncard = 4) (hY2 : 2 ≤ Y.card) (hX2 : 2 ≤ Yᶜ.card) : Good adj := by
  classical
  have hdeg := endpointDegCond_of_cutK ht hcut (le_of_eq h4) hY2 hX2
  have hsumH := cut_sum_heads (adj := adj) (Y := Y)
  have hsumT := cut_sum_tails (adj := adj) (Y := Y)
  rw [h4] at hsumH hsumT
  by_cases h4H : ∃ y ∈ Y, (headsAt adj Y y).card = 4
  · obtain ⟨y, hy, hc4⟩ := h4H
    have hshared : ∀ a b, a ∈ Y → b ∉ Y → adj a b → a = y := by
      intro a b haY hbY hab
      by_contra hay
      have hadd := Finset.add_sum_erase Y (fun z => (headsAt adj Y z).card) hy
      have hle := Finset.single_le_sum (fun z _ => Nat.zero_le (headsAt adj Y z).card)
        (Finset.mem_erase.2 ⟨hay, haY⟩)
      have hpos : 0 < (headsAt adj Y a).card := Finset.card_pos.2 ⟨b, mem_headsAt.2 ⟨hbY, hab⟩⟩
      omega
    have hw : ∃ w ∈ Y, adj w y := by
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (by have := hdeg.2 y hy; omega : 0 < (inInY adj Y y).card)
      exact ⟨w, (mem_inInY.1 hw).1, (mem_inInY.1 hw).2⟩
    have hH : (headsAt adj Y y).Nonempty := Finset.card_pos.1 (by omega)
    exact (shared_tail_gain_sum ht hy hshared hw hH).2
  by_cases h4T : ∃ x ∈ Yᶜ, (tailsAt adj Y x).card = 4
  · obtain ⟨x, hx, hc4⟩ := h4T
    rw [Finset.mem_compl] at hx
    have hshared : ∀ a b, a ∈ Y → b ∉ Y → adj a b → b = x := by
      intro a b haY hbY hab
      by_contra hbx
      have hadd := Finset.add_sum_erase Yᶜ (fun z => (tailsAt adj Y z).card) (Finset.mem_compl.2 hx)
      have hle := Finset.single_le_sum (fun z _ => Nat.zero_le (tailsAt adj Y z).card)
        (Finset.mem_erase.2 ⟨hbx, Finset.mem_compl.2 hbY⟩)
      have hpos : 0 < (tailsAt adj Y b).card := Finset.card_pos.2 ⟨a, mem_tailsAt.2 ⟨haY, hab⟩⟩
      omega
    have hw : ∃ w ∉ Y, adj x w := by
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (by have := hdeg.1 x hx; omega : 0 < (outInX adj Y x).card)
      exact ⟨w, (mem_outInX.1 hw).1, (mem_outInX.1 hw).2⟩
    have hT : (tailsAt adj Y x).Nonempty := Finset.card_pos.1 (by omega)
    exact (shared_head_gain_sum ht hx hshared hw hT).2
  by_cases h3H : ∃ y ∈ Y, (headsAt adj Y y).card = 3
  · obtain ⟨y, hy, hc3⟩ := h3H
    exact three_tail_good ht hdeg h4 hy hc3
  by_cases h3T : ∃ x ∈ Yᶜ, (tailsAt adj Y x).card = 3
  · obtain ⟨x, hx, hc3⟩ := h3T
    apply good_flip
    refine three_tail_good (adj := fun u v => adj v u) (tour_flip ht)
      (endpointDegCond_flip hdeg) ?_ hx ?_
    · rwa [ncard_outArcs_flip, compl_compl]
    · rwa [headsAt_flip]
  push Not at h4H h4T h3H h3T
  have hle2H : ∀ y ∈ Y, (headsAt adj Y y).card ≤ 2 := fun y hy => by
    have hle4 : (headsAt adj Y y).card ≤ 4 := by
      have := Finset.single_le_sum (fun z _ => Nat.zero_le (headsAt adj Y z).card) hy
      omega
    have := h4H y hy
    have := h3H y hy
    omega
  have hle2T : ∀ x ∈ Yᶜ, (tailsAt adj Y x).card ≤ 2 := fun x hx => by
    have hle4 : (tailsAt adj Y x).card ≤ 4 := by
      have := Finset.single_le_sum (fun z _ => Nat.zero_le (tailsAt adj Y z).card) hx
      omega
    have := h4T x hx
    have := h3T x hx
    omega
  let B : Finset (Fin n × Fin n) := (Set.toFinite (outArcs adj Y)).toFinset
  have hB_card : B.card = 4 := by
    rw [← Set.ncard_coe_finset B]
    have heq : (B : Set (Fin n × Fin n)) = outArcs adj Y := by ext p; simp [B]
    rw [heq, h4]
  by_cases hgood : ∃ e ∈ B, PrefersHead adj Y e.1 e.2 ∧ PrefersTail adj Y e.2 e.1
  · obtain ⟨⟨y, x⟩, heB, hph, hpt⟩ := hgood
    have he' : (y, x) ∈ outArcs adj Y := (Set.Finite.mem_toFinset _).1 heB
    exact (no_bypass_gain_ge_two ht hdeg he'.1 he'.2.1 he'.2.2
      (no_bypass_of_prefers ht he'.1 he'.2.1 hph hpt)).2
  push Not at hgood
  let badH : Finset (Fin n × Fin n) := B.filter (fun e => ¬ PrefersHead adj Y e.1 e.2)
  let badT : Finset (Fin n × Fin n) := B.filter (fun e => ¬ PrefersTail adj Y e.2 e.1)
  have hB_cov : B ⊆ badH ∪ badT := by
    intro e he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hp : PrefersHead adj Y e.1 e.2
    · exact Or.inr ⟨he, hgood e he hp⟩
    · exact Or.inl ⟨he, hp⟩
  let Y2 : Finset (Fin n) := Y.filter (fun y => (headsAt adj Y y).card = 2)
  let X2 : Finset (Fin n) := Yᶜ.filter (fun x => (tailsAt adj Y x).card = 2)
  have hbadH_card : badH.card ≤ Y2.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := badH) (t := Y)
      (fun e he => ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 he).1).1)
    rw [hfib]
    have hsum_le : ∑ y ∈ Y, (badH.filter (fun e => e.1 = y)).card ≤
        ∑ y ∈ Y, if (headsAt adj Y y).card = 2 then 1 else 0 := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hbij : (badH.filter (fun e => e.1 = y)).card =
          ((headsAt adj Y y).filter (fun x => ¬ PrefersHead adj Y y x)).card := by
        refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
        · rintro ⟨a, b⟩ hab
          rw [Finset.mem_filter, Finset.mem_filter] at hab
          have he' : (a, b) ∈ outArcs adj Y := (Set.Finite.mem_toFinset _).1 hab.1.1
          obtain ⟨⟨_, hnp⟩, ha⟩ := hab
          dsimp only at ha
          subst ha
          exact Finset.mem_filter.2 ⟨mem_headsAt.2 ⟨he'.2.1, he'.2.2⟩, hnp⟩
        · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hb
          rw [Finset.mem_filter] at h1 h2
          exact Prod.ext (h1.2.trans h2.2.symm) hb
        · intro x hx
          rw [Finset.mem_filter, mem_headsAt] at hx
          refine ⟨(y, x), Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨(Set.Finite.mem_toFinset _).2 ⟨hy, hx.1.1, hx.1.2⟩, hx.2⟩, rfl⟩, rfl⟩
      rw [hbij]
      exact badHead_bound ht (hle2H y hy)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
    exact hsum_le
  have hbadT_card : badT.card ≤ X2.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := badT) (t := Yᶜ)
      (fun e he => Finset.mem_compl.2 ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 he).1).2.1)
    rw [hfib]
    have hsum_le : ∑ x ∈ Yᶜ, (badT.filter (fun e => e.2 = x)).card ≤
        ∑ x ∈ Yᶜ, if (tailsAt adj Y x).card = 2 then 1 else 0 := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hbij : (badT.filter (fun e => e.2 = x)).card =
          ((headsAt (fun u v => adj v u) Yᶜ x).filter
            (fun y => ¬ PrefersHead (fun u v => adj v u) Yᶜ x y)).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · rintro ⟨a, b⟩ hab
          rw [Finset.mem_filter, Finset.mem_filter] at hab
          have he' : (a, b) ∈ outArcs adj Y := (Set.Finite.mem_toFinset _).1 hab.1.1
          obtain ⟨⟨_, hnp⟩, hb⟩ := hab
          dsimp only at hb
          subst hb
          refine Finset.mem_filter.2 ⟨mem_headsAt.2 ⟨by simpa using he'.1, he'.2.2⟩, fun h => hnp ?_⟩
          intro y' hy' hy'a hy'b
          exact h y' (by simpa using hy') hy'a hy'b
        · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 ha
          rw [Finset.mem_filter] at h1 h2
          exact Prod.ext ha (h1.2.trans h2.2.symm)
        · intro y hy
          rw [Finset.mem_filter, mem_headsAt] at hy
          have hyY : y ∈ Y := by simpa using hy.1.1
          have hxY : x ∉ Y := by simpa using hx
          refine ⟨(y, x), Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨(Set.Finite.mem_toFinset _).2 ⟨hyY, hxY, hy.1.2⟩, ?_⟩, rfl⟩, rfl⟩
          intro hpt
          apply hy.2
          intro y' hy' hy'y hy'x
          exact hpt y' (by simpa using hy') hy'y hy'x
      rw [hbij, headsAt_flip]
      have h2' : (headsAt (fun u v => adj v u) Yᶜ x).card ≤ 2 := by
        rw [headsAt_flip]
        exact hle2T x hx
      have hbh := badHead_bound (tour_flip ht) h2'
      rw [headsAt_flip] at hbh
      exact hbh
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
    exact hsum_le
  have hY2_le : Y2.card ≤ 2 := by
    have hsum2 : ∑ y ∈ Y2, 2 ≤ ∑ y ∈ Y2, (headsAt adj Y y).card := by
      refine Finset.sum_le_sum fun y hy => ?_
      rw [Finset.mem_filter] at hy
      omega
    have hsub : ∑ y ∈ Y2, (headsAt adj Y y).card ≤ ∑ y ∈ Y, (headsAt adj Y y).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [Finset.sum_const, smul_eq_mul] at hsum2
    omega
  have hX2_le : X2.card ≤ 2 := by
    have hsum2 : ∑ x ∈ X2, 2 ≤ ∑ x ∈ X2, (tailsAt adj Y x).card := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.mem_filter] at hx
      omega
    have hsub : ∑ x ∈ X2, (tailsAt adj Y x).card ≤ ∑ x ∈ Yᶜ, (tailsAt adj Y x).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [Finset.sum_const, smul_eq_mul] at hsum2
    omega
  have hcov_card : 4 ≤ badH.card + badT.card := by
    have h1 := Finset.card_le_card hB_cov
    have h2 := Finset.card_union_le badH badT
    omega
  have hY2_eq : Y2.card = 2 := by omega
  have hX2_eq : X2.card = 2 := by omega
  have hY_zero : ∀ y ∈ Y, y ∉ Y2 → (headsAt adj Y y).card = 0 := by
    intro y hy hy2
    have hsum2 : ∑ a ∈ Y2, (headsAt adj Y a).card = 4 := by
      have hcon : ∑ a ∈ Y2, (headsAt adj Y a).card = ∑ a ∈ Y2, 2 :=
        Finset.sum_congr rfl fun a ha => (Finset.mem_filter.1 ha).2
      rw [hcon, Finset.sum_const, smul_eq_mul, hY2_eq]
    have hsub : Y2 ⊆ Y := Finset.filter_subset _ _
    have hdiff := Finset.sum_sdiff hsub (f := fun a => (headsAt adj Y a).card)
    rw [hsum2, hsumH] at hdiff
    have hy_sdiff : y ∈ Y \ Y2 := Finset.mem_sdiff.2 ⟨hy, hy2⟩
    have hle := Finset.single_le_sum (fun a _ => Nat.zero_le (headsAt adj Y a).card) hy_sdiff
    omega
  have hX_zero : ∀ x ∈ Yᶜ, x ∉ X2 → (tailsAt adj Y x).card = 0 := by
    intro x hx hx2
    have hsum2 : ∑ a ∈ X2, (tailsAt adj Y a).card = 4 := by
      have hcon : ∑ a ∈ X2, (tailsAt adj Y a).card = ∑ a ∈ X2, 2 :=
        Finset.sum_congr rfl fun a ha => (Finset.mem_filter.1 ha).2
      rw [hcon, Finset.sum_const, smul_eq_mul, hX2_eq]
    have hsub : X2 ⊆ Yᶜ := Finset.filter_subset _ _
    have hdiff := Finset.sum_sdiff hsub (f := fun a => (tailsAt adj Y a).card)
    rw [hsum2, hsumT] at hdiff
    have hx_sdiff : x ∈ Yᶜ \ X2 := Finset.mem_sdiff.2 ⟨hx, hx2⟩
    have hle := Finset.single_le_sum (fun a _ => Nat.zero_le (tailsAt adj Y a).card) hx_sdiff
    omega
  have hB_sub_prod : B ⊆ Y2 ×ˢ X2 := by
    rintro ⟨y, x⟩ he
    have he' : (y, x) ∈ outArcs adj Y := (Set.Finite.mem_toFinset _).1 he
    rw [Finset.mem_product]
    constructor
    · by_contra hy2
      have hc0 := hY_zero y he'.1 hy2
      have hm : x ∈ headsAt adj Y y := mem_headsAt.2 ⟨he'.2.1, he'.2.2⟩
      rw [Finset.card_eq_zero.1 hc0] at hm
      simp at hm
    · by_contra hx2
      have hc0 := hX_zero x (Finset.mem_compl.2 he'.2.1) hx2
      have hm : y ∈ tailsAt adj Y x := mem_tailsAt.2 ⟨he'.1, he'.2.2⟩
      rw [Finset.card_eq_zero.1 hc0] at hm
      simp at hm
  have hB_eq_prod : B = Y2 ×ˢ X2 :=
    Finset.eq_of_subset_of_card_le hB_sub_prod (by rw [Finset.card_product, hY2_eq, hX2_eq, hB_card])
  obtain ⟨y1, y2, hy12, hY2_set⟩ := Finset.card_eq_two.1 hY2_eq
  obtain ⟨x1, x2, hx12, hX2_set⟩ := Finset.card_eq_two.1 hX2_eq
  have hy_pair : ∃ ystar yother, Y2 = {ystar, yother} ∧ ystar ≠ yother ∧ adj yother ystar := by
    by_cases h12 : adj y1 y2
    · exact ⟨y2, y1, by rw [hY2_set, Finset.pair_comm], hy12.symm, h12⟩
    · exact ⟨y1, y2, hY2_set, hy12, adj_of_not_adj ht hy12 h12⟩
  have hx_pair : ∃ xstar xother, X2 = {xstar, xother} ∧ xstar ≠ xother ∧ adj xstar xother := by
    by_cases h12 : adj x1 x2
    · exact ⟨x1, x2, hX2_set, hx12, h12⟩
    · exact ⟨x2, x1, by rw [hX2_set, Finset.pair_comm], hx12.symm, adj_of_not_adj ht hx12 h12⟩
  obtain ⟨ystar, yother, hYstar, _, hy_adj⟩ := hy_pair
  obtain ⟨xstar, xother, hXstar, _, hx_adj⟩ := hx_pair
  have hmem_B : (ystar, xstar) ∈ B := by
    rw [hB_eq_prod, Finset.mem_product, hYstar, hXstar]
    simp
  have hph_star : PrefersHead adj Y ystar xstar := by
    intro x' hx' hx'ne hyx'
    have hy_mem : ystar ∈ Y := (Finset.mem_filter.1 (by rw [hYstar]; simp : ystar ∈ Y2)).1
    have hmem' : (ystar, x') ∈ B := (Set.Finite.mem_toFinset _).2 ⟨hy_mem, hx', hyx'⟩
    rw [hB_eq_prod, Finset.mem_product, hXstar, Finset.mem_insert, Finset.mem_singleton] at hmem'
    rcases hmem'.2 with rfl | rfl
    · exact absurd rfl hx'ne
    · exact hx_adj
  have hpt_star : PrefersTail adj Y xstar ystar := by
    intro y' hy' hy'ne hy'x
    have hx_mem : xstar ∉ Y := by
      have := (Finset.mem_filter.1 (by rw [hXstar]; simp : xstar ∈ X2)).1
      simpa using this
    have hmem' : (y', xstar) ∈ B := (Set.Finite.mem_toFinset _).2 ⟨hy', hx_mem, hy'x⟩
    rw [hB_eq_prod, Finset.mem_product, hYstar, Finset.mem_insert, Finset.mem_singleton] at hmem'
    rcases hmem'.1 with rfl | rfl
    · exact absurd rfl hy'ne
    · exact hy_adj
  exact absurd hpt_star (hgood (ystar, xstar) hmem_B hph_star)

end Classification


/-!
# Singleton 4-cuts, head-type classification, source lemma, and exact-four reduction

Defines `Star4`, `TypeC`, and `TypeQ` (matching `PilotDay1` / `PilotDay2` head indexing `0, 1, 2, 3`),
proves the source lemma (Lemma 3), enumerates all 64 tournament orientations on 4 labelled heads
up to permutation, proves `TypeC`/`TypeQ` outlet floors and `TypeC` rotation, and proves
`exact_four_reduction` reducing `ExactFourStmt` to the five star branches via two-sided cuts and
converse duality.
-/



/-! ## Canonical 4-head adjacency matrices and star structures -/

/-- Type C adjacency on four heads `0, 1, 2, 3`: directed triangle `0 -> 1 -> 2 -> 0` beating `3`. -/
private def edgeC (i j : Fin 4) : Bool :=
  (i, j) ∈ ([(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))

/-- Type Q adjacency on four heads `0, 1, 2, 3`: strong 4-tournament `0->1->2->3->0, 0->2, 1->3`. -/
private def edgeQ (i j : Fin 4) : Bool :=
  (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)] : List (Fin 4 × Fin 4))

/-- A singleton 4-out-cut at centre `v` with four distinct heads `h 0, h 1, h 2, h 3`. -/
private structure Star4 {n : ℕ} (adj : Fin n → Fin n → Prop) where
  irr : ∀ x, ¬ adj x x
  tour : ∀ x y, x ≠ y → (adj x y ↔ ¬ adj y x)
  v : Fin n
  h : Fin 4 ↪ Fin n
  hv : ∀ i : Fin 4, h i ≠ v
  out : ∀ x, adj v x ↔ ∃ i : Fin 4, x = h i

/-- Type C singleton 4-cut: triangle `0 -> 1 -> 2 -> 0` beating sink `3`. -/
private structure TypeC {n : ℕ} (adj : Fin n → Fin n → Prop) extends Star4 adj where
  induced : ∀ i j : Fin 4, adj (h i) (h j) ↔ edgeC i j = true

/-- Type Q singleton 4-cut: strong 4-vertex tournament on heads `0, 1, 2, 3`. -/
private structure TypeQ {n : ℕ} (adj : Fin n → Fin n → Prop) extends Star4 adj where
  induced : ∀ i j : Fin 4, adj (h i) (h j) ↔ edgeQ i j = true

namespace Star4

open scoped Classical

variable {n : ℕ} {adj : Fin n → Fin n → Prop} (S : Star4 adj)

theorem toTour (S' : Star4 adj) : Tour adj := ⟨S'.irr, S'.tour⟩

/-- The 5-vertex core `{v, h 0, h 1, h 2, h 3}`. -/
private def core : Finset (Fin n) :=
  insert S.v (Finset.univ.image S.h)

/-- All vertices outside the 5-vertex core. -/
private def outsiders : Finset (Fin n) :=
  S.coreᶜ

/-- Outsiders beaten by head `i`. -/
private noncomputable def outlets (i : Fin 4) : Finset (Fin n) :=
  S.outsiders.filter (fun x => adj (S.h i) x)

/-- Number of outlets of head `i`. -/
private noncomputable def outletCount (i : Fin 4) : ℕ :=
  (S.outlets i).card

/-- 4-bit column mask `∑_{i : Fin 4, h i -> x} 2^i` in `0..15`. -/
private noncomputable def col (x : Fin n) : ℕ :=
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

theorem outsider_to_v {x : Fin n} (hx : x ∉ S.core) : adj x S.v := by
  have hxne : x ≠ S.v := fun h => hx (h ▸ S.v_mem_core)
  apply adj_of_not_adj S.toTour hxne.symm
  intro hvx
  obtain ⟨i, rfl⟩ := (S.out x).1 hvx
  exact hx (S.head_mem_core i)

theorem star_cut : (outArcs adj {S.v}).ncard = 4 := by
  let f : Fin 4 → Fin n × Fin n := fun i => (S.v, S.h i)
  have hf : Function.Injective f := fun i j h => S.h.injective (Prod.mk.inj h).2
  have heq : outArcs adj {S.v} = Set.range f := by
    ext ⟨a, b⟩
    simp only [outArcs, Set.mem_ofPred_eq, Finset.mem_singleton, Set.mem_range, f]
    constructor
    · rintro ⟨rfl, hb, hab⟩
      obtain ⟨i, rfl⟩ := (S.out b).1 hab
      exact ⟨i, rfl⟩
    · rintro ⟨i, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl, S.hv i, (S.out (S.h i)).2 ⟨i, rfl⟩⟩
  rw [heq, Set.ncard_range_of_injective hf, Nat.card_fin]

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

theorem outletCount_floor (hcut : CutK 4 adj) (i : Fin 4) :
    4 ≤ (Finset.univ.filter (fun j : Fin 4 => adj (S.h i) (S.h j))).card + S.outletCount i := by
  have h4 := hcut {S.h i} (Finset.singleton_nonempty _) (by
    intro hu
    have hv_in : S.v ∈ ({S.h i} : Finset (Fin n)) := hu ▸ Finset.mem_univ S.v
    rw [Finset.mem_singleton] at hv_in
    exact (S.hv i).symm hv_in)
  let D_out : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 => adj (S.h i) (S.h j))
  let A : Set (Fin n × Fin n) := (fun j => (S.h i, S.h j)) '' (D_out : Set (Fin 4))
  let B : Set (Fin n × Fin n) := (fun x => (S.h i, x)) '' (S.outlets i : Set (Fin n))
  have hAB : outArcs adj {S.h i} = A ∪ B := by
    ext ⟨a, b⟩
    simp only [outArcs, Set.mem_ofPred_eq, Finset.mem_singleton, Set.mem_union, Set.mem_image,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S.mem_outlets_iff, D_out, A, B]
    constructor
    · rintro ⟨rfl, _, hab⟩
      by_cases hb : b ∈ S.core
      · rcases (S.mem_core_iff b).1 hb with rfl | ⟨j, rfl⟩
        · exact absurd hab (not_adj_of_adj S.toTour ((S.out (S.h i)).2 ⟨i, rfl⟩))
        · exact Or.inl ⟨j, hab, rfl⟩
      · exact Or.inr ⟨b, ⟨hb, hab⟩, rfl⟩
    · rintro (⟨j, hj, heq⟩ | ⟨x, ⟨_, hx⟩, heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨rfl, ne_of_adj S.toTour hj |>.symm, hj⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨rfl, ne_of_adj S.toTour hx |>.symm, hx⟩
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.2 ?_
    rintro ⟨a, b⟩ ⟨j, _, hj⟩ ⟨x, hx, hx'⟩
    have hb1 : b = S.h j := (Prod.mk.inj hj).2.symm
    have hb2 : b = x := (Prod.mk.inj hx').2.symm
    have hx_mem := (S.mem_outlets_iff i x).1 (Finset.mem_coe.1 hx)
    exact hx_mem.1 (hb2 ▸ hb1 ▸ S.head_mem_core j)
  have hA_card : A.ncard = D_out.card := by
    rw [Set.ncard_image_of_injective _ (fun _ _ h => S.h.injective (Prod.mk.inj h).2),
      Set.ncard_coe_finset]
  have hB_card : B.ncard = S.outletCount i := by
    rw [Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Set.ncard_coe_finset]
    rfl
  rw [hAB, Set.ncard_union_eq hdisj (Finset.finite_toSet _ |>.image _)
    (Finset.finite_toSet _ |>.image _), hA_card, hB_card] at h4
  exact h4

/-- Construct a `Star4` from any singleton 4-out-cut `{v}`. -/
private noncomputable def ofCut4Singleton (ht : Tour adj) (v : Fin n)
    (h4 : (outArcs adj {v}).ncard = 4) : {S : Star4 adj // S.v = v} := by
  let H : Finset (Fin n) := Finset.univ.filter (fun x => adj v x)
  have hH_eq : outArcs adj {v} = (fun x => (v, x)) '' (H : Set (Fin n)) := by
    ext ⟨a, b⟩
    simp only [outArcs, Set.mem_ofPred_eq, Finset.mem_singleton, Set.mem_image,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, H]
    constructor
    · rintro ⟨rfl, _, hab⟩
      exact ⟨b, hab, rfl⟩
    · rintro ⟨x, hx, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl, (ne_of_adj ht hx).symm, hx⟩
  have hH_card : H.card = 4 := by
    rw [← Set.ncard_coe_finset H, ← Set.ncard_image_of_injective (H : Set (Fin n))
      (fun _ _ h => (Prod.mk.inj h).2), ← hH_eq, h4]
  let emb : Fin 4 ↪ Fin n := (H.orderEmbOfFin hH_card).toEmbedding
  have hrange : Set.range emb = (H : Set (Fin n)) := Finset.range_orderEmbOfFin H hH_card
  have hv_mem : ∀ i : Fin 4, emb i ∈ H := fun i => by
    have h1 : emb i ∈ Set.range emb := ⟨i, rfl⟩
    rw [hrange] at h1
    exact_mod_cast h1
  have hv_ne : ∀ i : Fin 4, emb i ≠ v := fun i he => by
    have h1 := (Finset.mem_filter.1 (hv_mem i)).2
    rw [he] at h1
    exact ht.irr v h1
  have hout : ∀ x, adj v x ↔ ∃ i : Fin 4, x = emb i := fun x => by
    constructor
    · intro hx
      have hxH : x ∈ (H : Set (Fin n)) := Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)
      rw [← hrange] at hxH
      obtain ⟨i, rfl⟩ := hxH
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (Finset.mem_filter.1 (hv_mem i)).2
  exact ⟨⟨ht.irr, ht.tour, v, emb, hv_ne, hout⟩, rfl⟩

end Star4

/-! ## Source lemma (Lemma 3) -/

section SourceLemma

open scoped Classical

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

private def swapStar (s v : Fin n) (l : List (Fin n)) : List (Fin n) :=
  s :: (l.tail.dropLast ++ [v])

theorem Star4.source_good (S : Star4 adj) {s : Fin 4}
    (hs : ∀ j : Fin 4, j ≠ s → adj (S.h s) (S.h j)) (hz : 1 ≤ S.outletCount s) :
    pathCount adj S.v (S.h s) ≤ pathCount adj (S.h s) S.v ∧ Good adj := by
  obtain ⟨z, hz_mem⟩ := Finset.card_pos.1 hz
  rw [S.mem_outlets_iff] at hz_mem
  obtain ⟨hz_core, hsz⟩ := hz_mem
  have hzv : adj z S.v := S.outsider_to_v hz_core
  have hzs_ne : z ≠ S.h s := fun h => hz_core (h ▸ S.head_mem_core s)
  have hzv_ne : z ≠ S.v := fun h => hz_core (h ▸ S.v_mem_core)
  have hvs_ne : S.v ≠ S.h s := (S.hv s).symm
  have hz_path : [S.h s, z, S.v] ∈ pathSet adj (S.h s) S.v := by
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨fun h => h.elim (fun h => hzs_ne h.symm) (fun h => hvs_ne h.symm), hzv_ne⟩
    · rw [List.isChain_cons_cons, List.isChain_pair]
      exact ⟨hsz, hzv⟩
  have hlen4 : ∀ {l : List (Fin n)}, l ∈ pathSet adj S.v (S.h s) → l ≠ [S.v, S.h s] →
      4 ≤ l.length := by
    intro l hl hne
    obtain ⟨hnd, hch, hh, hlast⟩ := hl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hh
    · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hlast
      exact absurd (hh.symm.trans hlast) hvs_ne
    · simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
        List.getLast?_singleton] at hh hlast
      subst a b
      exact absurd rfl hne
    · rcases t with _ | ⟨d, t'⟩
      · exfalso
        have ha : a = S.v := by simpa using hh
        have hc : c = S.h s := by simpa using hlast
        subst a c
        rw [List.isChain_cons_cons, List.isChain_pair] at hch
        obtain ⟨j, rfl⟩ := (S.out b).1 hch.1
        have hjs : j ≠ s := fun h => (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 (by simp [h])
        exact not_adj_of_adj S.toTour (hs j hjs) hch.2
      · simp
  have hdecomp : ∀ {l : List (Fin n)}, l ∈ pathSet adj S.v (S.h s) → 4 ≤ l.length →
      ∃ a b K, l = S.v :: a :: (K ++ [b, S.h s]) := by
    intro l hl hlen
    obtain ⟨_, _, hh, hlast⟩ := hl
    obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
    have htlen : 3 ≤ t.length := by simpa using hlen
    rcases List.eq_nil_or_concat t with rfl | ⟨L, x', hx'⟩
    · simp at htlen
    rw [List.concat_eq_append] at hx'
    subst hx'
    have hx'eq : x' = S.h s := by
      rw [← List.cons_append, List.getLast?_concat] at hlast
      exact Option.some.inj hlast
    subst hx'eq
    rcases L with _ | ⟨a, L'⟩
    · simp at htlen
    rcases List.eq_nil_or_concat L' with rfl | ⟨K, b, hK⟩
    · simp at htlen
    rw [List.concat_eq_append] at hK
    subst hK
    exact ⟨a, b, K, by simp⟩
  let imgSet : Set (List (Fin n)) := swapStar (S.h s) S.v '' (pathSet adj S.v (S.h s) \ {[S.v, S.h s]})
  have himg_mem : ∀ l ∈ pathSet adj S.v (S.h s) \ {[S.v, S.h s]},
      swapStar (S.h s) S.v l ∈ pathSet adj (S.h s) S.v ∧ 4 ≤ (swapStar (S.h s) S.v l).length := by
    intro l ⟨hl, hne⟩
    have hlen := hlen4 hl hne
    obtain ⟨a, b, K, rfl⟩ := hdecomp hl hlen
    obtain ⟨hnd, hch, _, _⟩ := hl
    have hswap : swapStar (S.h s) S.v (S.v :: a :: (K ++ [b, S.h s])) =
        S.h s :: a :: (K ++ [b, S.v]) := by
      unfold swapStar
      rw [List.tail_cons, show a :: (K ++ [b, S.h s]) = (a :: K ++ [b]) ++ [S.h s] by simp,
        List.dropLast_concat]
      simp
    rw [hswap]
    have hva : adj S.v a := (List.isChain_cons_cons.1 hch).1
    have hch_tail : (a :: (K ++ [b, S.h s])).IsChain adj := (List.isChain_cons_cons.1 hch).2
    have hch_mid : (a :: (K ++ [b])).IsChain adj := by
      rw [show a :: (K ++ [b, S.h s]) = (a :: (K ++ [b])) ++ [S.h s] by simp] at hch_tail
      exact (List.isChain_append.1 hch_tail).1
    have hbs : adj b (S.h s) := by
      rw [show a :: (K ++ [b, S.h s]) = (a :: K ++ [b]) ++ [S.h s] by simp] at hch_tail
      exact (List.isChain_append.1 hch_tail).2.2 b
        (by rw [show a :: K ++ [b] = (a :: K) ++ [b] by simp, List.getLast?_concat]; rfl) (S.h s) rfl
    obtain ⟨j, rfl⟩ := (S.out a).1 hva
    have hjs : j ≠ s := by
      intro h
      have h2 := (List.nodup_cons.1 hnd).2
      exact (List.nodup_cons.1 h2).1 (by simp [h])
    have hsa : adj (S.h s) (S.h j) := hs j hjs
    have hb_not_core : b ∉ S.core := by
      intro hbc
      rcases (S.mem_core_iff b).1 hbc with rfl | ⟨k, rfl⟩
      · exact (List.nodup_cons.1 hnd).1 (by simp)
      · by_cases hks : k = s
        · subst k
          exact S.irr _ hbs
        · exact not_adj_of_adj S.toTour (hs k hks) hbs
    have hbv : adj b S.v := S.outsider_to_v hb_not_core
    have hnd_out : (S.h s :: S.h j :: (K ++ [b, S.v])).Nodup := by
      have hp1 : (S.h s :: S.h j :: (K ++ [b, S.v])).Perm (S.v :: S.h s :: S.h j :: (K ++ [b])) := by
        have hp_inner : (S.h j :: (K ++ [b, S.v])).Perm (S.v :: S.h j :: (K ++ [b])) := by
          rw [show S.h j :: (K ++ [b, S.v]) = (S.h j :: K ++ [b]) ++ [S.v] by simp]
          exact List.perm_append_singleton S.v (S.h j :: K ++ [b])
        exact List.Perm.trans (List.Perm.cons (S.h s) hp_inner) (List.Perm.swap S.v (S.h s) _)
      have hp2 : (S.v :: S.h j :: (K ++ [b, S.h s])).Perm (S.v :: S.h s :: S.h j :: (K ++ [b])) := by
        have hp_inner : (S.h j :: (K ++ [b, S.h s])).Perm (S.h s :: S.h j :: (K ++ [b])) := by
          rw [show S.h j :: (K ++ [b, S.h s]) = (S.h j :: K ++ [b]) ++ [S.h s] by simp]
          exact List.perm_append_singleton (S.h s) (S.h j :: K ++ [b])
        exact List.Perm.cons S.v hp_inner
      exact (hp1.trans hp2.symm).nodup_iff.2 hnd
    have hch_out : (S.h s :: S.h j :: (K ++ [b, S.v])).IsChain adj := by
      rw [List.isChain_cons_cons]
      refine ⟨hsa, ?_⟩
      rw [show S.h j :: (K ++ [b, S.v]) = (S.h j :: (K ++ [b])) ++ [S.v] by simp, List.isChain_append]
      refine ⟨hch_mid, List.isChain_singleton S.v, fun u hu v hv => ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
      subst hv
      have hu_eq : u = b := by
        rw [Option.mem_def, show S.h j :: (K ++ [b]) = (S.h j :: K) ++ [b] by simp,
          List.getLast?_concat] at hu
        exact (Option.some.inj hu).symm
      subst hu_eq
      exact hbv
    have hlast_out : (S.h s :: S.h j :: (K ++ [b, S.v])).getLast? = some S.v := by
      rw [show S.h s :: S.h j :: (K ++ [b, S.v]) = (S.h s :: S.h j :: K ++ [b]) ++ [S.v] by simp,
        List.getLast?_concat]
    exact ⟨⟨hnd_out, hch_out, rfl, hlast_out⟩, by simp⟩
  have hinj : Set.InjOn (swapStar (S.h s) S.v) (pathSet adj S.v (S.h s) \ {[S.v, S.h s]}) := by
    intro l1 hl1 l2 hl2 heq
    obtain ⟨a1, b1, K1, rfl⟩ := hdecomp hl1.1 (hlen4 hl1.1 hl1.2)
    obtain ⟨a2, b2, K2, rfl⟩ := hdecomp hl2.1 (hlen4 hl2.1 hl2.2)
    have h1 : swapStar (S.h s) S.v (S.v :: a1 :: (K1 ++ [b1, S.h s])) =
        S.h s :: a1 :: (K1 ++ [b1, S.v]) := by
      unfold swapStar
      rw [List.tail_cons, show a1 :: (K1 ++ [b1, S.h s]) = (a1 :: K1 ++ [b1]) ++ [S.h s] by simp,
        List.dropLast_concat]
      simp
    have h2 : swapStar (S.h s) S.v (S.v :: a2 :: (K2 ++ [b2, S.h s])) =
        S.h s :: a2 :: (K2 ++ [b2, S.v]) := by
      unfold swapStar
      rw [List.tail_cons, show a2 :: (K2 ++ [b2, S.h s]) = (a2 :: K2 ++ [b2]) ++ [S.h s] by simp,
        List.dropLast_concat]
      simp
    rw [h1, h2] at heq
    have ht1 := List.cons.inj heq
    have ht2 := List.cons.inj ht1.2
    have heq' : (K1 ++ [b1]) ++ [S.v] = (K2 ++ [b2]) ++ [S.v] := by simpa using ht2.2
    have hk1 : K1 ++ [b1] = K2 ++ [b2] := List.append_cancel_right heq'
    obtain ⟨hk, hb⟩ := List.append_inj' hk1 (by simp)
    have hb1 : b1 = b2 := (List.cons.inj hb).1
    rw [ht2.1, hk, hb1]
  have hnot : [S.h s, z, S.v] ∉ imgSet := by
    rintro ⟨l, hl, heq⟩
    have h4 := (himg_mem l hl).2
    rw [heq] at h4
    simp at h4
  have hsub : insert [S.h s, z, S.v] imgSet ⊆ pathSet adj (S.h s) S.v := by
    rintro l (rfl | ⟨π, hπ, rfl⟩)
    · exact hz_path
    · exact (himg_mem π hπ).1
  have himg_fin : imgSet.Finite := (pathSet_finite adj S.v (S.h s)).sdiff.image _
  have hle1 := Set.ncard_le_ncard hsub (pathSet_finite adj (S.h s) S.v)
  rw [Set.ncard_insert_of_notMem hnot himg_fin, hinj.ncard_image] at hle1
  have hpair := Set.ncard_sdiff_singleton_add_one
    (pair_mem_pathSet adj S.v (S.h s) ((S.out _).2 ⟨s, rfl⟩) hvs_ne)
    (pathSet_finite adj S.v (S.h s))
  have hle : pathCount adj S.v (S.h s) ≤ pathCount adj (S.h s) S.v := by
    unfold pathCount
    omega
  exact ⟨hle, S.v, S.h s, (S.out _).2 ⟨s, rfl⟩, hle⟩

end SourceLemma

/-! ## Enumeration of all 64 4-head tournaments up to permutation -/

section Tour4Enum

private def fin4Tour (b01 b02 b03 b12 b13 b23 : Bool) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 => b01 | 1, 0 => !b01
  | 0, 2 => b02 | 2, 0 => !b02
  | 0, 3 => b03 | 3, 0 => !b03
  | 1, 2 => b12 | 2, 1 => !b12
  | 1, 3 => b13 | 3, 1 => !b13
  | 2, 3 => b23 | 3, 2 => !b23
  | _, _ => false

private abbrev Q4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def applyQ4 (q : Q4) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | _ => q.2.2.2

private def permsQ4 : List Q4 :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

private def isBijQ4 (q : Q4) : Bool :=
  (List.finRange 4).all (fun i => (List.finRange 4).all fun j =>
    !(applyQ4 q i == applyQ4 q j) || i == j) &&
  (List.finRange 4).all (fun y => (List.finRange 4).any fun i => applyQ4 q i == y)

private theorem permsQ4_bij : permsQ4.all isBijQ4 = true := by
  decide

private theorem bijective_of_mem_permsQ4 {q : Q4} (hq : q ∈ permsQ4) :
    Function.Bijective (applyQ4 q) := by
  have hb := List.all_eq_true.1 permsQ4_bij q hq
  rw [isBijQ4, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hb
  refine ⟨fun i j hij => ?_, fun y => ?_⟩
  · have h := (List.all_eq_true.1 (hb.1 i (List.mem_finRange i)) j (List.mem_finRange j))
    rw [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
    exact h.resolve_left (not_not.2 hij)
  · obtain ⟨i, _, hi⟩ := List.any_eq_true.1 (hb.2 y (List.mem_finRange y))
    exact ⟨i, beq_iff_eq.1 hi⟩

private def checkSource (b01 b02 b03 b12 b13 b23 : Bool) (s : Fin 4) : Bool :=
  (List.finRange 4).all fun j => (j == s) || fin4Tour b01 b02 b03 b12 b13 b23 s j

private def checkPerm (target : Fin 4 → Fin 4 → Bool) (b01 b02 b03 b12 b13 b23 : Bool)
    (q : Q4) : Bool :=
  (List.finRange 4).all fun i =>
    (List.finRange 4).all fun j =>
      fin4Tour b01 b02 b03 b12 b13 b23 (applyQ4 q i) (applyQ4 q j) == target i j

private theorem checkSource_spec {b01 b02 b03 b12 b13 b23 : Bool} {s : Fin 4}
    (h : checkSource b01 b02 b03 b12 b13 b23 s = true) :
    ∀ j : Fin 4, j ≠ s → fin4Tour b01 b02 b03 b12 b13 b23 s j = true := by
  intro j hjs
  unfold checkSource at h
  rw [List.all_eq_true] at h
  have hj := h j (List.mem_finRange j)
  rw [Bool.or_eq_true, beq_iff_eq] at hj
  exact hj.resolve_left hjs

private theorem checkPerm_spec {target : Fin 4 → Fin 4 → Bool} {b01 b02 b03 b12 b13 b23 : Bool}
    {q : Q4} (h : checkPerm target b01 b02 b03 b12 b13 b23 q = true) :
    ∀ i j : Fin 4, fin4Tour b01 b02 b03 b12 b13 b23 (applyQ4 q i) (applyQ4 q j) = target i j := by
  intro i j
  unfold checkPerm at h
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  have hj := hi j (List.mem_finRange j)
  exact beq_iff_eq.1 hj

set_option maxRecDepth 4096 in
private theorem fin4Tour_classify_dec :
    ∀ b01 b02 b03 b12 b13 b23 : Bool,
      ((List.finRange 4).any (checkSource b01 b02 b03 b12 b13 b23) ||
       permsQ4.any (checkPerm edgeC b01 b02 b03 b12 b13 b23) ||
       permsQ4.any (checkPerm edgeQ b01 b02 b03 b12 b13 b23)) = true := by
  decide

theorem classify_fin4_tour (t : Fin 4 → Fin 4 → Bool)
    (hirr : ∀ i, t i i = false)
    (htour : ∀ i j, i ≠ j → t j i = !t i j) :
    (∃ s : Fin 4, ∀ j : Fin 4, j ≠ s → t s j = true) ∨
    (∃ σ : Fin 4 ≃ Fin 4, ∀ i j : Fin 4, t (σ i) (σ j) = edgeC i j) ∨
    (∃ σ : Fin 4 ≃ Fin 4, ∀ i j : Fin 4, t (σ i) (σ j) = edgeQ i j) := by
  have ht_eq : ∀ i j, t i j = fin4Tour (t 0 1) (t 0 2) (t 0 3) (t 1 2) (t 1 3) (t 2 3) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact hirr _
      | rfl
      | exact htour _ _ (by decide)
  have hdec := fin4Tour_classify_dec (t 0 1) (t 0 2) (t 0 3) (t 1 2) (t 1 3) (t 2 3)
  rw [Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true, List.any_eq_true, List.any_eq_true] at hdec
  rcases hdec with (⟨s, _, hs⟩ | ⟨q, hq, hC⟩) | ⟨q, hq, hQ⟩
  · left
    exact ⟨s, fun j hjs => ht_eq s j ▸ checkSource_spec hs j hjs⟩
  · right; left
    exact ⟨Equiv.ofBijective (applyQ4 q) (bijective_of_mem_permsQ4 hq), fun i j =>
      ht_eq _ _ ▸ checkPerm_spec hC i j⟩
  · right; right
    exact ⟨Equiv.ofBijective (applyQ4 q) (bijective_of_mem_permsQ4 hq), fun i j =>
      ht_eq _ _ ▸ checkPerm_spec hQ i j⟩

end Tour4Enum

/-! ## Type-C and Type-Q floors, rotation, and star classification -/

section StarCases

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

theorem TypeC.floors (C : TypeC adj) (hcut : CutK 4 adj) :
    2 ≤ C.outletCount 0 ∧ 2 ≤ C.outletCount 1 ∧ 2 ≤ C.outletCount 2 ∧ 4 ≤ C.outletCount 3 := by
  classical
  have hdeg : ∀ i : Fin 4,
      (Finset.univ.filter (fun j : Fin 4 => adj (C.h i) (C.h j))).card =
        (Finset.univ.filter (fun j : Fin 4 => edgeC i j = true)).card := by
    intro i
    congr 1
    ext j
    simp [C.induced i j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hf := C.outletCount_floor hcut 0
    rw [hdeg 0, show (Finset.univ.filter (fun j : Fin 4 => edgeC 0 j = true)).card = 2 by decide] at hf
    omega
  · have hf := C.outletCount_floor hcut 1
    rw [hdeg 1, show (Finset.univ.filter (fun j : Fin 4 => edgeC 1 j = true)).card = 2 by decide] at hf
    omega
  · have hf := C.outletCount_floor hcut 2
    rw [hdeg 2, show (Finset.univ.filter (fun j : Fin 4 => edgeC 2 j = true)).card = 2 by decide] at hf
    omega
  · have hf := C.outletCount_floor hcut 3
    rw [hdeg 3, show (Finset.univ.filter (fun j : Fin 4 => edgeC 3 j = true)).card = 0 by decide] at hf
    omega

theorem TypeQ.floors (Q : TypeQ adj) (hcut : CutK 4 adj) :
    2 ≤ Q.outletCount 0 ∧ 2 ≤ Q.outletCount 1 ∧ 3 ≤ Q.outletCount 2 ∧ 3 ≤ Q.outletCount 3 := by
  classical
  have hdeg : ∀ i : Fin 4,
      (Finset.univ.filter (fun j : Fin 4 => adj (Q.h i) (Q.h j))).card =
        (Finset.univ.filter (fun j : Fin 4 => edgeQ i j = true)).card := by
    intro i
    congr 1
    ext j
    simp [Q.induced i j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hf := Q.outletCount_floor hcut 0
    rw [hdeg 0, show (Finset.univ.filter (fun j : Fin 4 => edgeQ 0 j = true)).card = 2 by decide] at hf
    omega
  · have hf := Q.outletCount_floor hcut 1
    rw [hdeg 1, show (Finset.univ.filter (fun j : Fin 4 => edgeQ 1 j = true)).card = 2 by decide] at hf
    omega
  · have hf := Q.outletCount_floor hcut 2
    rw [hdeg 2, show (Finset.univ.filter (fun j : Fin 4 => edgeQ 2 j = true)).card = 1 by decide] at hf
    omega
  · have hf := Q.outletCount_floor hcut 3
    rw [hdeg 3, show (Finset.univ.filter (fun j : Fin 4 => edgeQ 3 j = true)).card = 1 by decide] at hf
    omega

private def rotC : Fin 4 ≃ Fin 4 where
  toFun i := match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3
  invFun i := match i.val with | 1 => 0 | 2 => 1 | 0 => 2 | _ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem edgeC_rotC (i j : Fin 4) : edgeC (rotC i) (rotC j) = edgeC i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Rotate the directed triangle `0 -> 1 -> 2 -> 0` of a `TypeC` star. -/
private def TypeC.rotate (C : TypeC adj) : TypeC adj where
  irr := C.irr
  tour := C.tour
  v := C.v
  h := rotC.toEmbedding.trans C.h
  hv i := C.hv (rotC i)
  out x := by
    rw [C.out]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨rotC.symm i, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨rotC i, rfl⟩
  induced i j := by
    change adj (C.h (rotC i)) (C.h (rotC j)) ↔ edgeC i j = true
    rw [C.induced, edgeC_rotC]

theorem TypeC.rotate_core (C : TypeC adj) : C.rotate.core = C.core := by
  ext x
  simp only [Star4.mem_core_iff]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨rotC i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨rotC.symm i, by simp [TypeC.rotate]⟩

theorem TypeC.rotate_outlets (C : TypeC adj) (i : Fin 4) :
    C.rotate.outlets i = C.outlets (rotC i) := by
  ext x
  simp only [Star4.mem_outlets_iff, C.rotate_core]
  rfl

theorem TypeC.rotate_outletCount (C : TypeC adj) (i : Fin 4) :
    C.rotate.outletCount i = C.outletCount (rotC i) := by
  simp [Star4.outletCount, C.rotate_outlets]

theorem TypeC.branch_split (C : TypeC adj) (hcut : CutK 4 adj) :
    (∃ C' : TypeC adj, C'.outletCount 0 = 2 ∧
      2 ≤ C'.outletCount 1 ∧ 2 ≤ C'.outletCount 2 ∧ 4 ≤ C'.outletCount 3) ∨
    (3 ≤ C.outletCount 0 ∧ 3 ≤ C.outletCount 1 ∧ 3 ≤ C.outletCount 2 ∧ 4 ≤ C.outletCount 3) := by
  obtain ⟨f0, f1, f2, f3⟩ := C.floors hcut
  by_cases h0 : C.outletCount 0 = 2
  · exact Or.inl ⟨C, h0, f1, f2, f3⟩
  by_cases h1 : C.outletCount 1 = 2
  · left
    refine ⟨C.rotate, ?_, ?_, ?_, ?_⟩
    · rw [C.rotate_outletCount]; exact h1
    · rw [C.rotate_outletCount]; exact f2
    · rw [C.rotate_outletCount]; exact f0
    · rw [C.rotate_outletCount]; exact f3
  by_cases h2 : C.outletCount 2 = 2
  · left
    refine ⟨C.rotate.rotate, ?_, ?_, ?_, ?_⟩
    · rw [TypeC.rotate_outletCount, C.rotate_outletCount]; exact h2
    · rw [TypeC.rotate_outletCount, C.rotate_outletCount]; exact f0
    · rw [TypeC.rotate_outletCount, C.rotate_outletCount]; exact f1
    · rw [TypeC.rotate_outletCount, C.rotate_outletCount]; exact f3
  exact Or.inr ⟨by omega, by omega, by omega, f3⟩

theorem TypeQ.branch_split (Q : TypeQ adj) (hcut : CutK 4 adj) :
    ((Q.outletCount 0 = 2 ∨ Q.outletCount 1 = 2) ∧
      2 ≤ Q.outletCount 0 ∧ 2 ≤ Q.outletCount 1 ∧ 3 ≤ Q.outletCount 2 ∧ 3 ≤ Q.outletCount 3) ∨
    ((∀ i : Fin 4, 3 ≤ Q.outletCount i) ∧ ∃ s : Fin 4, Q.outletCount s = 3) ∨
    (∀ i : Fin 4, 4 ≤ Q.outletCount i) := by
  obtain ⟨f0, f1, f2, f3⟩ := Q.floors hcut
  by_cases h01 : Q.outletCount 0 = 2 ∨ Q.outletCount 1 = 2
  · exact Or.inl ⟨h01, f0, f1, f2, f3⟩
  have hge3 : ∀ i : Fin 4, 3 ≤ Q.outletCount i := fun i => by
    fin_cases i <;> simp_all <;> omega
  by_cases hex3 : ∃ s : Fin 4, Q.outletCount s = 3
  · exact Or.inr (Or.inl ⟨hge3, hex3⟩)
  push Not at hex3
  exact Or.inr (Or.inr fun i => by have := hge3 i; have := hex3 i; omega)

private noncomputable def reindexStar (S : Star4 adj) (σ : Fin 4 ≃ Fin 4) : Star4 adj where
  irr := S.irr
  tour := S.tour
  v := S.v
  h := σ.toEmbedding.trans S.h
  hv i := S.hv (σ i)
  out x := by
    rw [S.out]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm i, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, rfl⟩

theorem Star4.classify (S : Star4 adj) (hcut : CutK 4 adj) :
    Good adj ∨ Nonempty (TypeC adj) ∨ Nonempty (TypeQ adj) := by
  classical
  let t : Fin 4 → Fin 4 → Bool := fun i j => decide (adj (S.h i) (S.h j))
  have hirr : ∀ i, t i i = false := fun i => decide_eq_false (S.irr (S.h i))
  have htour : ∀ i j, i ≠ j → t j i = !t i j := fun i j hij => by
    have hne : S.h i ≠ S.h j := fun h => hij (S.h.injective h)
    by_cases h : adj (S.h i) (S.h j)
    · have hn : ¬ adj (S.h j) (S.h i) := not_adj_of_adj S.toTour h
      simp [t, h, hn]
    · have hy : adj (S.h j) (S.h i) := adj_of_not_adj S.toTour hne h
      simp [t, h, hy]
  rcases classify_fin4_tour t hirr htour with ⟨s, hs⟩ | ⟨σ, hC⟩ | ⟨σ, hQ⟩
  · left
    have hs' : ∀ j : Fin 4, j ≠ s → adj (S.h s) (S.h j) := fun j hjs => by
      have := hs j hjs
      simp only [t, decide_eq_true_eq] at this
      exact this
    have hz : 1 ≤ S.outletCount s := by
      have hf := S.outletCount_floor hcut s
      have hcard : (Finset.univ.filter (fun j : Fin 4 => adj (S.h s) (S.h j))).card ≤ 3 := by
        have hsub : Finset.univ.filter (fun j : Fin 4 => adj (S.h s) (S.h j)) ⊆
            Finset.univ.erase s := by
          intro j hj
          rw [Finset.mem_filter] at hj
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ j⟩
          rintro rfl
          exact S.irr _ hj.2
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_fin] at hc
        exact hc
      omega
    exact (S.source_good hs' hz).2
  · right; left
    refine ⟨⟨reindexStar S σ, fun i j => ?_⟩⟩
    change adj (S.h (σ i)) (S.h (σ j)) ↔ edgeC i j = true
    have hc := hC i j
    simp only [t] at hc
    rw [← hc, decide_eq_true_eq]
  · right; right
    refine ⟨⟨reindexStar S σ, fun i j => ?_⟩⟩
    change adj (S.h (σ i)) (S.h (σ j)) ↔ edgeQ i j = true
    have hq := hQ i j
    simp only [t] at hq
    rw [← hq, decide_eq_true_eq]

/-- Exact-four reduction: reduces `ExactFourStmt` to the five exceptional star branches (`C` with
2-outlet head, `C` with all triangle heads `≥ 3`, `Q` with `d_0 = 2 ∨ d_1 = 2`, `Q` with `∀ i, d_i ≥ 3`
and some `d_s = 3`, `Q` with `∀ i, d_i ≥ 4`). -/
theorem exact_four_reduction
    (hC2 : ∀ n (adj : Fin n → Fin n → Prop), CutK 4 adj →
      ∀ C : TypeC adj, C.outletCount 0 = 2 →
        2 ≤ C.outletCount 1 → 2 ≤ C.outletCount 2 → 4 ≤ C.outletCount 3 → DecArc adj)
    (hC3 : ∀ n (adj : Fin n → Fin n → Prop), CutK 4 adj →
      ∀ C : TypeC adj, 3 ≤ C.outletCount 0 → 3 ≤ C.outletCount 1 →
        3 ≤ C.outletCount 2 → 4 ≤ C.outletCount 3 → DecArc adj)
    (hQ2 : ∀ n (adj : Fin n → Fin n → Prop), CutK 4 adj →
      ∀ Q : TypeQ adj, (Q.outletCount 0 = 2 ∨ Q.outletCount 1 = 2) →
        2 ≤ Q.outletCount 0 → 2 ≤ Q.outletCount 1 →
        3 ≤ Q.outletCount 2 → 3 ≤ Q.outletCount 3 → DecArc adj)
    (hQ3 : ∀ n (adj : Fin n → Fin n → Prop), CutK 4 adj →
      ∀ Q : TypeQ adj, (∀ i : Fin 4, 3 ≤ Q.outletCount i) →
        (∃ s : Fin 4, Q.outletCount s = 3) → DecArc adj)
    (hQ4 : ∀ n (adj : Fin n → Fin n → Prop), CutK 4 adj →
      ∀ Q : TypeQ adj, (∀ i : Fin 4, 4 ≤ Q.outletCount i) → DecArc adj) :
    ExactFourStmt := by
  intro n adj hirr htour hcut ⟨Y, hYne, hYu, h4⟩
  have ht : Tour adj := ⟨hirr, htour⟩
  have hcutK : CutK 4 adj := hcut
  have hXc : Yᶜ.Nonempty := by
    by_contra h
    apply hYu
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    exact h ⟨x, Finset.mem_compl.2 hx⟩
  by_cases h2 : 2 ≤ Y.card ∧ 2 ≤ Yᶜ.card
  · exact decArc_of_good ht (two_sided_cut_good ht hcutK h4 h2.1 h2.2)
  have star_handle : ∀ (adj' : Fin n → Fin n → Prop), Tour adj' → CutK 4 adj' →
      ∀ (v : Fin n), (outArcs adj' {v}).ncard = 4 → DecArc adj' := by
    intro adj' ht' hcut' v hv4
    let S := (Star4.ofCut4Singleton ht' v hv4).1
    rcases S.classify hcut' with hg | ⟨⟨C⟩⟩ | ⟨⟨Q⟩⟩
    · exact decArc_of_good ht' hg
    · rcases C.branch_split hcut' with ⟨C', h0, f1, f2, f3⟩ | ⟨f0, f1, f2, f3⟩
      · exact hC2 n adj' hcut' C' h0 f1 f2 f3
      · exact hC3 n adj' hcut' C f0 f1 f2 f3
    · rcases Q.branch_split hcut' with ⟨h01, f0, f1, f2, f3⟩ | ⟨hge3, hs⟩ | hge4
      · exact hQ2 n adj' hcut' Q h01 f0 f1 f2 f3
      · exact hQ3 n adj' hcut' Q hge3 hs
      · exact hQ4 n adj' hcut' Q hge4
  have hY_pos : 1 ≤ Y.card := hYne.card_pos
  have hX_pos : 1 ≤ Yᶜ.card := hXc.card_pos
  rcases not_and_or.1 h2 with hY1 | hX1
  · have hc1 : Y.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc1
    exact star_handle adj ht hcutK v h4
  · have hc1 : Yᶜ.card = 1 := by omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hc1
    apply decArc_flip ht
    refine star_handle (fun u w => adj w u) (tour_flip ht) (cutK_flip hcutK) v ?_
    rw [ncard_outArcs_flip, ← hv, compl_compl]
    exact h4

end StarCases



/-- Branch `FlagC`: Type-C singleton 4-cut with triangle outlet counts `≥ 3` and sink outlet count `≥ 4`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ∀ (v : Fin n) (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) →
    (∀ x, adj v x ↔ ∃ i, x = h i) →
    (∀ i j : Fin 4, adj (h i) (h j) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)) →
    let K : Finset (Fin n) := insert v (Finset.univ.image h)
    let d (i : Fin 4) : ℕ := (Finset.univ.filter fun x => x ∉ K ∧ adj (h i) x).card
    3 ≤ d 0 → 3 ≤ d 1 → 3 ≤ d 2 → 4 ≤ d 3 →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-- Branch `DenseQ`: Type-Q singleton 4-cut with all four outlet counts `≥ 4`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ∀ (v : Fin n) (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) →
    (∀ x, adj v x ↔ ∃ i, x = h i) →
    (∀ i j : Fin 4, adj (h i) (h j) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3)) →
    let K : Finset (Fin n) := insert v (Finset.univ.image h)
    let d (i : Fin 4) : ℕ := (Finset.univ.filter fun x => x ∉ K ∧ adj (h i) x).card
    (∀ i : Fin 4, 4 ≤ d i) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-- Named-outlet branches (`C0`, `Q2`, `Q3`): Type-C with `d 0 = 2`, Type-Q with `d 0 = 2 ∨ d 1 = 2`,
or Type-Q with `∀ i, 3 ≤ d i` and some `d s = 3`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ∀ (v : Fin n) (h : Fin 4 ↪ Fin n), (∀ i, h i ≠ v) →
    (∀ x, adj v x ↔ ∃ i, x = h i) →
    ∀ (isQ : Bool) (s : Fin 4) (k : ℕ) (f : Fin 4 → ℕ),
    (∀ i j : Fin 4, adj (h i) (h j) ↔
      if isQ then
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
        (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3)
      else
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
        (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)) →
    ((isQ = false ∧ s = 0 ∧ k = 2 ∧ f 0 = 2 ∧ f 1 = 2 ∧ f 2 = 2 ∧ f 3 = 4) ∨
     (isQ = true ∧ (s = 0 ∨ s = 1) ∧ k = 2 ∧ f 0 = 2 ∧ f 1 = 2 ∧ f 2 = 3 ∧ f 3 = 3) ∨
     (isQ = true ∧ k = 3 ∧ ∀ i, f i = 3)) →
    let K : Finset (Fin n) := insert v (Finset.univ.image h)
    let d (i : Fin 4) : ℕ := (Finset.univ.filter fun x => x ∉ K ∧ adj (h i) x).card
    d s = k → (∀ i, f i ≤ d i) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

section MainProof

private theorem outletCount_eq_filter {n : ℕ} {adj : Fin n → Fin n → Prop} (S : Star4 adj) (i : Fin 4) :
    S.outletCount i = (Finset.univ.filter fun x => x ∉ insert S.v (Finset.univ.image S.h) ∧ adj (S.h i) x).card := by
  unfold Star4.outletCount Star4.outlets Star4.outsiders Star4.core
  congr 1
  ext x
  simp

private theorem edgeC_true_iff (i j : Fin 4) :
    edgeC i j = true ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem edgeQ_true_iff (i j : Fin 4) :
    edgeQ i j = true ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

theorem main : H1 → H2 → H3 → OMA.R_opg_adams_conjecture_R3_H2_R1.H1 := by
  intro h1 h2 h3 n _ adj hirr htour _ _ hcut4 hex4
  refine exact_four_reduction ?_ ?_ ?_ ?_ ?_ n adj hirr htour hcut4 hex4
  · intro m R _ C hd0 hd1 hd2 hd3
    refine h3 m R C.irr C.tour C.v C.h C.hv C.out false 0 2
      (fun i => match i with | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 4)
      (fun i j => by simpa using (C.induced i j).trans (edgeC_true_iff i j))
      (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_ ?_
    · dsimp only; rw [← outletCount_eq_filter C.toStar4]; exact hd0
    · intro i; dsimp only; rw [← outletCount_eq_filter C.toStar4]; fin_cases i <;> [exact hd0.ge; exact hd1; exact hd2; exact hd3]
  · intro m R _ C hd0 hd1 hd2 hd3
    refine h1 m R C.irr C.tour C.v C.h C.hv C.out
      (fun i j => (C.induced i j).trans (edgeC_true_iff i j)) ?_ ?_ ?_ ?_
    · dsimp only; rw [← outletCount_eq_filter C.toStar4]; exact hd0
    · dsimp only; rw [← outletCount_eq_filter C.toStar4]; exact hd1
    · dsimp only; rw [← outletCount_eq_filter C.toStar4]; exact hd2
    · dsimp only; rw [← outletCount_eq_filter C.toStar4]; exact hd3
  · intro m R _ Q hor hd0 hd1 hd2 hd3
    rcases hor with hs0 | hs1
    · refine h3 m R Q.irr Q.tour Q.v Q.h Q.hv Q.out true 0 2
        (fun i => match i with | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 3)
        (fun i j => by simpa using (Q.induced i j).trans (edgeQ_true_iff i j))
        (Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩)) ?_ ?_
      · dsimp only; rw [← outletCount_eq_filter Q.toStar4]; exact hs0
      · intro i; dsimp only; rw [← outletCount_eq_filter Q.toStar4]; fin_cases i <;> [exact hd0; exact hd1; exact hd2; exact hd3]
    · refine h3 m R Q.irr Q.tour Q.v Q.h Q.hv Q.out true 1 2
        (fun i => match i with | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 3)
        (fun i j => by simpa using (Q.induced i j).trans (edgeQ_true_iff i j))
        (Or.inr (Or.inl ⟨rfl, Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩)) ?_ ?_
      · dsimp only; rw [← outletCount_eq_filter Q.toStar4]; exact hs1
      · intro i; dsimp only; rw [← outletCount_eq_filter Q.toStar4]; fin_cases i <;> [exact hd0; exact hd1; exact hd2; exact hd3]
  · intro m R _ Q hge3 ⟨s, hs⟩
    refine h3 m R Q.irr Q.tour Q.v Q.h Q.hv Q.out true s 3 (fun _ => 3)
      (fun i j => by simpa using (Q.induced i j).trans (edgeQ_true_iff i j))
      (Or.inr (Or.inr ⟨rfl, rfl, fun _ => rfl⟩)) ?_ ?_
    · dsimp only; rw [← outletCount_eq_filter Q.toStar4]; exact hs
    · intro i; dsimp only; rw [← outletCount_eq_filter Q.toStar4]; exact hge3 i
  · intro m R _ Q hge4
    refine h2 m R Q.irr Q.tour Q.v Q.h Q.hv Q.out
      (fun i j => (Q.induced i j).trans (edgeQ_true_iff i j)) ?_
    intro i; dsimp only; rw [← outletCount_eq_filter Q.toStar4]; exact hge4 i

end MainProof

end OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2
