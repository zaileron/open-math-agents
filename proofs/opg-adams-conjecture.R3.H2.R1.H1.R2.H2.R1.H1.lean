import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H2_R1
import Mathlib

/-! # Dense Q. From a tournament to sorted token counts, transfers and walk sums. -/

namespace OMA.AdamBridge

open OMA.S_opg_adams_conjecture

def pathSet {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : Set (List (Fin n)) :=
  {l | l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y}

noncomputable def pathCount {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : ℕ :=
  (pathSet adj x y).ncard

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

theorem mem_zip_rotate_one {l : List α} {x y : α} (hx : l.head? = some x)
    (hy : l.getLast? = some y) (p : α × α) :
    p ∈ l.zip (l.rotate 1) ↔ p ∈ l.zip l.tail ∨ p = (y, x) := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  have hy' : (x :: t).getLast (List.cons_ne_nil x t) = y := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t)] at hy
    exact Option.some.inj hy
  have hrot : (x :: t).rotate 1 = t ++ [x] := by simp
  rw [hrot, zip_cons_append_singleton, List.mem_append, List.mem_singleton, hy', List.tail_cons]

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

theorem snd_ne_of_mem_zip_tail {l : List α} {x : α} (hl : l.Nodup) (hx : l.head? = some x)
    {p : α × α} (hp : p ∈ l.zip l.tail) : p.2 ≠ x := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  intro h
  have h2 : p.2 ∈ t := (List.of_mem_zip hp).2
  rw [h] at h2
  exact (List.nodup_cons.1 hl).1 h2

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

variable {n : ℕ}

theorem pathSet_finite (adj : Fin n → Fin n → Prop) (x y : Fin n) : (pathSet adj x y).Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro l hl
  have h := hl.1.length_le_card
  simpa using h

theorem cycles_finite (adj : Fin n → Fin n → Prop) : (cycles adj).Finite :=
  Set.toFinite _

theorem mem_cycles_iff (R : Fin n → Fin n → Prop) (C : Finset (Fin n × Fin n)) :
    C ∈ cycles R ↔ (∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
      C = (l.zip (l.rotate 1)).toFinset) ∧ ∀ p ∈ C, R p.1 p.2 := by
  constructor
  · rintro ⟨l, hnd, hlen, hR, rfl⟩
    exact ⟨⟨l, hnd, hlen, rfl⟩, fun p hp => hR p (List.mem_toFinset.1 hp)⟩
  · rintro ⟨⟨l, hnd, hlen, rfl⟩, hR⟩
    exact ⟨l, hnd, hlen, fun p hp => hR p (List.mem_toFinset.2 hp), rfl⟩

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

theorem gain_identity {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    (cycles adj).ncard + (pathCount adj a b - 1) =
      (cycles (reverse adj a b)).ncard + pathCount adj b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact gain_identity_of_not_adj adj a b hab ((htour a b hne).1 hab)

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

def edgeQ (i j : Fin 4) : Bool :=
  (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)] : List (Fin 4 × Fin 4))

structure Star4 {n : ℕ} (adj : Fin n → Fin n → Prop) where
  irr : ∀ x, ¬ adj x x
  tour : ∀ x y, x ≠ y → (adj x y ↔ ¬ adj y x)
  v : Fin n
  h : Fin 4 ↪ Fin n
  hv : ∀ i : Fin 4, h i ≠ v
  out : ∀ x, adj v x ↔ ∃ i : Fin 4, x = h i

structure TypeQ {n : ℕ} (adj : Fin n → Fin n → Prop) extends Star4 adj where
  induced : ∀ i j : Fin 4, adj (h i) (h j) ↔ edgeQ i j = true

namespace Star4

open scoped Classical

variable {n : ℕ} {adj : Fin n → Fin n → Prop} (S : Star4 adj)

def core : Finset (Fin n) :=
  insert S.v (Finset.univ.image S.h)

def outsiders : Finset (Fin n) :=
  S.coreᶜ

noncomputable def outlets (i : Fin 4) : Finset (Fin n) :=
  S.outsiders.filter (fun x => adj (S.h i) x)

noncomputable def outletCount (i : Fin 4) : ℕ :=
  (S.outlets i).card

theorem head_mem_core (i : Fin 4) : S.h i ∈ S.core :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

end Star4

end OMA.Reid.Four.Heads

namespace OMA.Reid.M2

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid

section ListRuns

variable {n : ℕ}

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

end ListRuns

section RecordsAndStars

variable {n : ℕ}

def IsExteriorPath (adj : Fin n → Fin n → Prop) (K : Finset (Fin n)) (p : List (Fin n)) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain adj ∧ ∀ x ∈ p, x ∉ K

theorem finite_isExteriorPath (adj : Fin n → Fin n → Prop) (K : Finset (Fin n)) :
    {p : List (Fin n) | IsExteriorPath adj K p}.Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro p hp
  simpa using hp.2.1.length_le_card

structure ActualRecord (adj : Fin n → Fin n → Prop) (K : Finset (Fin n)) where
  paths : Finset (List (Fin n))
  card_le : paths.card ≤ 4
  valid : ∀ p ∈ paths, IsExteriorPath adj K p
  disjoint : (paths : Set (List (Fin n))).Pairwise List.Disjoint

end RecordsAndStars

section StarExtraction

variable {n : ℕ}

structure StarContext (adj : Fin n → Fin n → Prop) where
  v : Fin n
  heads : Fin 4 → Fin n
  heads_inj : Function.Injective heads
  v_ne_heads : ∀ i, v ≠ heads i
  v_out : ∀ x, adj v x ↔ ∃ i, x = heads i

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

end StarExtraction

end OMA.Reid.M2

namespace OMA.Reid.M2

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid

section SegmentDecomposition

variable {n : ℕ}

def splitKBlock (K : Finset (Fin n)) : List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [])
  | x :: xs =>
    if x ∈ K then
      let p := splitKBlock K xs
      (x :: p.1, p.2)
    else ([], x :: xs)

theorem splitKBlock_append (K : Finset (Fin n)) :
    ∀ l : List (Fin n), (splitKBlock K l).1 ++ (splitKBlock K l).2 = l
  | [] => rfl
  | x :: xs => by
    by_cases hx : x ∈ K
    · simp [splitKBlock, hx, splitKBlock_append K xs]
    · simp [splitKBlock, hx]

theorem splitKBlock_fst_mem (K : Finset (Fin n)) :
    ∀ l : List (Fin n), ∀ v ∈ (splitKBlock K l).1, v ∈ K
  | [] => by simp [splitKBlock]
  | x :: xs => by
    intro v hv
    by_cases hx : x ∈ K
    · simp only [splitKBlock, hx, ↓reduceIte, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hx
      · exact splitKBlock_fst_mem K xs v hv
    · simp [splitKBlock, hx] at hv

theorem splitKBlock_snd_head (K : Finset (Fin n)) :
    ∀ l : List (Fin n), ∀ h ∈ (splitKBlock K l).2.head?, h ∉ K
  | [] => by simp [splitKBlock]
  | x :: xs => by
    intro h hh
    by_cases hx : x ∈ K
    · simp only [splitKBlock, hx, ↓reduceIte] at hh
      exact splitKBlock_snd_head K xs h hh
    · simp only [splitKBlock, hx, ↓reduceIte, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hh
      subst hh
      exact hx

theorem splitKBlock_snd_length_le (K : Finset (Fin n)) :
    ∀ l : List (Fin n), (splitKBlock K l).2.length ≤ l.length
  | [] => by simp [splitKBlock]
  | x :: xs => by
    by_cases hx : x ∈ K
    · simp only [splitKBlock, hx, ↓reduceIte, List.length_cons]
      exact Nat.le_succ_of_le (splitKBlock_snd_length_le K xs)
    · simp [splitKBlock, hx]

theorem splitKBlock_eq_of_append (K : Finset (Fin n)) :
    ∀ (k rest : List (Fin n)), (∀ x ∈ k, x ∈ K) → (∀ y ∈ rest.head?, y ∉ K) →
      splitKBlock K (k ++ rest) = (k, rest)
  | [], rest, _, hrest => by
    cases rest with
    | nil => rfl
    | cons y ys =>
      have hy : y ∉ K := hrest y rfl
      simp [splitKBlock, hy]
  | x :: xs, rest, hk, hrest => by
    have hx : x ∈ K := hk x List.mem_cons_self
    have ih := splitKBlock_eq_of_append K xs rest
      (fun z hz => hk z (List.mem_cons_of_mem _ hz)) hrest
    simp [splitKBlock, hx, ih]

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

def toSegs (K : Finset (Fin n)) : List (Fin n) → List (List (Fin n) × List (Fin n))
  | [] => []
  | x :: xs =>
    let kb := splitKBlock K (x :: xs)
    let ob := splitORun K kb.2
    (kb.1, ob.1) :: toSegs K ob.2
termination_by l => l.length
decreasing_by
  have h1 : (splitORun K (splitKBlock K (x :: xs)).2).2.length ≤
      (splitKBlock K (x :: xs)).2.length := splitORun_snd_length_le K _
  have h2 : (splitKBlock K (x :: xs)).2.length ≤ (x :: xs).length :=
    splitKBlock_snd_length_le K _
  by_cases hx : x ∈ K
  · have hlt : (splitKBlock K (x :: xs)).2.length < (x :: xs).length := by
      simp only [splitKBlock, hx, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (splitKBlock_snd_length_le K xs)
    omega
  · have hk2 : (splitKBlock K (x :: xs)).2 = x :: xs := by simp [splitKBlock, hx]
    rw [hk2] at h1 ⊢
    simp only [splitORun, hx, ↓reduceIte, List.length_cons]
    exact Nat.lt_succ_of_le (splitORun_snd_length_le K xs)

theorem toSegs_nil (K : Finset (Fin n)) : toSegs K [] = [] := by
  simp [toSegs]

def expandSegs (segs : List (List (Fin n) × List (Fin n))) : List (Fin n) :=
  segs.flatMap (fun p => p.1 ++ p.2)

def ValidSegs (K : Finset (Fin n)) (segs : List (List (Fin n) × List (Fin n))) : Prop :=
  ∀ p ∈ segs, p.1 ≠ [] ∧ (∀ x ∈ p.1, x ∈ K) ∧ p.2 ≠ [] ∧ (∀ y ∈ p.2, y ∉ K)

theorem toSegs_expandSegs (K : Finset (Fin n)) :
    ∀ segs : List (List (Fin n) × List (Fin n)), ValidSegs K segs →
      toSegs K (expandSegs segs) = segs
  | [], _ => by simp [expandSegs, toSegs_nil]
  | (κ, τ) :: rest, hv => by
    have hp := hv (κ, τ) List.mem_cons_self
    have hv_rest : ValidSegs K rest := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    have hrest_head : ∀ z ∈ (expandSegs rest).head?, z ∈ K := by
      intro z hz
      cases rest with
      | nil => simp [expandSegs] at hz
      | cons q qs =>
        have hq := hv_rest q List.mem_cons_self
        cases hq1 : q.1 with
        | nil => exact absurd hq1 hq.1
        | cons a as =>
          simp only [expandSegs, List.flatMap_cons, hq1, List.cons_append, List.head?_cons,
            Option.mem_def, Option.some.injEq] at hz
          subst hz
          exact hq.2.1 a (by rw [hq1]; exact List.mem_cons_self)
    have hτ_head : ∀ z ∈ (τ ++ expandSegs rest).head?, z ∉ K := by
      intro z hz
      cases hτ : τ with
      | nil => exact absurd hτ hp.2.2.1
      | cons b bs =>
        simp only [hτ, List.cons_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hz
        subst hz
        exact hp.2.2.2 b (by rw [hτ]; exact List.mem_cons_self)
    have hkb : splitKBlock K ((κ ++ τ) ++ expandSegs rest) = (κ, τ ++ expandSegs rest) := by
      rw [List.append_assoc]
      exact splitKBlock_eq_of_append K κ (τ ++ expandSegs rest) hp.2.1 hτ_head
    have hob : splitORun K (τ ++ expandSegs rest) = (τ, expandSegs rest) :=
      splitORun_eq_of_append K τ (expandSegs rest) hp.2.2.2 hrest_head
    have hne : (κ ++ τ) ++ expandSegs rest ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_nil] at hlen
      cases hκ : κ with
      | nil => exact absurd hκ hp.1
      | cons a as => simp [hκ] at hlen
    cases hflat : (κ ++ τ) ++ expandSegs rest with
    | nil => exact absurd hflat hne
    | cons x xs =>
      have hexp_eq : expandSegs ((κ, τ) :: rest) = (κ ++ τ) ++ expandSegs rest := rfl
      rw [hexp_eq, hflat, toSegs, ← hflat, hkb, hob]
      congr 1
      exact toSegs_expandSegs K rest hv_rest

theorem expandSegs_toSegs_of_ends_out (K : Finset (Fin n)) :
    ∀ l : List (Fin n), (∀ x ∈ l.head?, x ∈ K) → (∀ y ∈ l.getLast?, y ∉ K) →
      ValidSegs K (toSegs K l) ∧ expandSegs (toSegs K l) = l
  | [], _, _ => by
    rw [toSegs_nil]
    exact ⟨fun _ hp => by simp at hp, rfl⟩
  | x :: xs, hh, hl => by
    have hxK : x ∈ K := hh x rfl
    set kb := splitKBlock K (x :: xs)
    set ob := splitORun K kb.2
    have hkb_app : kb.1 ++ kb.2 = x :: xs := splitKBlock_append K (x :: xs)
    have hob_app : ob.1 ++ ob.2 = kb.2 := splitORun_append K kb.2
    have hkb1_ne : kb.1 ≠ [] := by
      intro h0
      rw [h0, List.nil_append] at hkb_app
      have := splitKBlock_snd_head K (x :: xs) x
      rw [show (splitKBlock K (x :: xs)).2 = kb.2 from rfl, hkb_app] at this
      exact this rfl hxK
    have hkb2_ne : kb.2 ≠ [] := by
      intro h0
      rw [h0, List.append_nil] at hkb_app
      have hlast : (x :: xs).getLast? = some ((x :: xs).getLast (List.cons_ne_nil x xs)) :=
        List.getLast?_eq_some_getLast _
      have hy_notK := hl _ hlast
      have hy_mem : (x :: xs).getLast (List.cons_ne_nil x xs) ∈ kb.1 := by
        rw [hkb_app]; exact List.getLast_mem _
      exact hy_notK (splitKBlock_fst_mem K (x :: xs) _ hy_mem)
    have hob1_ne : ob.1 ≠ [] := by
      intro h0
      rw [h0, List.nil_append] at hob_app
      cases hkb2 : kb.2 with
      | nil => exact absurd hkb2 hkb2_ne
      | cons y ys =>
        have hy_notK := splitKBlock_snd_head K (x :: xs) y
        rw [show (splitKBlock K (x :: xs)).2 = kb.2 from rfl, hkb2] at hy_notK
        have hy_K := splitORun_snd_head K kb.2 y
        rw [show (splitORun K kb.2).2 = ob.2 from rfl, hob_app, hkb2] at hy_K
        exact hy_notK rfl (hy_K rfl)
    have hob2_head : ∀ z ∈ ob.2.head?, z ∈ K := splitORun_snd_head K kb.2
    have hob2_last : ∀ z ∈ ob.2.getLast?, z ∉ K := by
      intro z hz
      cases hob2 : ob.2 with
      | nil => rw [hob2] at hz; simp at hz
      | cons w ws =>
        have hlast_eq : (x :: xs).getLast? = ob.2.getLast? := by
          rw [← hkb_app, ← hob_app]
          have hne1 : ob.1 ++ ob.2 ≠ [] := by
            intro h; rw [hob2] at h; simp at h
          rw [List.getLast?_append_of_ne_nil _ hne1,
            List.getLast?_append_of_ne_nil _ (by rw [hob2]; exact List.cons_ne_nil _ _)]
        rw [← hlast_eq] at hz
        exact hl z hz
    have hdec : (x :: xs).length > ob.2.length := by
      have h1 : ob.2.length ≤ kb.2.length := splitORun_snd_length_le K kb.2
      have hlen_app : kb.1.length + kb.2.length = (x :: xs).length := by
        rw [← List.length_append, hkb_app]
      have hpos : 1 ≤ kb.1.length := List.length_pos_of_ne_nil hkb1_ne
      omega
    obtain ⟨ih_v, ih_e⟩ := expandSegs_toSegs_of_ends_out K ob.2 hob2_head hob2_last
    rw [toSegs]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hkb1_ne, splitKBlock_fst_mem K (x :: xs), hob1_ne, splitORun_fst_not_mem K kb.2⟩
      · exact ih_v p hp
    · change kb.1 ++ ob.1 ++ expandSegs (toSegs K ob.2) = x :: xs
      rw [ih_e, List.append_assoc, hob_app, hkb_app]
termination_by l => l.length
decreasing_by
  by_cases hx : x ∈ K
  · have h1 := splitORun_snd_length_le K (splitKBlock K xs).2
    have h2 : (splitKBlock K (x :: xs)).2 = (splitKBlock K xs).2 := by simp [splitKBlock, hx]
    have h3 := splitKBlock_snd_length_le K xs
    rw [h2]
    exact Nat.lt_succ_of_le (h1.trans h3)
  · have h2 : (splitKBlock K (x :: xs)).2 = x :: xs := by simp [splitKBlock, hx]
    have h3 : (splitORun K (x :: xs)).2 = (splitORun K xs).2 := by simp [splitORun, hx]
    have h1 := splitORun_snd_length_le K xs
    rw [h2, h3]
    exact Nat.lt_succ_of_le h1

end SegmentDecomposition

section LinearStarWords

variable {n : ℕ}

def subAdj (adj : Fin n → Fin n → Prop) (v : Fin n) (a b : Fin n) : Prop :=
  a ≠ v ∧ b ≠ v ∧ adj a b

structure LinearWord (adj : Fin n → Fin n → Prop) (S : StarContext adj)
    (R : ActualRecord adj S.K) where
  segs : List (List (Fin n) × List (Fin n))
  tailCore : List (Fin n)
  nonempty_word : segs ≠ [] ∨ tailCore ≠ []
  tokens_nodup : (segs.map Prod.snd).Nodup
  tokens_eq : (segs.map Prod.snd).toFinset = R.paths
  core_heads : ∀ κ ∈ tailCore :: segs.map Prod.fst,
    (∀ x ∈ κ, x ∈ S.K ∧ x ≠ S.v) ∧ κ.Nodup ∧ κ.IsChain adj
  segs_core_ne : ∀ p ∈ segs, p.1 ≠ []
  core_disjoint : (tailCore :: segs.map Prod.fst).Pairwise List.Disjoint
  join_inner : ∀ p ∈ segs, (p.1 ++ p.2).IsChain adj
  join_outer : ∀ q ∈ segs.zip segs.tail, (q.1.2 ++ q.2.1).IsChain adj
  join_tail : tailCore ≠ [] → ∀ p ∈ segs.getLast?, (p.2 ++ tailCore).IsChain adj

def LinearWord.expand {adj : Fin n → Fin n → Prop} {S : StarContext adj}
    {R : ActualRecord adj S.K} (w : LinearWord adj S R) : List (Fin n) :=
  expandSegs w.segs ++ w.tailCore

theorem LinearWord.expand_nodup {adj : Fin n → Fin n → Prop} {S : StarContext adj}
    {R : ActualRecord adj S.K} (w : LinearWord adj S R) : w.expand.Nodup := by
  have hpiece : ∀ p ∈ w.segs, (p.1 ++ p.2).Nodup := by
    intro p hp
    have hc := w.core_heads p.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
    have hr : p.2 ∈ R.paths := by
      rw [← w.tokens_eq, List.mem_toFinset]
      exact List.mem_map_of_mem hp
    have ho := R.valid p.2 hr
    refine List.nodup_append.2 ⟨hc.2.1, ho.2.1, fun x hx1 y hy1 hxy => ?_⟩
    subst hxy
    exact ho.2.2.2 x hy1 (hc.1 x hx1).1
  have hpw_piece : (w.segs.map (fun p => p.1 ++ p.2)).Pairwise List.Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    intro x hx1 hx2
    have hci := w.core_heads w.segs[i].1 (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem hi)))
    have hcj := w.core_heads w.segs[j].1 (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem hj)))
    have hri : w.segs[i].2 ∈ R.paths := by
      rw [← w.tokens_eq, List.mem_toFinset]
      exact List.mem_map_of_mem (List.getElem_mem hi)
    have hrj : w.segs[j].2 ∈ R.paths := by
      rw [← w.tokens_eq, List.mem_toFinset]
      exact List.mem_map_of_mem (List.getElem_mem hj)
    have hoi := R.valid _ hri
    have hoj := R.valid _ hrj
    rcases List.mem_append.1 hx1 with hx1k | hx1o <;> rcases List.mem_append.1 hx2 with hx2k | hx2o
    · have hpw_k := (List.pairwise_cons.1 w.core_disjoint).2
      have hp := (List.pairwise_iff_getElem.1 hpw_k) i j (by simpa using hi) (by simpa using hj) hij
      simp only [List.getElem_map] at hp
      exact hp hx1k hx2k
    · exact hoj.2.2.2 x hx2o (hci.1 x hx1k).1
    · exact hoi.2.2.2 x hx1o (hcj.1 x hx2k).1
    · have hne_tok : w.segs[i].2 ≠ w.segs[j].2 := by
        intro heq
        have hpw_t := w.tokens_nodup
        rw [List.nodup_iff_injective_getElem] at hpw_t
        have hij' : (⟨i, by simpa using hi⟩ : Fin (w.segs.map Prod.snd).length) =
            ⟨j, by simpa using hj⟩ := hpw_t (by simpa using heq)
        exact absurd (Fin.val_eq_of_eq hij') (Nat.ne_of_lt hij)
      exact R.disjoint hri hrj hne_tok hx1o hx2o
  have hexp_nd : (expandSegs w.segs).Nodup := by
    have happ : (w.segs.map (fun p => p.1 ++ p.2)).flatten = expandSegs w.segs := rfl
    rw [← happ, List.nodup_flatten]
    exact ⟨fun l hl => by rcases List.mem_map.1 hl with ⟨p, hp, rfl⟩; exact hpiece p hp, hpw_piece⟩
  have htail_nd : w.tailCore.Nodup := (w.core_heads w.tailCore List.mem_cons_self).2.1
  refine List.nodup_append.2 ⟨hexp_nd, htail_nd, fun x hx1 y hy1 hxy => ?_⟩
  subst hxy
  rw [expandSegs, List.mem_flatMap] at hx1
  obtain ⟨p, hp, hxp⟩ := hx1
  rcases List.mem_append.1 hxp with hxk | hxo
  · exact (List.pairwise_cons.1 w.core_disjoint).1 p.1 (List.mem_map_of_mem hp) hy1 hxk
  · have hr : p.2 ∈ R.paths := by
      rw [← w.tokens_eq, List.mem_toFinset]
      exact List.mem_map_of_mem hp
    exact (R.valid p.2 hr).2.2.2 x hxo ((w.core_heads w.tailCore List.mem_cons_self).1 x hy1).1

theorem LinearWord.expand_isChain_subAdj {adj : Fin n → Fin n → Prop} {S : StarContext adj}
    {R : ActualRecord adj S.K} (w : LinearWord adj S R) :
    w.expand.IsChain (subAdj adj S.v) := by
  have hnotv : ∀ x ∈ w.expand, x ≠ S.v := by
    intro x hx
    rw [LinearWord.expand, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · rw [expandSegs, List.mem_flatMap] at hx1
      obtain ⟨p, hp, hxp⟩ := hx1
      rcases List.mem_append.1 hxp with hxk | hxo
      · exact (w.core_heads p.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)) |>.1 x hxk).2
      · have hr : p.2 ∈ R.paths := by
          rw [← w.tokens_eq, List.mem_toFinset]
          exact List.mem_map_of_mem hp
        intro hxv
        subst hxv
        exact (R.valid p.2 hr).2.2.2 S.v hxo S.v_mem_K
    · exact (w.core_heads w.tailCore List.mem_cons_self |>.1 x hx2).2
  have hch_adj : w.expand.IsChain adj := by
    have hseg_valid : ∀ p ∈ w.segs, p.1 ≠ [] ∧ p.2 ≠ [] ∧ (p.1 ++ p.2).IsChain adj := by
      intro p hp
      have hr : p.2 ∈ R.paths := by
        rw [← w.tokens_eq, List.mem_toFinset]
        exact List.mem_map_of_mem hp
      exact ⟨w.segs_core_ne p hp, (R.valid p.2 hr).1, w.join_inner p hp⟩
    have hexp_ch : (expandSegs w.segs).IsChain adj := by
      have hsub : ∀ segs : List (List (Fin n) × List (Fin n)),
          (∀ p ∈ segs, p.1 ≠ [] ∧ p.2 ≠ [] ∧ (p.1 ++ p.2).IsChain adj) →
          (∀ q ∈ segs.zip segs.tail, (q.1.2 ++ q.2.1).IsChain adj) →
          (expandSegs segs).IsChain adj := by
        intro segs hv hj
        induction segs with
        | nil => simp [expandSegs]
        | cons p ps ih =>
          cases ps with
          | nil =>
            simpa [expandSegs] using (hv p List.mem_cons_self).2.2
          | cons q qs =>
            have hp := hv p List.mem_cons_self
            have hq := hv q (List.mem_cons_of_mem _ List.mem_cons_self)
            have hih := ih (fun r hr => hv r (List.mem_cons_of_mem _ hr))
              (fun r hr => hj r (List.mem_cons_of_mem _ hr))
            have hjoin : (p.2 ++ q.1).IsChain adj := hj (p, q) (by simp)
            have hlast_p : ∃ u, p.2.getLast? = some u :=
              ⟨_, List.getLast?_eq_some_getLast hp.2.1⟩
            have hhead_q : ∃ w₀, q.1.head? = some w₀ := by
              cases hq1 : q.1 with
              | nil => exact absurd hq1 hq.1
              | cons w₀ ws => exact ⟨w₀, rfl⟩
            obtain ⟨u, hu⟩ := hlast_p
            obtain ⟨w₀, hw₀⟩ := hhead_q
            have hadj_uw : adj u w₀ := (List.isChain_append.1 hjoin).2.2 u hu w₀ hw₀
            have hlast_pq : (p.1 ++ p.2).getLast? = some u := by
              rw [List.getLast?_append_of_ne_nil _ hp.2.1, hu]
            have hhead_rest : (expandSegs (q :: qs)).head? = some w₀ := by
              cases hq1 : q.1 with
              | nil => exact absurd hq1 hq.1
              | cons w' ws =>
                simp only [hq1, List.head?_cons, Option.some.injEq] at hw₀
                subst hw₀
                simp [expandSegs, hq1]
            simp only [expandSegs, List.flatMap_cons]
            exact List.isChain_append.2 ⟨hp.2.2, hih, fun x hx y hy => by
              rw [hlast_pq] at hx
              change y ∈ (expandSegs (q :: qs)).head? at hy
              rw [hhead_rest] at hy
              cases hx; cases hy; exact hadj_uw⟩
      exact hsub w.segs hseg_valid w.join_outer
    have htail_ch : w.tailCore.IsChain adj := (w.core_heads w.tailCore List.mem_cons_self).2.2
    rw [LinearWord.expand]
    refine List.isChain_append.2 ⟨hexp_ch, htail_ch, fun x hx y hy => ?_⟩
    cases hs : w.segs with
    | nil => simp [hs, expandSegs] at hx
    | cons s0 rest =>
      have hne_segs : w.segs ≠ [] := by simp [hs]
      have hlast_some : ∃ p, w.segs.getLast? = some p := ⟨_, List.getLast?_eq_some_getLast hne_segs⟩
      obtain ⟨p, hp_last⟩ := hlast_some
      have hp_mem : p ∈ w.segs := List.mem_of_getLast? hp_last
      have hpv := hseg_valid p hp_mem
      have htail_ne : w.tailCore ≠ [] := by
        intro h0; rw [h0] at hy; simp at hy
      have hjoin_t := w.join_tail htail_ne p hp_last
      have hlast_exp : (expandSegs w.segs).getLast? = p.2.getLast? := by
        obtain ⟨pref, hpref⟩ : ∃ pref, w.segs = pref ++ [p] := by
          refine ⟨w.segs.dropLast, ?_⟩
          have hget : w.segs.getLast hne_segs = p := by
            rw [List.getLast?_eq_some_getLast hne_segs] at hp_last
            exact Option.some.inj hp_last
          rw [← hget]
          exact (List.dropLast_concat_getLast hne_segs).symm
        rw [hpref]
        simp only [expandSegs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hne_p : p.1 ++ p.2 ≠ [] := fun h0 => by simp [hpv.2.1] at h0
        rw [List.getLast?_append_of_ne_nil _ hne_p, List.getLast?_append_of_ne_nil _ hpv.2.1]
      rw [hlast_exp] at hx
      exact (List.isChain_append.1 hjoin_t).2.2 x hx y hy
  rw [isChain_iff_forall_zip_tail] at hch_adj ⊢
  intro e he
  exact ⟨hnotv e.1 (List.of_mem_zip he).1, hnotv e.2 (List.mem_of_mem_tail (List.of_mem_zip he).2),
    hch_adj e he⟩

end LinearStarWords

end OMA.Reid.M2

namespace OMA.Reid.M2

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid

section StarGainFormula

variable {n : ℕ}

noncomputable def starGainInt (adj : Fin n → Fin n → Prop) (a b : Fin n) : ℤ :=
  ((cycles adj).ncard : ℤ) - (cycles (reverse adj a b)).ncard

theorem starGainInt_eq_pathCount_diff (adj : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (a b : Fin n) (hab : adj a b) :
    starGainInt adj a b = (pathCount adj b a : ℤ) - pathCount adj a b + 1 :=
  gain_identity_int adj hirr htour a b hab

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

section AnalyticThreeFourTokens

variable {n : ℕ}

theorem length_le_flatten_of_ne_nil {α : Type*} :
    ∀ L : List (List α), (∀ κ ∈ L, κ ≠ []) → L.length ≤ L.flatten.length
  | [], _ => by simp
  | κ :: rest, hne => by
    have h1 : 1 ≤ κ.length := List.length_pos_of_ne_nil (hne κ List.mem_cons_self)
    have h2 := length_le_flatten_of_ne_nil rest (fun r hr => hne r (List.mem_cons_of_mem _ hr))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

end AnalyticThreeFourTokens

end OMA.Reid.M2

namespace OMA.Reid.M2

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid

section FiniteDoubleCount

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

end FiniteDoubleCount

section SplitOrAppend

variable {n : ℕ}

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

end OMA.Reid.M2

namespace OMA.Reid.Four.DenseQKernel

def tokA (t : Nat) : Nat := if t < 240 then 1 + t / 16 else t - 239

def tokB (t : Nat) : Nat := if t < 240 then t % 16 else t - 239

def tokSing (t : Nat) : Bool := decide (t >= 240)

def mkTok (a b : Nat) (sing : Bool) : Nat := if sing then 239 + a else 16 * (a - 1) + b

def pack4 (a b c d : Nat) : Nat := a ||| (b <<< 8) ||| (c <<< 16) ||| (d <<< 24)

def slotAt (w k : Nat) : Nat := (w >>> (8 * k)) &&& 255

def lenT (w : Nat) : Nat :=
  (if slotAt w 0 < 255 then 1 else 0) + (if slotAt w 1 < 255 then 1 else 0) +
  (if slotAt w 2 < 255 then 1 else 0) + (if slotAt w 3 < 255 then 1 else 0)

def swap2 (x y : Nat) : Nat × Nat := if x <= y then (x, y) else (y, x)

def sort4 (a b c d : Nat) : Nat :=
  let p1 := swap2 a b
  let p2 := swap2 c d
  let p3 := swap2 p1.1 p2.1
  let p4 := swap2 p1.2 p2.2
  let p5 := swap2 p4.1 p3.2
  pack4 p3.1 p5.1 p5.2 p4.2

def insertT (w x : Nat) : Nat :=
  sort4 (slotAt w 0) (slotAt w 1) (slotAt w 2) x

def removeSlot (w k : Nat) : Nat :=
  match k with
  | 0 => pack4 (slotAt w 1) (slotAt w 2) (slotAt w 3) 255
  | 1 => pack4 (slotAt w 0) (slotAt w 2) (slotAt w 3) 255
  | 2 => pack4 (slotAt w 0) (slotAt w 1) (slotAt w 3) 255
  | _ => pack4 (slotAt w 0) (slotAt w 1) (slotAt w 2) 255

def sortedT (w : Nat) : Bool :=
  let a := slotAt w 0; let b := slotAt w 1; let c := slotAt w 2; let d := slotAt w 3
  a <= b && b <= c && c <= d && d <= 255

def countSlot (w x : Nat) : Nat :=
  (if slotAt w 0 == x then 1 else 0) + (if slotAt w 1 == x then 1 else 0) +
  (if slotAt w 2 == x then 1 else 0) + (if slotAt w 3 == x then 1 else 0)

def countPoolA (w pm : Nat) : Nat :=
  (if slotAt w 0 < 255 && ((pm >>> tokA (slotAt w 0)) &&& 1) == 1 then 1 else 0) +
  (if slotAt w 1 < 255 && ((pm >>> tokA (slotAt w 1)) &&& 1) == 1 then 1 else 0) +
  (if slotAt w 2 < 255 && ((pm >>> tokA (slotAt w 2)) &&& 1) == 1 then 1 else 0) +
  (if slotAt w 3 < 255 && ((pm >>> tokA (slotAt w 3)) &&& 1) == 1 then 1 else 0)

def budgetOp (par mode pm sel : Nat) : Nat :=
  match mode with
  | 0 => 4 - countPoolA par pm
  | 2 => 1
  | _ => countSlot par sel

def isHeadPoolSubset (pm : Nat) : Bool :=
  [0, 1, 2, 3].any fun h =>
    (List.range 16).all fun c => !((c >>> h) &&& 1 == 1) || ((pm >>> c) &&& 1 == 1)

def invOp (par mode pm sel u : Nat) : Nat :=
  ([0, 1, 2, 3].foldl (fun acc j =>
    let y := slotAt u j
    if y >= 255 then acc
    else
      let c := tokA y; let b := tokB y; let sing := tokSing y
      if !(((pm >>> c) &&& 1) == 1) then acc
      else
        let rest := removeSlot u j
        let acc1 := if sing && (mode == 0 || mode == 2) && rest == par then acc + 1 else acc
        if mode == 1 && !sing then acc1
        else
          [0, 1, 2].foldl (fun acc2 i =>
            let x := slotAt rest i
            if x >= 255 then acc2
            else
              let a := tokA x; let d := tokB x
              if (mode == 2 || mode == 3) && ((pm >>> d) &&& 1) == 1 then acc2
              else
                let merged := mkTok a b false
                if sel != 255 && merged != sel then acc2
                else if insertT (removeSlot rest i) merged == par then acc2 + 1 else acc2) acc1) 0)

end OMA.Reid.Four.DenseQKernel

namespace OMA.Reid.Four.DenseQReplay

open OMA.Reid.Four.DenseQKernel

private theorem testBit_lt_256_ra (x i : Nat) (hx : x < 256) (hi : 8 ≤ i) : x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 256 ≤ 2 ^ i := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by omega) hi)
  have hdiv : x / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)
  simp [hdiv]

private theorem testBit_255_ra (i : Nat) : (255 : Nat).testBit i = decide (i < 8) := by
  by_cases hi : i < 8
  · rw [decide_eq_true hi]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [decide_eq_false hi]
    exact testBit_lt_256_ra 255 i (by omega) (by omega)

theorem slotAt_pack4 (a b c d : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    slotAt (pack4 a b c d) 0 = a ∧
    slotAt (pack4 a b c d) 1 = b ∧
    slotAt (pack4 a b c d) 2 = c ∧
    slotAt (pack4 a b c d) 3 = d := by
  have helper : ∀ (k res : Nat), res < 256 →
      (∀ i, i < 8 → ((pack4 a b c d).testBit (8 * k + i)) = res.testBit i) →
      slotAt (pack4 a b c d) k = res := by
    intro k res hres hbits
    unfold slotAt
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_255_ra]
    by_cases hi : i < 8
    · simp [hi, hbits i hi]
    · simp [hi, testBit_lt_256_ra res i hres (by omega)]
  refine ⟨helper 0 a ha ?_, helper 1 b hb ?_, helper 2 c hc ?_, helper 3 d hd ?_⟩
  · intro i hi
    unfold pack4
    simp only [Nat.mul_zero, Nat.zero_add, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h1 : ¬(8 ≤ i) := by omega
    have h2 : ¬(16 ≤ i) := by omega
    have h3 : ¬(24 ≤ i) := by omega
    simp [h1, h2, h3]
  · intro i hi
    unfold pack4
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    have h0 : a.testBit (8 * 1 + i) = false := testBit_lt_256_ra a _ ha (by omega)
    have h1 : 8 ≤ 8 * 1 + i := by omega
    have h1s : 8 * 1 + i - 8 = i := by omega
    have h2 : ¬(16 ≤ 8 * 1 + i) := by omega
    have h3 : ¬(24 ≤ 8 * 1 + i) := by omega
    simp [h0, h1, h1s, h2, h3]
  · intro i hi
    unfold pack4
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    have h0 : a.testBit (8 * 2 + i) = false := testBit_lt_256_ra a _ ha (by omega)
    have h1 : 8 ≤ 8 * 2 + i := by omega
    have h1b : b.testBit (8 * 2 + i - 8) = false := testBit_lt_256_ra b _ hb (by omega)
    have h2 : 16 ≤ 8 * 2 + i := by omega
    have h2s : 8 * 2 + i - 16 = i := by omega
    have h3 : ¬(24 ≤ 8 * 2 + i) := by omega
    simp [h0, h1, h1b, h2, h2s, h3]
  · intro i hi
    unfold pack4
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    have h0 : a.testBit (8 * 3 + i) = false := testBit_lt_256_ra a _ ha (by omega)
    have h1 : 8 ≤ 8 * 3 + i := by omega
    have h1b : b.testBit (8 * 3 + i - 8) = false := testBit_lt_256_ra b _ hb (by omega)
    have h2 : 16 ≤ 8 * 3 + i := by omega
    have h2c : c.testBit (8 * 3 + i - 16) = false := testBit_lt_256_ra c _ hc (by omega)
    have h3 : 24 ≤ 8 * 3 + i := by omega
    have h3s : 8 * 3 + i - 24 = i := by omega
    simp [h0, h1, h1b, h2, h2c, h3, h3s]

private theorem swap2_eq (x y : Nat) :
    (swap2 x y).1 = min x y ∧ (swap2 x y).2 = max x y := by
  unfold swap2
  split_ifs with h
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

private theorem swap2_perm (x y : Nat) : [(swap2 x y).1, (swap2 x y).2].Perm [x, y] := by
  unfold swap2
  split_ifs with h
  · exact .refl _
  · exact .swap _ _ _

theorem sort4_eq_swap_perm (a b c d : Nat) :
    ∃ a' b' c' d', sort4 a b c d = pack4 a' b' c' d' ∧
      a' ≤ b' ∧ b' ≤ c' ∧ c' ≤ d' ∧
      [a', b', c', d'].Perm [a, b, c, d] := by
  unfold sort4
  dsimp only
  let p0 := swap2 a b
  let p1 := swap2 c d
  let p2 := swap2 p0.1 p1.1
  let p3 := swap2 p0.2 p1.2
  let p4 := swap2 p3.1 p2.2
  have h_le : p2.1 ≤ p4.1 ∧ p4.1 ≤ p4.2 ∧ p4.2 ≤ p3.2 := by
    dsimp only [p4, p3, p2, p1, p0]
    simp only [swap2_eq]
    omega
  refine ⟨p2.1, p4.1, p4.2, p3.2, rfl, h_le.1, h_le.2.1, h_le.2.2, ?_⟩
  have q1 : [p0.1, p0.2, p1.1, p1.2].Perm [a, b, c, d] :=
    List.Perm.append (swap2_perm a b) (swap2_perm c d)
  have q2 : [p0.1, p1.1, p0.2, p1.2].Perm [p0.1, p0.2, p1.1, p1.2] :=
    .cons _ (.swap _ _ _)
  have q3 : [p2.1, p2.2, p3.1, p3.2].Perm [p0.1, p1.1, p0.2, p1.2] :=
    List.Perm.append (swap2_perm p0.1 p1.1) (swap2_perm p0.2 p1.2)
  have q4 : [p2.1, p3.1, p2.2, p3.2].Perm [p2.1, p2.2, p3.1, p3.2] :=
    .cons _ (.swap _ _ _)
  have q5 : [p2.1, p4.1, p4.2, p3.2].Perm [p2.1, p3.1, p2.2, p3.2] :=
    .cons _ ((swap2_perm p3.1 p2.2).append (.refl [p3.2]))
  exact q5.trans (q4.trans (q3.trans (q2.trans q1)))

end OMA.Reid.Four.DenseQReplay

namespace OMA.Reid.Four.DenseQ

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid OMA.Reid.Four

open OMA.Reid.Four.DenseQKernel OMA.Reid.Four.DenseQReplay

open OMA.Reid.M2

section KernelSoundnessBridge

theorem map_attach_eq_map {α β : Type*} (l : List α) (f : {x : α // x ∈ l} → β)
    (g : α → β) (h : ∀ x (hx : x ∈ l), f ⟨x, hx⟩ = g x) :
    l.attach.map f = l.map g := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (h a List.mem_cons_self) ?_
    exact ih (fun x => f ⟨x.1, List.mem_cons_of_mem _ x.2⟩)
      (fun x hx => h x (List.mem_cons_of_mem _ hx))

end KernelSoundnessBridge

section StarModelQ

open scoped Classical

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

noncomputable def starContextOfTypeQ (Q : Heads.TypeQ adj) : StarContext adj where
  v := Q.v
  heads := Q.h
  heads_inj := Q.h.injective
  v_ne_heads := fun i => (Q.hv i).symm
  v_out := Q.out

theorem starContextOfTypeQ_K (Q : Heads.TypeQ adj) :
    (starContextOfTypeQ Q).K = Q.core := rfl

noncomputable def qCol (Q : Heads.TypeQ adj) (z : Fin n) : ℕ :=
  (if adj (Q.h 0) z then 1 else 0) +
  (if adj (Q.h 1) z then 2 else 0) +
  (if adj (Q.h 2) z then 4 else 0) +
  (if adj (Q.h 3) z then 8 else 0)

theorem qCol_lt_16 (Q : Heads.TypeQ adj) (z : Fin n) : qCol Q z < 16 := by
  unfold qCol; split_ifs <;> omega

theorem qCol_bit_iff (Q : Heads.TypeQ adj) (z : Fin n) (i : Fin 4) :
    ((qCol Q z >>> i.1) &&& 1 == 1) = true ↔ adj (Q.h i) z := by
  unfold qCol
  fin_cases i <;> simp <;> split_ifs <;> simp_all

theorem qCol_pos_iff (Q : Heads.TypeQ adj) (z : Fin n) :
    qCol Q z ≠ 0 ↔ ∃ i : Fin 4, adj (Q.h i) z := by
  constructor
  · intro hne
    unfold qCol at hne
    by_cases h0 : adj (Q.h 0) z
    · exact ⟨0, h0⟩
    · by_cases h1 : adj (Q.h 1) z
      · exact ⟨1, h1⟩
      · by_cases h2 : adj (Q.h 2) z
        · exact ⟨2, h2⟩
        · by_cases h3 : adj (Q.h 3) z
          · exact ⟨3, h3⟩
          · simp [h0, h1, h2, h3] at hne
  · rintro ⟨i, hi⟩
    have hb := (qCol_bit_iff Q z i).2 hi
    intro h0
    rw [h0] at hb
    fin_cases i <;> simp at hb

theorem mem_outlets_iff_qCol (Q : Heads.TypeQ adj) (i : Fin 4) (z : Fin n) :
    z ∈ Q.outlets i ↔ z ∉ (starContextOfTypeQ Q).K ∧ adj (Q.h i) z := by
  simp [Heads.Star4.outlets, Heads.Star4.outsiders, starContextOfTypeQ_K]

structure LRecQ (Q : Heads.TypeQ adj) where
  paths : Finset (List (Fin n))
  card_le : paths.card ≤ 4
  valid : ∀ p ∈ paths, IsExteriorPath adj (starContextOfTypeQ Q).K p ∧
    ∃ i : Fin 4, ∃ x, p.head? = some x ∧ adj (Q.h i) x
  disjoint : (paths : Set (List (Fin n))).Pairwise List.Disjoint

theorem lrecQ_ext {Q : Heads.TypeQ adj} {R₁ R₂ : LRecQ Q} (h : R₁.paths = R₂.paths) : R₁ = R₂ := by
  cases R₁; cases R₂; simp only [LRecQ.mk.injEq]; exact h

def emptyLRecQ (Q : Heads.TypeQ adj) : LRecQ Q where
  paths := ∅
  card_le := by simp
  valid := by simp
  disjoint := by simp

noncomputable instance (Q : Heads.TypeQ adj) : Finite (LRecQ Q) := by
  let S : Set (Finset (List (Fin n))) :=
    { s | ∀ p ∈ s, IsExteriorPath adj (starContextOfTypeQ Q).K p }
  have hS : S.Finite := by
    have hP : { p : List (Fin n) | IsExteriorPath adj (starContextOfTypeQ Q).K p }.Finite :=
      finite_isExteriorPath adj _
    exact (hP.powerset.preimage Finset.coe_injective.injOn).subset fun s hs p hp =>
      hs p (Finset.mem_coe.1 hp)
  have : Finite S := hS.to_subtype
  exact Finite.of_injective
    (fun R : LRecQ Q => (⟨R.paths, fun p hp => (R.valid p hp).1⟩ : S))
    fun _ _ h => lrecQ_ext (congrArg Subtype.val h)

noncomputable instance (Q : Heads.TypeQ adj) : Fintype (LRecQ Q) :=
  Fintype.ofFinite _

noncomputable def tokOfPath (Q : Heads.TypeQ adj) (p : List (Fin n)) : ℕ :=
  if hp : p ≠ [] then
    let a := qCol Q (p.head hp)
    let b := qCol Q (p.getLast hp)
    mkTok a b (decide (p.length = 1))
  else 255

theorem tokOfPath_props (Q : Heads.TypeQ adj) (p : List (Fin n))
    (hp : IsExteriorPath adj (starContextOfTypeQ Q).K p)
    (hh : ∃ i : Fin 4, ∃ x, p.head? = some x ∧ adj (Q.h i) x) :
    let t := tokOfPath Q p
    t < 255 ∧
    tokA t = qCol Q (p.head hp.1) ∧
    tokB t = qCol Q (p.getLast hp.1) ∧
    tokSing t = decide (p.length = 1) := by
  have ha_pos : 1 ≤ qCol Q (p.head hp.1) := by
    obtain ⟨i, x, hpx, hax⟩ := hh
    have hx_eq : p.head hp.1 = x := by
      rw [List.head?_eq_some_head hp.1, Option.some.injEq] at hpx; exact hpx
    have hne0 := (qCol_pos_iff Q (p.head hp.1)).2 ⟨i, hx_eq ▸ hax⟩
    omega
  have ha_lt := qCol_lt_16 Q (p.head hp.1)
  have hb_lt := qCol_lt_16 Q (p.getLast hp.1)
  have hsing_eq : p.length = 1 → p.head hp.1 = p.getLast hp.1 := fun h1 => by
    rcases p with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact absurd rfl hp.1
    · rfl
    · simp at h1
  dsimp only [tokOfPath]
  rw [dif_pos hp.1]
  by_cases hlen : p.length = 1
  · have hd : decide (p.length = 1) = true := decide_eq_true hlen
    have hab : qCol Q (p.head hp.1) = qCol Q (p.getLast hp.1) := congrArg (qCol Q) (hsing_eq hlen)
    unfold mkTok tokA tokB tokSing
    simp only [hd, ↓reduceIte]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [if_neg (by omega)]; omega
    · rw [if_neg (by omega), ← hab]; omega
    · exact decide_eq_true (by omega)
  · have hd : decide (p.length = 1) = false := decide_eq_false hlen
    unfold mkTok tokA tokB tokSing
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [if_pos (by omega)]; omega
    · rw [if_pos (by omega)]; omega
    · exact decide_eq_false (by omega)

noncomputable def rawCodeOfRecordQ (Q : Heads.TypeQ adj) (R : LRecQ Q) : ℕ :=
  let ts := R.paths.toList.map (tokOfPath Q)
  sort4 (ts.getD 0 255) (ts.getD 1 255) (ts.getD 2 255) (ts.getD 3 255)

theorem rawCodeOfRecordQ_lt_and_sorted (Q : Heads.TypeQ adj) (R : LRecQ Q) :
    rawCodeOfRecordQ Q R < 4294967296 ∧ sortedT (rawCodeOfRecordQ Q R) = true := by
  unfold rawCodeOfRecordQ
  set ts := R.paths.toList.map (tokOfPath Q)
  obtain ⟨a', b', c', d', hsort_eq, h01, h12, h23, hperm⟩ :=
    sort4_eq_swap_perm (ts.getD 0 255) (ts.getD 1 255) (ts.getD 2 255) (ts.getD 3 255)
  have hmem_ts : ∀ k, ts.getD k 255 ≤ 255 := by
    intro k
    by_cases hk : k < ts.length
    · have hmem : ts[k] ∈ ts := List.getElem_mem hk
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hpe⟩ := hmem
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, ← hpe]
      exact Nat.le_of_lt (tokOfPath_props Q p (R.valid p (Finset.mem_toList.1 hp)).1
        (R.valid p (Finset.mem_toList.1 hp)).2).1
    · have hle : ts.length ≤ k := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
  have hle255 : ∀ z ∈ [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255], z ≤ 255 := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact hmem_ts _
  have ha' : a' ≤ 255 := hle255 a' (hperm.subset (by simp))
  have hb' : b' ≤ 255 := hle255 b' (hperm.subset (by simp))
  have hc' : c' ≤ 255 := hle255 c' (hperm.subset (by simp))
  have hd' : d' ≤ 255 := hle255 d' (hperm.subset (by simp))
  rw [hsort_eq]
  obtain ⟨s0, s1, s2, s3⟩ := slotAt_pack4 a' b' c' d' (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · unfold pack4
    rw [show (4294967296 : ℕ) = 2 ^ 32 from rfl]
    exact Nat.or_lt_two_pow
      (Nat.or_lt_two_pow
        (Nat.or_lt_two_pow (by omega) (by rw [Nat.shiftLeft_eq]; omega))
        (by rw [Nat.shiftLeft_eq]; omega))
      (by rw [Nat.shiftLeft_eq]; omega)
  · simp [sortedT, s0, s1, s2, s3, h01, h12, h23, hd']

end StarModelQ

end OMA.Reid.Four.DenseQ

namespace OMA.Reid.Four.DenseQ

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid OMA.Reid.Four

open OMA.Reid.Four.DenseQKernel OMA.Reid.Four.DenseQReplay

open OMA.Reid.M2

section StarGainBridgeQ

open scoped Classical

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

theorem perm_of_perm_map {α β : Type*} (f : α → β) :
    ∀ {xs : List β} {ys : List α}, xs.Perm (ys.map f) → ∃ zs : List α, zs.Perm ys ∧ zs.map f = xs := by
  suffices h : ∀ {l₁ l₂ : List β}, l₁.Perm l₂ → ∀ ys : List α, l₁ = ys.map f →
      ∃ zs : List α, zs.Perm ys ∧ zs.map f = l₂ by
    intro xs ys hp
    exact h hp.symm ys rfl
  intro l₁ l₂ hp
  induction hp with
  | nil =>
    intro ys hy
    cases ys with
    | nil => exact ⟨[], .refl _, rfl⟩
    | cons _ _ => simp at hy
  | cons x h ih =>
    intro ys hy
    cases ys with
    | nil => simp at hy
    | cons a as =>
      simp only [List.map_cons, List.cons.injEq] at hy
      rcases hy with ⟨rfl, rfl⟩
      obtain ⟨zs, hzp, hzm⟩ := ih as rfl
      exact ⟨a :: zs, hzp.cons a, by simp [hzm]⟩
  | swap x y l =>
    intro ys hy
    cases ys with
    | nil => simp at hy
    | cons a as =>
      cases as with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hy
        rcases hy with ⟨rfl, rfl, rfl⟩
        exact ⟨b :: a :: bs, .swap a b bs, rfl⟩
  | trans _ _ ih1 ih2 =>
    intro ys hy
    obtain ⟨zs1, h1p, h1m⟩ := ih1 ys hy
    obtain ⟨zs2, h2p, h2m⟩ := ih2 zs1 h1m.symm
    exact ⟨zs2, h2p.trans h1p, h2m⟩

theorem slotAt_pack4_le (a b c d : ℕ) (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    slotAt (pack4 a b c d) 0 = a ∧ slotAt (pack4 a b c d) 1 = b ∧
    slotAt (pack4 a b c d) 2 = c ∧ slotAt (pack4 a b c d) 3 = d :=
  ⟨by simp [DenseQReplay.slotAt_pack4 a b c d ha hb hc hd],
   by simp [DenseQReplay.slotAt_pack4 a b c d ha hb hc hd],
   by simp [DenseQReplay.slotAt_pack4 a b c d ha hb hc hd],
   by simp [DenseQReplay.slotAt_pack4 a b c d ha hb hc hd]⟩

theorem lenT_rawCodeOfRecordQ (Q : Heads.TypeQ adj) (R : LRecQ Q) :
    lenT (rawCodeOfRecordQ Q R) = R.paths.card := by
  let ts := R.paths.toList.map (tokOfPath Q)
  have hts_len : ts.length = R.paths.card := by simp [ts, Finset.length_toList]
  have hts_lt : ∀ t ∈ ts, t < 255 := by
    intro t ht
    rcases List.mem_map.1 ht with ⟨p, hp, rfl⟩
    have hpR : p ∈ R.paths := Finset.mem_toList.1 hp
    exact (tokOfPath_props Q p (R.valid p hpR).1 (R.valid p hpR).2).1
  unfold rawCodeOfRecordQ
  obtain ⟨a', b', c', d', hsort_eq, _, _, _, hperm⟩ := DenseQReplay.sort4_eq_swap_perm
    (ts.getD 0 255) (ts.getD 1 255) (ts.getD 2 255) (ts.getD 3 255)
  rw [hsort_eq]
  have hle255 : ∀ z ∈ [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255], z ≤ 255 := by
    intro z hz
    have hmem : ∀ k, ts.getD k 255 = 255 ∨ ts.getD k 255 ∈ ts := fun k => by
      by_cases hk : k < ts.length
      · right; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      · left; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show ts.length ≤ k by omega)]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rcases hmem 0 with h | h <;> [omega; exact Nat.le_of_lt (hts_lt _ h)]
    · rcases hmem 1 with h | h <;> [omega; exact Nat.le_of_lt (hts_lt _ h)]
    · rcases hmem 2 with h | h <;> [omega; exact Nat.le_of_lt (hts_lt _ h)]
    · rcases hmem 3 with h | h <;> [omega; exact Nat.le_of_lt (hts_lt _ h)]
  have ha' := hle255 a' (hperm.subset List.mem_cons_self)
  have hb' := hle255 b' (hperm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc' := hle255 c' (hperm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hd' := hle255 d' (hperm.subset (by simp))
  have hs := slotAt_pack4_le a' b' c' d' (by omega) (by omega) (by omega) (by omega)
  have hcnt : [a', b', c', d'].countP (· < 255) =
      [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255].countP (· < 255) :=
    hperm.countP_eq _
  have hlen_lt : ts.length ≤ 4 := by rw [hts_len]; exact R.card_le
  have hts_cnt : [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255].countP (· < 255) = ts.length := by
    rcases ts with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, xs⟩⟩⟩⟩⟩
    · simp
    · have h0 := hts_lt x0 (by simp); simp [h0]
    · have h0 := hts_lt x0 (by simp); have h1 := hts_lt x1 (by simp); simp [h0, h1]
    · have h0 := hts_lt x0 (by simp); have h1 := hts_lt x1 (by simp); have h2 := hts_lt x2 (by simp)
      simp [h0, h1, h2]
    · have h0 := hts_lt x0 (by simp); have h1 := hts_lt x1 (by simp)
      have h2 := hts_lt x2 (by simp); have h3 := hts_lt x3 (by simp)
      simp [h0, h1, h2, h3]
    · simp at hlen_lt; omega
  have hlenT_eq : lenT (pack4 a' b' c' d') = [a', b', c', d'].countP (· < 255) := by
    unfold lenT
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
    rcases (by omega : a' < 255 ∨ a' = 255) with h0 | h0 <;>
    rcases (by omega : b' < 255 ∨ b' = 255) with h1 | h1 <;>
    rcases (by omega : c' < 255 ∨ c' = 255) with h2 | h2 <;>
    rcases (by omega : d' < 255 ∨ d' = 255) with h3 | h3 <;>
    simp [h0, h1, h2, h3]
  omega

theorem rawCode_slot_perm (Q : Heads.TypeQ adj) (R : LRecQ Q) :
    ∃ plist : List (List (Fin n)), plist.Perm R.paths.toList ∧ plist.length = R.paths.card ∧
      ∀ i : Fin plist.length, slotAt (rawCodeOfRecordQ Q R) i.1 = tokOfPath Q plist[i] := by
  let w := rawCodeOfRecordQ Q R
  let ts := R.paths.toList.map (tokOfPath Q)
  have hts_len : ts.length = R.paths.card := by simp [ts, Finset.length_toList]
  have hts_lt : ∀ t ∈ ts, t < 255 := by
    intro t ht
    rcases List.mem_map.1 ht with ⟨p, hp, rfl⟩
    have hpR : p ∈ R.paths := Finset.mem_toList.1 hp
    exact (tokOfPath_props Q p (R.valid p hpR).1 (R.valid p hpR).2).1
  have hraw : w = sort4 (ts.getD 0 255) (ts.getD 1 255) (ts.getD 2 255) (ts.getD 3 255) := rfl
  obtain ⟨a', b', c', d', hsort_eq, h01, h12, h23, hperm⟩ := DenseQReplay.sort4_eq_swap_perm
    (ts.getD 0 255) (ts.getD 1 255) (ts.getD 2 255) (ts.getD 3 255)
  have hle255 : ∀ z ∈ [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255], z ≤ 255 := by
    intro z hz
    have hmem : ∀ k, ts.getD k 255 = 255 ∨ ts.getD k 255 ∈ ts := fun k => by
      by_cases hk : k < ts.length
      · right; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      · left; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show ts.length ≤ k by omega)]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rcases hmem 0 with h | h <;> [omega; exact Nat.le_of_lt (hts_lt _ h)]
    · rcases hmem 1 with h | h <;> [omega; exact Nat.le_of_lt (hts_lt _ h)]
    · rcases hmem 2 with h | h <;> [omega; exact Nat.le_of_lt (hts_lt _ h)]
    · rcases hmem 3 with h | h <;> [omega; exact Nat.le_of_lt (hts_lt _ h)]
  have ha' := hle255 a' (hperm.subset List.mem_cons_self)
  have hb' := hle255 b' (hperm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc' := hle255 c' (hperm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hd' := hle255 d' (hperm.subset (by simp))
  have hs := slotAt_pack4_le a' b' c' d' (by omega) (by omega) (by omega) (by omega)
  have hw_eq : w = pack4 a' b' c' d' := hraw.trans hsort_eq
  have hfilt : ([a', b', c', d'].filter (· < 255)).Perm
      ([ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255].filter (· < 255)) :=
    hperm.filter _
  have hlen_lt : ts.length ≤ 4 := by rw [hts_len]; exact R.card_le
  have hrhs_filt : [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255].filter (· < 255) = ts := by
    rcases ts with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, xs⟩⟩⟩⟩⟩
    · simp
    · have h0 := hts_lt x0 (by simp); simp [h0]
    · have h0 := hts_lt x0 (by simp); have h1 := hts_lt x1 (by simp); simp [h0, h1]
    · have h0 := hts_lt x0 (by simp); have h1 := hts_lt x1 (by simp); have h2 := hts_lt x2 (by simp)
      simp [h0, h1, h2]
    · have h0 := hts_lt x0 (by simp); have h1 := hts_lt x1 (by simp)
      have h2 := hts_lt x2 (by simp); have h3 := hts_lt x3 (by simp)
      simp [h0, h1, h2, h3]
    · simp at hlen_lt; omega
  rw [hrhs_filt] at hfilt
  obtain ⟨plist, hplist_perm, hplist_map⟩ := perm_of_perm_map (tokOfPath Q) hfilt
  have hplist_len : plist.length = R.paths.card := by
    rw [hplist_perm.length_eq, Finset.length_toList]
  refine ⟨plist, hplist_perm, hplist_len, fun i => ?_⟩
  have hi_lt : i.1 < ts.length := by omega
  have htake_eq : [a', b', c', d'].filter (· < 255) = [a', b', c', d'].take ts.length := by
    have hfl : ([a', b', c', d'].filter (· < 255)).length = ts.length := hfilt.length_eq
    by_cases ha : a' < 255 <;>
    by_cases hb : b' < 255 <;>
    by_cases hc : c' < 255 <;>
    by_cases hd : d' < 255 <;>
    simp only [List.filter_cons, List.filter_nil, ha, hb, hc, hd, decide_true, decide_false,
      List.length_cons, List.length_nil] at hfl ⊢ <;>
    first | omega | (rw [← hfl]; simp)
  have hget : (plist.map (tokOfPath Q))[i.1]'(by simp [i.2]) = ([a', b', c', d'].take ts.length)[i.1]'(by
      simp [hts_len, R.card_le]; omega) := by
    simp only [hplist_map, htake_eq]
  rw [List.getElem_map] at hget
  change slotAt w i.1 = tokOfPath Q plist[i.1]
  rw [hget, hw_eq, List.getElem_take]
  rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h0 | h1 | h2 | h3
  · simp [h0, hs.1]
  · simp [h1, hs.2.1]
  · simp [h2, hs.2.2.1]
  · simp [h3, hs.2.2.2]

theorem finiteHeadSeqs :
    {l : List (Fin 4) | l ≠ [] ∧ l.Nodup}.Finite := by
  apply (List.finite_length_le (Fin 4) 4).subset
  intro l hl
  simpa using hl.2.length_le_card

noncomputable def allHeadSeqs : List (List (Fin 4)) := finiteHeadSeqs.toFinset.toList

theorem allHeadSeqs_mem_iff (hs : List (Fin 4)) :
    hs ∈ allHeadSeqs ↔ hs ≠ [] ∧ hs.Nodup := by
  simp [allHeadSeqs]

def ValidAssignQ (Q : Heads.TypeQ adj) (R : LRecQ Q) : Type :=
  { σ : R.paths → Fin 4 // Function.Injective σ ∧
    ∀ p : R.paths, adj (Q.h (σ p)) (p.1.head (R.valid p.1 p.2).1.1) }

def stepChainQ (Q : Heads.TypeQ adj) (R : LRecQ Q) (σ : R.paths → Fin 4) :
    List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
    (if h : ∃ p : R.paths, σ p = a then
       ∃ p : R.paths, σ p = a ∧ adj (p.1.getLast (R.valid p.1 p.2).1.1) (Q.h b)
     else adj (Q.h a) (Q.h b)) ∧ stepChainQ Q R σ (b :: rest)

def PosTripleQ (Q : Heads.TypeQ adj) (R : LRecQ Q) : Type :=
  { x : List (Fin 4) × ValidAssignQ Q R //
    x.1 ∈ allHeadSeqs ∧ stepChainQ Q R x.2.1 x.1 ∧
    (∀ p : R.paths, x.2.1 p ∈ x.1) ∧ ∃ p : R.paths, x.1.getLast? = some (x.2.1 p) }

def NegTripleQ (Q : Heads.TypeQ adj) (R : LRecQ Q) : Type :=
  { x : List (Fin 4) × ValidAssignQ Q R //
    x.1 ∈ allHeadSeqs ∧ stepChainQ Q R x.2.1 x.1 ∧
    (∀ p : R.paths, x.2.1 p ∈ x.1) ∧ (∀ p : R.paths, x.1.getLast? ≠ some (x.2.1 p)) ∧
    2 ≤ x.1.length }

noncomputable instance instFintypeValidAssignQ (Q : Heads.TypeQ adj) (R : LRecQ Q) :
    Fintype (ValidAssignQ Q R) := by
  unfold ValidAssignQ
  infer_instance

noncomputable instance instFintypePosTripleQ (Q : Heads.TypeQ adj) (R : LRecQ Q) :
    Fintype (PosTripleQ Q R) :=
  Fintype.ofEquiv
    { p : { hs : List (Fin 4) // hs ∈ allHeadSeqs.toFinset } × ValidAssignQ Q R //
        stepChainQ Q R p.2.1 p.1.1 ∧ (∀ q : R.paths, p.2.1 q ∈ p.1.1) ∧
        ∃ q : R.paths, p.1.1.getLast? = some (p.2.1 q) }
    { toFun := fun p => ⟨⟨p.1.1.1, p.1.2⟩, List.mem_toFinset.1 p.1.1.2, p.2⟩
      invFun := fun t => ⟨⟨⟨t.1.1, List.mem_toFinset.2 t.2.1⟩, t.1.2⟩, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance instFintypeNegTripleQ (Q : Heads.TypeQ adj) (R : LRecQ Q) :
    Fintype (NegTripleQ Q R) :=
  Fintype.ofEquiv
    { p : { hs : List (Fin 4) // hs ∈ allHeadSeqs.toFinset } × ValidAssignQ Q R //
        stepChainQ Q R p.2.1 p.1.1 ∧ (∀ q : R.paths, p.2.1 q ∈ p.1.1) ∧
        (∀ q : R.paths, p.1.1.getLast? ≠ some (p.2.1 q)) ∧ 2 ≤ p.1.1.length }
    { toFun := fun p => ⟨⟨p.1.1.1, p.1.2⟩, List.mem_toFinset.1 p.1.1.2, p.2⟩
      invFun := fun t => ⟨⟨⟨t.1.1, List.mem_toFinset.2 t.2.1⟩, t.1.2⟩, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end StarGainBridgeQ

end OMA.Reid.Four.DenseQ

namespace OMA.Reid.Four.DenseQ

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid OMA.Reid.Four

open OMA.Reid.Four.DenseQKernel OMA.Reid.Four.DenseQReplay

open OMA.Reid.M2

section StarGainBridgeQ

open scoped Classical

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

def PosPathsSet (Q : Heads.TypeQ adj) : Set (List (Fin n)) :=
  { P | ∃ i : Fin 4, ∃ x, x ∉ Q.core ∧ P ∈ pathSet (subAdj adj Q.v) (Q.h i) x }

def NegPathsSet (Q : Heads.TypeQ adj) : Set (List (Fin n)) :=
  { P | ∃ i : Fin 4, ∃ j ≠ i, P ∈ pathSet (subAdj adj Q.v) (Q.h j) (Q.h i) }

theorem posPathsSet_finite (Q : Heads.TypeQ adj) : (PosPathsSet Q).Finite := by
  have hsub : PosPathsSet Q =
      ⋃ (i : Fin 4) (x : { x : Fin n // x ∉ Q.core }), pathSet (subAdj adj Q.v) (Q.h i) x.1 := by
    ext P
    simp [PosPathsSet]
  rw [hsub]
  exact Set.finite_iUnion fun i => Set.finite_iUnion fun x => pathSet_finite _ _ _

theorem negPathsSet_finite (Q : Heads.TypeQ adj) : (NegPathsSet Q).Finite := by
  have hsub : NegPathsSet Q =
      ⋃ (i : Fin 4) (j : { j : Fin 4 // j ≠ i }), pathSet (subAdj adj Q.v) (Q.h j.1) (Q.h i) := by
    ext P
    simp [NegPathsSet]
  rw [hsub]
  exact Set.finite_iUnion fun i => Set.finite_iUnion fun j => pathSet_finite _ _ _

theorem starGain_sum_eq_ncard_diff
    (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (Q : Heads.TypeQ adj) :
    (starGainInt adj Q.v (Q.h 0) + starGainInt adj Q.v (Q.h 1) +
     starGainInt adj Q.v (Q.h 2) + starGainInt adj Q.v (Q.h 3)) =
      ((PosPathsSet Q).ncard : ℤ) - ((NegPathsSet Q).ncard : ℤ) := by
  let S := starContextOfTypeQ Q
  have hf : ∀ i : Fin 4, starGainInt adj Q.v (Q.h i) =
      (∑ x ∈ Finset.univ.filter (fun x => x ∉ Q.core),
        (pathCount (subAdj adj Q.v) (Q.h i) x : ℤ)) -
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (pathCount (subAdj adj Q.v) (Q.h j) (Q.h i) : ℤ)) := fun i =>
    starGainInt_formula_four adj hirr htour S i
  have hsum_eq : (starGainInt adj Q.v (Q.h 0) + starGainInt adj Q.v (Q.h 1) +
      starGainInt adj Q.v (Q.h 2) + starGainInt adj Q.v (Q.h 3)) =
      ∑ i : Fin 4, starGainInt adj Q.v (Q.h i) := by
    simp only [Fin.sum_univ_four]
  rw [hsum_eq]
  simp_rw [hf, Finset.sum_sub_distrib]
  have hpos_ncard : (PosPathsSet Q).ncard =
      ∑ i : Fin 4, ∑ x ∈ Finset.univ.filter (fun x => x ∉ Q.core), pathCount (subAdj adj Q.v) (Q.h i) x := by
    have hU : PosPathsSet Q =
        ⋃ p : Fin 4 × ↥(Finset.univ.filter fun x : Fin n => x ∉ Q.core),
          pathSet (subAdj adj Q.v) (Q.h p.1) p.2.1 := by
      ext P
      simp [PosPathsSet]
    rw [hU, Set.ncard_iUnion_of_finite]
    · simp only [pathCount, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun x => x ∉ Q.core)]
    · intro p; exact pathSet_finite _ _ _
    · intro p q hpq
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      intro P hP₁ hP₂
      apply hpq
      have hh := hP₁.2.2.1.symm.trans hP₂.2.2.1
      have hl := hP₁.2.2.2.symm.trans hP₂.2.2.2
      have hi : p.1 = q.1 := Q.h.injective (Option.some.inj hh)
      have hx : p.2.1 = q.2.1 := Option.some.inj hl
      exact Prod.ext hi (Subtype.ext hx)
  have hneg_ncard : (NegPathsSet Q).ncard =
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), pathCount (subAdj adj Q.v) (Q.h j) (Q.h i) := by
    have hU : NegPathsSet Q =
        ⋃ p : Σ i : Fin 4, ↥(Finset.univ.filter fun j : Fin 4 => j ≠ i),
          pathSet (subAdj adj Q.v) (Q.h p.2.1) (Q.h p.1) := by
      ext P
      simp [NegPathsSet]
    rw [hU, Set.ncard_iUnion_of_finite]
    · simp only [pathCount, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun j => j ≠ i)]
    · intro p; exact pathSet_finite _ _ _
    · intro p q hpq
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      intro P hP₁ hP₂
      apply hpq
      have hh := hP₁.2.2.1.symm.trans hP₂.2.2.1
      have hl := hP₁.2.2.2.symm.trans hP₂.2.2.2
      have hi : p.1 = q.1 := Q.h.injective (Option.some.inj hl)
      have hj : p.2.1 = q.2.1 := Q.h.injective (Option.some.inj hh)
      cases p; cases q; dsimp at hi hj; subst hi; congr 1; exact Subtype.ext hj
  rw [hpos_ncard, hneg_ncard]
  push_cast
  rfl

noncomputable def headIdxQ (Q : Heads.TypeQ adj) (x : Fin n) : Option (Fin 4) :=
  [0, 1, 2, 3].find? fun i => decide (Q.h i = x)

theorem headIdxQ_head (Q : Heads.TypeQ adj) (i : Fin 4) :
    headIdxQ Q (Q.h i) = some i := by
  unfold headIdxQ
  fin_cases i
  · simp [List.find?_cons]
  · simp [List.find?_cons, Q.h.injective.ne (by decide : (0 : Fin 4) ≠ 1)]
  · simp [List.find?_cons, Q.h.injective.ne (by decide : (0 : Fin 4) ≠ 2),
      Q.h.injective.ne (by decide : (1 : Fin 4) ≠ 2)]
  · simp [List.find?_cons, Q.h.injective.ne (by decide : (0 : Fin 4) ≠ 3),
      Q.h.injective.ne (by decide : (1 : Fin 4) ≠ 3),
      Q.h.injective.ne (by decide : (2 : Fin 4) ≠ 3)]

theorem headIdxQ_eq_some_iff (Q : Heads.TypeQ adj) (x : Fin n) (i : Fin 4) :
    headIdxQ Q x = some i ↔ Q.h i = x := by
  constructor
  · intro h
    unfold headIdxQ at h
    have hs := List.find?_some h
    exact of_decide_eq_true hs
  · rintro rfl; exact headIdxQ_head Q i

theorem exists_headIdxQ_of_core (Q : Heads.TypeQ adj) {x : Fin n}
    (hx : x ∈ Q.core) (hnv : x ≠ Q.v) : ∃ i : Fin 4, Q.h i = x := by
  have hx' : x ∈ insert Q.v (Finset.univ.image Q.h) := hx
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx'
  rcases hx' with rfl | ⟨i, rfl⟩
  · exact absurd rfl hnv
  · exact ⟨i, rfl⟩

def splitHeadsAux (F : Finset (Fin 4)) (cur : List (Fin 4)) :
    List (Fin 4) → List (List (Fin 4) × Fin 4) × List (Fin 4)
  | [] => ([], cur.reverse)
  | h :: hs =>
    if h ∈ F then
      let res := splitHeadsAux F [] hs
      (((h :: cur).reverse, h) :: res.1, res.2)
    else
      splitHeadsAux F (h :: cur) hs

theorem splitHeadsAux_flatten (F : Finset (Fin 4)) :
    ∀ (hs cur : List (Fin 4)),
      (splitHeadsAux F cur hs).1.flatMap (·.1) ++ (splitHeadsAux F cur hs).2 = cur.reverse ++ hs
  | [], cur => by simp [splitHeadsAux]
  | h :: hs, cur => by
    simp only [splitHeadsAux]
    split_ifs with hh
    · simp only [List.flatMap_cons, List.append_assoc, List.reverse_cons]
      rw [splitHeadsAux_flatten F hs []]
      simp
    · rw [splitHeadsAux_flatten F hs (h :: cur)]
      simp

theorem splitHeadsAux_snd_eq_filter (F : Finset (Fin 4)) :
    ∀ (hs cur : List (Fin 4)),
      (splitHeadsAux F cur hs).1.map Prod.snd = hs.filter (· ∈ F)
  | [], cur => by simp [splitHeadsAux]
  | h :: hs, cur => by
    simp only [splitHeadsAux, List.filter_cons]
    by_cases hh : h ∈ F
    · simp [hh, splitHeadsAux_snd_eq_filter F hs []]
    · simp [hh, splitHeadsAux_snd_eq_filter F hs (h :: cur)]

theorem splitHeadsAux_props (F : Finset (Fin 4)) :
    ∀ (hs cur : List (Fin 4)), (∀ x ∈ cur, x ∉ F) →
      (∀ p ∈ (splitHeadsAux F cur hs).1, p.1 ≠ [] ∧ p.1.getLast? = some p.2 ∧ p.2 ∈ F ∧
        ∀ x ∈ p.1.dropLast, x ∉ F) ∧
      (∀ x ∈ (splitHeadsAux F cur hs).2, x ∉ F) ∧
      ((splitHeadsAux F cur hs).2 = [] ↔
        (hs = [] ∧ cur = []) ∨ (hs ≠ [] ∧ ∃ a ∈ F, hs.getLast? = some a))
  | [], cur, hcur => by
    simp only [splitHeadsAux, List.not_mem_nil, false_implies, implies_true,
      List.mem_reverse, true_and, List.reverse_eq_nil_iff, ne_eq, not_true_eq_false,
      false_and, or_false]
    exact ⟨fun _ hx => hcur _ hx, trivial⟩
  | h :: hs, cur, hcur => by
    simp only [splitHeadsAux]
    split_ifs with hh
    · obtain ⟨ih1, ih2, ih3⟩ := splitHeadsAux_props F hs [] (fun _ h => by cases h)
      refine ⟨?_, ih2, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · refine ⟨by simp, by simp, hh, fun x hx => ?_⟩
          simp only [List.reverse_cons, List.dropLast_concat] at hx
          exact hcur x (List.mem_reverse.1 hx)
        · exact ih1 p hp'
      · rw [ih3]
        cases hs with
        | nil => simp [hh]
        | cons b bs =>
          simp only [List.cons_ne_nil, false_and, true_and, false_or, ne_eq, not_false_eq_true,
            List.getLast?_cons_cons]
    · obtain ⟨ih1, ih2, ih3⟩ := splitHeadsAux_props F hs (h :: cur) fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hh
        · exact hcur x hx'
      refine ⟨ih1, ih2, ?_⟩
      rw [ih3]
      cases hs with
      | nil => simp [hh]
      | cons b bs => simp [List.getLast?_cons_cons]

theorem toSegs_expandSegs_append_K (K : Finset (Fin n)) :
    ∀ (segs : List (List (Fin n) × List (Fin n))) (tailK : List (Fin n)),
      ValidSegs K segs → (∀ x ∈ tailK, x ∈ K) →
      toSegs K (expandSegs segs ++ tailK) =
        if tailK = [] then segs else segs ++ [(tailK, [])]
  | [], [], _, _ => by simp [expandSegs, toSegs_nil]
  | [], a :: as, _, hK => by
    simp only [expandSegs, List.flatMap_nil, List.nil_append, List.cons_ne_nil, ↓reduceIte]
    have hkb : splitKBlock K (a :: as) = (a :: as, []) := by
      have := splitKBlock_eq_of_append K (a :: as) [] hK (fun _ hm => by cases hm)
      simpa using this
    rw [toSegs]
    simp only [hkb]
    have hob : splitORun K [] = ([], []) := by simp [splitORun]
    simp [hob, toSegs_nil]
  | (κ, τ) :: rest, tailK, hv, hK => by
    have hp := hv (κ, τ) List.mem_cons_self
    have hv_rest : ValidSegs K rest := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    have hrest_head : ∀ z ∈ (expandSegs rest ++ tailK).head?, z ∈ K := by
      intro z hz
      cases rest with
      | nil =>
        simp only [expandSegs, List.flatMap_nil, List.nil_append] at hz
        exact hK z (List.mem_of_head? hz)
      | cons q qs =>
        have hq := hv_rest q List.mem_cons_self
        cases hq1 : q.1 with
        | nil => exact absurd hq1 hq.1
        | cons a as =>
          simp only [expandSegs, List.flatMap_cons, hq1, List.cons_append, List.head?_cons,
            Option.mem_def, Option.some.injEq] at hz
          subst hz
          exact hq.2.1 a (by rw [hq1]; exact List.mem_cons_self)
    have hkb : splitKBlock K (κ ++ τ ++ (expandSegs rest ++ tailK)) =
        (κ, τ ++ (expandSegs rest ++ tailK)) := by
      rw [List.append_assoc]
      exact splitKBlock_eq_of_append K κ (τ ++ (expandSegs rest ++ tailK)) hp.2.1
        (fun z hz => by
          cases hτ : τ with
          | nil => exact absurd hτ hp.2.2.1
          | cons y ys =>
            simp only [hτ, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hz
            subst hz
            exact hp.2.2.2 y (by rw [hτ]; exact List.mem_cons_self))
    have hob : splitORun K (τ ++ (expandSegs rest ++ tailK)) = (τ, expandSegs rest ++ tailK) :=
      splitORun_eq_of_append K τ (expandSegs rest ++ tailK) hp.2.2.2 hrest_head
    have hcons : κ ++ τ ++ (expandSegs rest ++ tailK) ≠ [] := by
      intro h0
      have : κ = [] := by simp_all
      exact hp.1 this
    cases hce : expandSegs ((κ, τ) :: rest) ++ tailK with
    | nil => exact absurd hce (by simpa [expandSegs, List.append_assoc] using hcons)
    | cons u us =>
      have heq_l : u :: us = κ ++ τ ++ (expandSegs rest ++ tailK) := by
        rw [← hce]; simp [expandSegs, List.append_assoc]
      rw [toSegs, heq_l, hkb, hob, toSegs_expandSegs_append_K K rest tailK hv_rest hK]
      split_ifs <;> simp

theorem validSegs_from_posPaths (Q : Heads.TypeQ adj) (P : List (Fin n))
    (hP : P ∈ PosPathsSet Q) :
    let segs := toSegs Q.core P
    ValidSegs Q.core segs ∧ expandSegs segs = P ∧ segs ≠ [] := by
  rcases hP with ⟨i, x, hx, hnd, hch, hh, hl⟩
  have hhead : ∀ z ∈ P.head?, z ∈ Q.core := fun z hz => by
    rw [hh, Option.mem_def, Option.some.injEq] at hz
    subst hz; exact Q.head_mem_core i
  have hlast : ∀ z ∈ P.getLast?, z ∉ Q.core := fun z hz => by
    rw [hl, Option.mem_def, Option.some.injEq] at hz
    subst hz; exact hx
  obtain ⟨hv, hexp⟩ := expandSegs_toSegs_of_ends_out Q.core P hhead hlast
  refine ⟨hv, hexp, ?_⟩
  intro h0
  rw [h0, expandSegs, List.flatMap_nil] at hexp
  subst hexp
  simp at hh

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem stepChainQ_splitHeadsAux (Q : Heads.TypeQ adj) (R : LRecQ Q) (σ : R.paths → Fin 4) :
    ∀ (hs cur : List (Fin 4)),
      let F : Finset (Fin 4) := Finset.univ.image σ
      stepChainQ Q R σ (cur.reverse ++ hs) →
      (∀ x ∈ cur, x ∉ F) →
      cur.reverse.IsChain (fun a b => adj (Q.h a) (Q.h b)) →
      (∀ p ∈ (splitHeadsAux F cur hs).1, p.1.IsChain (fun a b => adj (Q.h a) (Q.h b))) ∧
      (splitHeadsAux F cur hs).2.IsChain (fun a b => adj (Q.h a) (Q.h b)) ∧
      (∀ q ∈ (splitHeadsAux F cur hs).1.zip (splitHeadsAux F cur hs).1.tail,
        ∃ pr : R.paths, σ pr = q.1.2 ∧
          ∃ b, q.2.1.head? = some b ∧ adj (pr.1.getLast (R.valid pr.1 pr.2).1.1) (Q.h b)) ∧
      ((splitHeadsAux F cur hs).2 ≠ [] → ∀ p ∈ (splitHeadsAux F cur hs).1.getLast?,
        ∃ pr : R.paths, σ pr = p.2 ∧
          ∃ b, (splitHeadsAux F cur hs).2.head? = some b ∧
            adj (pr.1.getLast (R.valid pr.1 pr.2).1.1) (Q.h b)) := by
  intro hs
  induction hs with
  | nil =>
    intro cur F hch hcur_notin hcur_ch
    simp only [splitHeadsAux, List.not_mem_nil, false_implies, implies_true, List.zip_nil_left,
      List.getLast?_nil, true_and]
    exact ⟨hcur_ch, fun _ _ hp => by cases hp⟩
  | cons h rest ih =>
    intro cur F hch hcur_notin hcur_ch
    have hch_step : ∀ (l₁ l₂ : List (Fin 4)) (x y : Fin 4),
        stepChainQ Q R σ (l₁ ++ x :: y :: l₂) →
        (if h' : ∃ pr : R.paths, σ pr = x then
          ∃ pr : R.paths, σ pr = x ∧ adj (pr.1.getLast (R.valid pr.1 pr.2).1.1) (Q.h y)
         else adj (Q.h x) (Q.h y)) ∧
        stepChainQ Q R σ (y :: l₂) := by
      intro l₁ l₂ x y hc
      induction l₁ with
      | nil => exact hc
      | cons a as iha =>
        cases as with
        | nil => exact iha hc.2
        | cons b bs => exact iha hc.2
    have hcur_append_ch : cur.reverse.IsChain (fun a b => adj (Q.h a) (Q.h b)) →
        (∀ x ∈ cur, x ∉ F) →
        stepChainQ Q R σ (cur.reverse ++ h :: rest) →
        (h :: cur).reverse.IsChain (fun a b => adj (Q.h a) (Q.h b)) := by
      intro hcc hcn hst
      cases hcr : cur.reverse with
      | nil => simp [List.reverse_eq_nil_iff.1 hcr]
      | cons u us =>
        have hdrop : ∃ a as, cur.reverse = a :: as := ⟨u, us, hcr⟩
        have hlast_cur : ∃ p₀ l₀, cur.reverse = p₀ ++ [l₀] := by
          rcases List.eq_nil_or_concat' cur.reverse with hn | ⟨p₀, l₀, heq⟩
          · rw [hn] at hcr; cases hcr
          · exact ⟨p₀, l₀, heq⟩
        rcases hlast_cur with ⟨p₀, l₀, hl₀⟩
        have hl₀_in : l₀ ∈ cur := by
          rw [← List.mem_reverse, hl₀]; simp
        have hl₀_notin : ¬ ∃ pr : R.paths, σ pr = l₀ := by
          rintro ⟨pr, rfl⟩; exact hcn _ hl₀_in (Finset.mem_image_of_mem _ (Finset.mem_univ pr))
        rw [hl₀, List.append_assoc, List.singleton_append] at hst
        have hstep := (hch_step p₀ rest l₀ h hst).1
        rw [dif_neg hl₀_notin] at hstep
        rw [List.reverse_cons, hl₀]
        exact List.isChain_append.2 ⟨hl₀ ▸ hcc, List.isChain_singleton h, fun a ha b hb => by
          simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at ha
          simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hstep⟩
    simp only [splitHeadsAux]
    split_ifs with hh
    · have hch_rest : stepChainQ Q R σ ([] ++ rest) := by
        cases hcr : cur.reverse with
        | nil =>
          rw [hcr, List.nil_append] at hch
          cases rest with
          | nil => exact trivial
          | cons b bs => exact hch.2
        | cons u us =>
          have hlast_cur : ∃ p₀ l₀, cur.reverse = p₀ ++ [l₀] := by
            rcases List.eq_nil_or_concat' cur.reverse with hn | ⟨p₀, l₀, heq⟩
            · rw [hn] at hcr; cases hcr
            · exact ⟨p₀, l₀, heq⟩
          rcases hlast_cur with ⟨p₀, l₀, hl₀⟩
          rw [hl₀, List.append_assoc, List.singleton_append] at hch
          cases rest with
          | nil => exact trivial
          | cons b bs => exact ((hch_step p₀ (b :: bs) l₀ h hch).2).2
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih [] hch_rest (fun _ hm => by cases hm) (by simp)
      have hcur_h_ch := hcur_append_ch hcur_ch hcur_notin hch
      refine ⟨?_, ih2, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact hcur_h_ch
        · exact ih1 p hp'
      · intro q hq
        cases hres1 : (splitHeadsAux F [] rest).1 with
        | nil => rw [hres1] at hq; simp at hq
        | cons q2 qs2 =>
          rw [hres1] at hq
          rcases List.mem_cons.1 hq with heq | hq'
          · cases heq
            have hfl := splitHeadsAux_flatten F rest []
            rw [hres1, List.reverse_nil, List.nil_append] at hfl
            have hq2_p := (splitHeadsAux_props F rest [] (fun _ hm => by cases hm)).1 q2 (by rw [hres1]; exact List.mem_cons_self)
            obtain ⟨b, l', hb⟩ := List.exists_cons_of_ne_nil hq2_p.1
            have hrest_cons : ∃ rs, rest = b :: rs := by
              have hb_head : ((splitHeadsAux F [] rest).1.flatMap (·.1) ++ (splitHeadsAux F [] rest).2).head? = some b := by
                rw [hres1]; simp [hb]
              rw [hres1, hfl] at hb_head
              cases rest with
              | nil => simp at hb_head
              | cons r0 rs0 => simp at hb_head; subst hb_head; exact ⟨rs0, rfl⟩
            rcases hrest_cons with ⟨rs, rfl⟩
            have hh_ex : ∃ pr : R.paths, σ pr = h := by
              rcases Finset.mem_image.1 hh with ⟨pr, _, rfl⟩; exact ⟨pr, rfl⟩
            have hstep : ∃ pr : R.paths, σ pr = h ∧ adj (pr.1.getLast (R.valid pr.1 pr.2).1.1) (Q.h b) := by
              have := (hch_step cur.reverse rs h b (by simpa [List.append_assoc] using hch)).1
              rwa [dif_pos hh_ex] at this
            rcases hstep with ⟨pr, hpr, hadj⟩
            exact ⟨pr, hpr, b, by rw [hb]; rfl, hadj⟩
          · have hq'' : q ∈ (splitHeadsAux F [] rest).1.zip (splitHeadsAux F [] rest).1.tail := by
              rw [hres1]; exact hq'
            exact ih3 q hq''
      · intro hne p hp
        cases hres1 : (splitHeadsAux F [] rest).1 with
        | nil =>
          rw [hres1] at hp
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hp
          subst hp
          have hfl := splitHeadsAux_flatten F rest []
          rw [hres1, List.flatMap_nil, List.nil_append] at hfl
          rw [hfl] at hne ⊢
          obtain ⟨b, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
          have hh_ex : ∃ pr : R.paths, σ pr = h := by
            rcases Finset.mem_image.1 hh with ⟨pr, _, rfl⟩; exact ⟨pr, rfl⟩
          have hstep := (hch_step cur.reverse rs h b (by simpa [List.append_assoc] using hch)).1
          rw [dif_pos hh_ex] at hstep
          rcases hstep with ⟨pr, hpr, hadj⟩
          exact ⟨pr, hpr, b, rfl, hadj⟩
        | cons q2 qs2 =>
          rw [hres1] at hp
          have hp' : p ∈ (splitHeadsAux F [] rest).1.getLast? := by
            rw [hres1]; simpa [List.getLast?_cons_cons] using hp
          exact ih4 hne p hp'
    · have hcur_h_ch := hcur_append_ch hcur_ch hcur_notin hch
      have hcur_notin' : ∀ x ∈ h :: cur, x ∉ F := fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hh
        · exact hcur_notin x hx'
      have hch' : stepChainQ Q R σ ((h :: cur).reverse ++ rest) := by
        simpa [List.reverse_cons, List.append_assoc] using hch
      exact ih (h :: cur) hch' hcur_notin' hcur_h_ch

theorem stepChainQ_of_split (Q : Heads.TypeQ adj) (R : LRecQ Q) (σ : R.paths → Fin 4)
    (hs : List (Fin 4)) :
    let F : Finset (Fin 4) := Finset.univ.image σ
    let res := splitHeadsAux F [] hs
    (∀ p ∈ res.1, p.1.IsChain (fun a b => adj (Q.h a) (Q.h b))) →
    res.2.IsChain (fun a b => adj (Q.h a) (Q.h b)) →
    (∀ q ∈ res.1.zip res.1.tail,
      ∃ pr : R.paths, σ pr = q.1.2 ∧
        ∃ b, q.2.1.head? = some b ∧ adj (pr.1.getLast (R.valid pr.1 pr.2).1.1) (Q.h b)) →
    (res.2 ≠ [] → ∀ p ∈ res.1.getLast?,
      ∃ pr : R.paths, σ pr = p.2 ∧
        ∃ b, res.2.head? = some b ∧ adj (pr.1.getLast (R.valid pr.1 pr.2).1.1) (Q.h b)) →
    stepChainQ Q R σ hs := by
  intro F res hseg htail houter hjtail
  have hfl : res.1.flatMap (·.1) ++ res.2 = hs := by
    simpa using splitHeadsAux_flatten F hs []
  have hprops := splitHeadsAux_props F hs [] (fun _ hm => by cases hm)
  rw [← hfl]
  have hjoin : ∀ (segs : List (List (Fin 4) × Fin 4)) (tail : List (Fin 4)),
      (∀ p ∈ segs, p.1 ≠ [] ∧ p.1.getLast? = some p.2 ∧ p.2 ∈ F ∧ ∀ x ∈ p.1.dropLast, x ∉ F) →
      (∀ x ∈ tail, x ∉ F) →
      (∀ p ∈ segs, p.1.IsChain (fun a b => adj (Q.h a) (Q.h b))) →
      tail.IsChain (fun a b => adj (Q.h a) (Q.h b)) →
      (∀ q ∈ segs.zip segs.tail,
        ∃ pr : R.paths, σ pr = q.1.2 ∧
          ∃ b, q.2.1.head? = some b ∧ adj (pr.1.getLast (R.valid pr.1 pr.2).1.1) (Q.h b)) →
      (tail ≠ [] → ∀ p ∈ segs.getLast?,
        ∃ pr : R.paths, σ pr = p.2 ∧
          ∃ b, tail.head? = some b ∧ adj (pr.1.getLast (R.valid pr.1 pr.2).1.1) (Q.h b)) →
      stepChainQ Q R σ (segs.flatMap (·.1) ++ tail) := by
    intro segs tail hsp htn hsc htc hso hst
    have hcore_step : ∀ (κ : List (Fin 4)) (rest : List (Fin 4)),
        (∀ x ∈ κ.dropLast, x ∉ F) →
        κ.IsChain (fun a b => adj (Q.h a) (Q.h b)) →
        (match κ.getLast?, rest.head? with
         | some a, some b =>
           if _ : ∃ pr : R.paths, σ pr = a then
             ∃ pr : R.paths, σ pr = a ∧ adj (pr.1.getLast (R.valid pr.1 pr.2).1.1) (Q.h b)
           else adj (Q.h a) (Q.h b)
         | _, _ => True) →
        stepChainQ Q R σ rest →
        stepChainQ Q R σ (κ ++ rest) := by
      intro κ rest hdrop hkch hlink hrc
      induction κ with
      | nil => simpa using hrc
      | cons a as ihκ =>
        cases as with
        | nil =>
          simp only [List.singleton_append]
          cases rest with
          | nil => exact trivial
          | cons b bs =>
            simp only [List.getLast?_singleton, List.head?_cons] at hlink
            exact ⟨hlink, hrc⟩
        | cons c cs =>
          have hna : ¬ ∃ pr : R.paths, σ pr = a := by
            rintro ⟨pr, rfl⟩
            exact hdrop (σ pr) (by simp) (Finset.mem_image_of_mem _ (Finset.mem_univ pr))
          have hadj_ac : adj (Q.h a) (Q.h c) := (List.isChain_cons_cons.1 hkch).1
          have ih := ihκ (fun x hx => hdrop x (by simp [hx])) hkch.of_cons (by
            simpa [List.getLast?_cons_cons] using hlink)
          rw [List.cons_append, List.cons_append]
          unfold stepChainQ
          refine ⟨?_, ih⟩
          rw [dif_neg hna]
          exact hadj_ac
    induction segs with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append]
      simpa using hcore_step tail [] (fun x hx => htn x ((List.dropLast_sublist tail).subset hx)) htc
        (by cases tail.getLast? <;> trivial) trivial
    | cons p ps ihs =>
      have hp := hsp p List.mem_cons_self
      have ih_ps := ihs (fun q hq => hsp q (List.mem_cons_of_mem _ hq))
        (fun q hq => hsc q (List.mem_cons_of_mem _ hq))
        (fun q hq => hso q (by cases ps with | nil => simp at hq | cons r rs => exact List.mem_cons_of_mem _ hq))
        (fun hne q hq => by
          apply hst hne q
          cases ps with
          | nil => simp at hq
          | cons r rs => simpa [List.getLast?_cons_cons] using hq)
      simp only [List.flatMap_cons, List.append_assoc]
      refine hcore_step p.1 (ps.flatMap (·.1) ++ tail) hp.2.2.2 (hsc p List.mem_cons_self) ?_ ih_ps
      rw [hp.2.1]
      cases ps with
      | nil =>
        simp only [List.flatMap_nil, List.nil_append]
        cases htl : tail with
        | nil => trivial
        | cons b bs =>
          have hne_t : tail ≠ [] := by rw [htl]; simp
          obtain ⟨pr, hpr, b', hb', hadj⟩ := hst hne_t p (by simp)
          rw [htl] at hb'; simp at hb'; subst hb'
          rw [List.head?_cons]
          exact Eq.mpr (dif_pos (⟨pr, hpr⟩ : ∃ pr : R.paths, σ pr = p.2)) ⟨pr, hpr, hadj⟩
      | cons q qs =>
        have hq := hsp q (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨b, restq, hqb⟩ := List.exists_cons_of_ne_nil hq.1
        have hhead_exp : ((q :: qs).flatMap (·.1) ++ tail).head? = some b := by
          simp [hqb]
        rw [hhead_exp]
        obtain ⟨pr, hpr, b', hb', hadj⟩ := hso (p, q) (by simp)
        rw [hqb] at hb'; simp at hb'; subst hb'
        exact Eq.mpr (dif_pos (⟨pr, hpr⟩ : ∃ pr : R.paths, σ pr = p.2)) ⟨pr, hpr, hadj⟩
  exact hjoin res.1 res.2 hprops.1 hprops.2.1 hseg htail houter hjtail

theorem mem_of_mem_dropLast {α : Type} {l : List α} {x : α} (hx : x ∈ l.dropLast) : x ∈ l :=
  (List.dropLast_sublist l).subset hx

theorem isChain_map {α β : Type} {r : β → β → Prop} (f : α → β) :
    ∀ {l : List α}, l.IsChain (fun a b => r (f a) (f b)) → (l.map f).IsChain r
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h =>
    List.isChain_cons_cons.2 ⟨(List.isChain_cons_cons.1 h).1, isChain_map f (List.isChain_cons_cons.1 h).2⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
noncomputable def wordOfTriple (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (hs : List (Fin 4)) (σ : ValidAssignQ Q R)
    (hs_mem : hs ∈ allHeadSeqs) (hchain : stepChainQ Q R σ.1 hs)
    (hall : ∀ p : R.paths, σ.1 p ∈ hs) :
    LinearWord adj (starContextOfTypeQ Q) ⟨R.paths, R.card_le, fun p hp => (R.valid p hp).1, R.disjoint⟩ :=
  let F : Finset (Fin 4) := Finset.univ.image σ.1
  let res := splitHeadsAux F [] hs
  let hσ_ex : ∀ a ∈ F, ∃ p : R.paths, σ.1 p = a := fun a ha => by
    rcases Finset.mem_image.1 ha with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
  let pathOf (a : Fin 4) (ha : a ∈ F) : List (Fin n) := (Classical.choose (hσ_ex a ha)).1
  let hpathOf_mem : ∀ a ha, pathOf a ha ∈ R.paths := fun a ha => (Classical.choose (hσ_ex a ha)).2
  let hpathOf_σ : ∀ a ha, σ.1 (Classical.choose (hσ_ex a ha)) = a := fun a ha =>
    Classical.choose_spec (hσ_ex a ha)
  let hres_p := splitHeadsAux_props F hs [] (fun _ h => by cases h)
  let hres_fl : res.1.flatMap (·.1) ++ res.2 = hs := by simpa using splitHeadsAux_flatten F hs []
  let hres_snd : res.1.map Prod.snd = hs.filter (· ∈ F) := splitHeadsAux_snd_eq_filter F hs []
  let hch_split := stepChainQ_splitHeadsAux Q R σ.1 hs [] hchain (fun _ h => by cases h) (by simp)
  let segs : List (List (Fin n) × List (Fin n)) :=
    res.1.attach.map fun ⟨(κ, a), hmem⟩ =>
      have haF : a ∈ F := (hres_p.1 (κ, a) hmem).2.2.1
      (κ.map Q.h, pathOf a haF)
  let tailCore : List (Fin n) := res.2.map Q.h
  { segs := segs
    tailCore := tailCore
    nonempty_word := by
      have hne := (allHeadSeqs_mem_iff hs).1 hs_mem |>.1
      by_contra h0
      push_neg at h0
      have h1 : res.1 = [] := by
        cases h : res.1 <;> simp_all [segs]
      have h2 : res.2 = [] := by
        cases h : res.2 <;> simp_all [tailCore]
      rw [h1, h2] at hres_fl
      simp at hres_fl
      exact hne hres_fl
    tokens_nodup := by
      have hhs_nd := (allHeadSeqs_mem_iff hs).1 hs_mem |>.2
      have hsnd_nd : (res.1.map Prod.snd).Nodup := by rw [hres_snd]; exact List.Nodup.filter _ hhs_nd
      have hmap_eq : segs.map Prod.snd =
          res.1.attach.map (fun ⟨(_, a), hmem⟩ => pathOf a ((hres_p.1 _ hmem).2.2.1)) := by
        simp [segs, List.map_map]
      rw [hmap_eq]
      have hinj_attach : ∀ x ∈ res.1.attach, ∀ y ∈ res.1.attach,
          pathOf x.1.2 ((hres_p.1 x.1 x.2).2.2.1) = pathOf y.1.2 ((hres_p.1 y.1 y.2).2.2.1) →
          x.1.2 = y.1.2 := by
        intro ⟨(κ₁, a₁), h1⟩ _ ⟨(κ₂, a₂), h2⟩ _ hpeq
        dsimp only
        have hc1 := hpathOf_σ a₁ ((hres_p.1 _ h1).2.2.1)
        have hc2 := hpathOf_σ a₂ ((hres_p.1 _ h2).2.2.1)
        rw [← hc1, ← hc2]
        exact congrArg σ.1 (Subtype.ext hpeq)
      rw [List.nodup_iff_injective_getElem] at hsnd_nd ⊢
      intro i j hij
      have hi : i.1 < res.1.length := by simpa using i.2
      have hj : j.1 < res.1.length := by simpa using j.2
      have hget_i : (res.1.attach[i.1]'(by simpa using hi)).1 = res.1[i.1]'hi := by simp
      have hget_j : (res.1.attach[j.1]'(by simpa using hj)).1 = res.1[j.1]'hj := by simp
      simp only [List.getElem_map] at hij
      have ha_eq : (res.1[i.1]'hi).2 = (res.1[j.1]'hj).2 := by
        have hx := hinj_attach (res.1.attach[i.1]'(by simpa using hi)) (List.getElem_mem _)
          (res.1.attach[j.1]'(by simpa using hj)) (List.getElem_mem _) hij
        simpa [hget_i, hget_j] using hx
      have hfij : (⟨i.1, by simpa using hi⟩ : Fin (res.1.map Prod.snd).length) =
          ⟨j.1, by simpa using hj⟩ := hsnd_nd (by simpa using ha_eq)
      exact Fin.ext (congrArg (Fin.val : Fin (res.1.map Prod.snd).length → ℕ) hfij)
    tokens_eq := by
      ext τ
      simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases List.mem_map.1 hp with ⟨⟨⟨κ, a⟩, hmem⟩, _, rfl⟩
        exact hpathOf_mem a ((hres_p.1 (κ, a) hmem).2.2.1)
      · intro hτ
        have haF : σ.1 ⟨τ, hτ⟩ ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ (⟨τ, hτ⟩ : R.paths))
        have ha_mem : σ.1 ⟨τ, hτ⟩ ∈ res.1.map Prod.snd := by
          rw [hres_snd, List.mem_filter]; exact ⟨hall ⟨τ, hτ⟩, decide_eq_true haF⟩
        obtain ⟨⟨κ, a⟩, hmem, hσa⟩ := List.mem_map.1 ha_mem
        refine ⟨(κ.map Q.h, pathOf a ((hres_p.1 (κ, a) hmem).2.2.1)), ?_, ?_⟩
        · change (κ.map Q.h, pathOf a ((hres_p.1 (κ, a) hmem).2.2.1)) ∈ segs
          exact List.mem_map.2 ⟨⟨(κ, a), hmem⟩, List.mem_attach _ _, rfl⟩
        · have hch_mem : Classical.choose (hσ_ex a ((hres_p.1 (κ, a) hmem).2.2.1)) = ⟨τ, hτ⟩ :=
            σ.2.1 ((hpathOf_σ a ((hres_p.1 (κ, a) hmem).2.2.1)).trans hσa)
          exact congrArg Subtype.val hch_mem
    core_heads := by
      intro κ hκ
      have hhs_nd := (allHeadSeqs_mem_iff hs).1 hs_mem |>.2
      have hnd_flat : (res.2 :: res.1.map Prod.fst).flatten.Nodup := by
        have hperm : (res.2 :: res.1.map Prod.fst).flatten.Perm hs := by
          rw [← hres_fl, List.flatten_cons]
          exact List.perm_append_comm.trans (by
            have : (res.1.map Prod.fst).flatten = res.1.flatMap (·.1) := by
              induction res.1 with
              | nil => rfl
              | cons _ _ ih => simp [ih]
            rw [this])
        exact hperm.nodup_iff.2 hhs_nd
      rcases List.mem_cons.1 hκ with rfl | hκ'
      · refine ⟨fun x hx => ?_, List.Nodup.map Q.h.injective ?_, ?_⟩
        · rcases List.mem_map.1 hx with ⟨a, _, rfl⟩
          exact ⟨Q.head_mem_core a, Q.hv a⟩
        · exact (List.nodup_flatten.1 hnd_flat).1 res.2 List.mem_cons_self
        · exact isChain_map Q.h hch_split.2.1
      · rcases List.mem_map.1 hκ' with ⟨q, hq, rfl⟩
        rcases List.mem_map.1 hq with ⟨⟨⟨k, a⟩, hmem⟩, _, rfl⟩
        refine ⟨fun x hx => ?_, List.Nodup.map Q.h.injective ?_, ?_⟩
        · rcases List.mem_map.1 hx with ⟨u, _, rfl⟩
          exact ⟨Q.head_mem_core u, Q.hv u⟩
        · exact (List.nodup_flatten.1 hnd_flat).1 k
            (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(k, a), hmem, rfl⟩))
        · exact isChain_map Q.h (hch_split.1 (k, a) hmem)
    segs_core_ne := by
      intro q hq
      rcases List.mem_map.1 hq with ⟨⟨⟨k, a⟩, hmem⟩, _, rfl⟩
      simp [(hres_p.1 (k, a) hmem).1]
    core_disjoint := by
      have hhs_nd := (allHeadSeqs_mem_iff hs).1 hs_mem |>.2
      have hperm : (res.2 :: res.1.map Prod.fst).flatten.Perm hs := by
        rw [← hres_fl, List.flatten_cons]
        exact List.perm_append_comm.trans (by
          have : (res.1.map Prod.fst).flatten = res.1.flatMap (·.1) := by
            induction res.1 with
            | nil => rfl
            | cons _ _ ih => simp [ih]
          rw [this])
      have hpw : (res.2 :: res.1.map Prod.fst).Pairwise List.Disjoint :=
        (List.nodup_flatten.1 (hperm.nodup_iff.2 hhs_nd)).2
      have hmap_eq : tailCore :: segs.map Prod.fst =
          (res.2 :: res.1.map Prod.fst).map (List.map Q.h) := by
        simp only [tailCore, segs, List.map_cons, List.map_map]
        congr 1
        exact map_attach_eq_map res.1 _ (fun x => List.map Q.h x.1) (fun ⟨_, _⟩ _ => rfl)
      rw [hmap_eq, List.pairwise_map]
      exact hpw.imp fun hdisj x hx hy => by
        rcases List.mem_map.1 hx with ⟨a, ha, rfl⟩
        rcases List.mem_map.1 hy with ⟨b, hb, heq⟩
        exact hdisj ha (Q.h.injective heq ▸ hb)
    join_inner := by
      intro q hq
      rcases List.mem_map.1 hq with ⟨⟨⟨k, a⟩, hmem⟩, _, rfl⟩
      have hk_ch : (k.map Q.h).IsChain adj := isChain_map Q.h (hch_split.1 (k, a) hmem)
      have haF : a ∈ F := (hres_p.1 (k, a) hmem).2.2.1
      have hτ_mem := hpathOf_mem a haF
      have hτ_ch : (pathOf a haF).IsChain adj := (R.valid _ hτ_mem).1.2.2.1
      refine List.isChain_append.2 ⟨hk_ch, hτ_ch, fun x hx y hy => ?_⟩
      have hlast_k : (k.map Q.h).getLast? = some (Q.h a) := by
        rw [List.getLast?_map, (hres_p.1 (k, a) hmem).2.1]; rfl
      rw [hlast_k, Option.mem_def, Option.some.injEq] at hx
      subst hx
      have hne_τ := (R.valid _ hτ_mem).1.1
      rw [List.head?_eq_some_head hne_τ, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have hadj := σ.2.2 (Classical.choose (hσ_ex a haF))
      rwa [hpathOf_σ a haF] at hadj
    join_outer := by
      intro p hp
      have hzip_map : ∀ {α β : Type} (l : List α) (f : α → β),
          (l.map f).zip (l.map f).tail = (l.zip l.tail).map fun q => (f q.1, f q.2) := by
        intro α β l f; induction l with
        | nil => rfl
        | cons x xs ih =>
          cases xs with
          | nil => rfl
          | cons y ys =>
            simpa only [List.map_cons, List.tail_cons, List.zip_cons_cons] using
              congrArg (List.cons (f x, f y)) ih
      change p ∈ (res.1.attach.map (fun ⟨(κ, a), hmem⟩ =>
          (κ.map Q.h, pathOf a ((hres_p.1 (κ, a) hmem).2.2.1)))).zip
          (res.1.attach.map (fun ⟨(κ, a), hmem⟩ =>
          (κ.map Q.h, pathOf a ((hres_p.1 (κ, a) hmem).2.2.1)))).tail at hp
      rw [hzip_map] at hp
      rcases List.mem_map.1 hp with ⟨⟨⟨⟨k₁, a₁⟩, hm1⟩, ⟨⟨k₂, a₂⟩, hm2⟩⟩, hzm, rfl⟩
      dsimp only
      have hzm' : ((k₁, a₁), (k₂, a₂)) ∈ res.1.zip res.1.tail := by
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hzm
        simp only [List.length_zip, List.length_attach, List.length_tail] at hidx
        have hi1 : idx < res.1.length := by omega
        have hi2 : idx + 1 < res.1.length := by omega
        have hget1 := congrArg Prod.fst hget
        have hget2 := congrArg Prod.snd hget
        simp only [List.getElem_zip, List.getElem_attach, List.getElem_tail] at hget1 hget2
        have hp1 : (k₁, a₁) = res.1[idx]'hi1 := congrArg Subtype.val hget1 |>.symm
        have hp2 : (k₂, a₂) = res.1[idx + 1]'hi2 := congrArg Subtype.val hget2 |>.symm
        have hidx_z : idx < (res.1.zip res.1.tail).length := by
          simp only [List.length_zip, List.length_tail]; omega
        rw [hp1, hp2]
        have hmem_z := List.getElem_mem hidx_z
        simpa [List.getElem_zip, List.getElem_tail] using hmem_z
      obtain ⟨pr, hpr, b, hb, hadj⟩ := hch_split.2.2.1 ((k₁, a₁), (k₂, a₂)) hzm'
      dsimp only at hpr hb
      have ha1F : a₁ ∈ F := (hres_p.1 (k₁, a₁) hm1).2.2.1
      have hpr_eq : Classical.choose (hσ_ex a₁ ha1F) = pr :=
        σ.2.1 ((hpathOf_σ a₁ ha1F).trans hpr.symm)
      have hp1 := hpathOf_mem a₁ ha1F
      have hτ_ch : (pathOf a₁ ha1F).IsChain adj := (R.valid _ hp1).1.2.2.1
      have hk2_ch : (k₂.map Q.h).IsChain adj := isChain_map Q.h (hch_split.1 (k₂, a₂) hm2)
      refine List.isChain_append.2 ⟨hτ_ch, hk2_ch, fun x hx y hy => ?_⟩
      have hne_τ := (R.valid _ hp1).1.1
      rw [List.getLast?_eq_some_getLast hne_τ, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rw [List.head?_map, hb] at hy
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy
      subst hy
      convert hadj using 2
      simp [pathOf, hpr_eq]
    join_tail := by
      intro htail_ne p hp
      have hres2_ne : res.2 ≠ [] := fun h0 => htail_ne (by simp [tailCore, h0])
      have hsegs_eq : segs = res.1.attach.map (fun ⟨(κ, a), hmem⟩ =>
          (κ.map Q.h, pathOf a ((hres_p.1 (κ, a) hmem).2.2.1))) := rfl
      rw [hsegs_eq, List.getLast?_map] at hp
      cases hg : res.1.attach.getLast? with
      | none => rw [hg] at hp; cases hp
      | some q =>
        rw [hg] at hp; simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hp
        subst hp
        rcases q with ⟨⟨k, a⟩, hmem⟩
        have hg_res : res.1.getLast? = some (k, a) := by
          have := congrArg (Option.map Subtype.val) hg
          rw [← List.getLast?_map] at this
          simpa using this
        obtain ⟨pr, hpr, b, hb, hadj⟩ := hch_split.2.2.2 hres2_ne (k, a) hg_res
        have haF : a ∈ F := (hres_p.1 (k, a) hmem).2.2.1
        have hpr_eq : Classical.choose (hσ_ex a haF) = pr :=
          σ.2.1 ((hpathOf_σ a haF).trans hpr.symm)
        have hp1 := hpathOf_mem a haF
        have hτ_ch : (pathOf a haF).IsChain adj := (R.valid _ hp1).1.2.2.1
        have htc_ch : tailCore.IsChain adj := isChain_map Q.h hch_split.2.1
        refine List.isChain_append.2 ⟨hτ_ch, htc_ch, fun x hx y hy => ?_⟩
        have hne_τ := (R.valid _ hp1).1.1
        rw [List.getLast?_eq_some_getLast hne_τ, Option.mem_def, Option.some.injEq] at hx
        subst hx
        rw [List.head?_map, hb] at hy
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy
        subst hy
        convert hadj using 2
        simp [pathOf, hpr_eq] }

theorem wordOfTriple_expand_eq (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (hs : List (Fin 4)) (σ : ValidAssignQ Q R)
    (hs_mem : hs ∈ allHeadSeqs) (hchain : stepChainQ Q R σ.1 hs)
    (hall : ∀ p : R.paths, σ.1 p ∈ hs) :
    let w := wordOfTriple Q R hs σ hs_mem hchain hall
    w.segs.flatMap (fun p => p.1) ++ w.tailCore = hs.map Q.h := by
  intro w
  let F : Finset (Fin 4) := Finset.univ.image σ.1
  let res := splitHeadsAux F [] hs
  have hres_fl : res.1.flatMap (·.1) ++ res.2 = hs := by
    simpa using splitHeadsAux_flatten F hs []
  have hsegs_fl : w.segs.flatMap (fun p => p.1) = (res.1.flatMap (·.1)).map Q.h := by
    change (res.1.attach.map (fun q => (List.map Q.h q.1.1, _))).flatMap Prod.fst = _
    rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
    exact congrArg List.flatten (map_attach_eq_map res.1 _ (fun q => List.map Q.h q.1) (fun ⟨_, _⟩ _ => rfl))
  rw [hsegs_fl]
  change (res.1.flatMap (·.1)).map Q.h ++ res.2.map Q.h = hs.map Q.h
  rw [← List.map_append, hres_fl]

theorem splitHeadsAux_eq_of_segs (F : Finset (Fin 4)) :
    ∀ (segs : List (List (Fin 4) × Fin 4)) (tail cur : List (Fin 4)),
      (∀ p ∈ segs, p.1 ≠ [] ∧ p.1.getLast? = some p.2 ∧ p.2 ∈ F ∧
        ∀ x ∈ p.1.dropLast, x ∉ F) →
      (∀ x ∈ tail, x ∉ F) →
      splitHeadsAux F cur (segs.flatMap (·.1) ++ tail) =
        (match segs with
         | [] => ([], cur.reverse ++ tail)
         | (k, a) :: rest => (((cur.reverse ++ k), a) :: rest, tail)) := by
  intro segs
  induction segs with
  | nil =>
    intro tail cur _ htail
    simp only [List.flatMap_nil, List.nil_append]
    induction tail generalizing cur with
    | nil => simp [splitHeadsAux]
    | cons y ys iht =>
      have hy : y ∉ F := htail y List.mem_cons_self
      simp only [splitHeadsAux, hy, ↓reduceIte, iht (y :: cur) (fun z hz => htail z (List.mem_cons_of_mem _ hz)),
        List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons p ps ihs =>
    intro tail cur hsegs htail
    rcases p with ⟨k, a⟩
    have hp := hsegs (k, a) List.mem_cons_self
    have hps : ∀ q ∈ ps, q.1 ≠ [] ∧ q.1.getLast? = some q.2 ∧ q.2 ∈ F ∧ ∀ x ∈ q.1.dropLast, x ∉ F :=
      fun q hq => hsegs q (List.mem_cons_of_mem _ hq)
    have hk_eq : k = k.dropLast ++ [a] := by
      have hlast : k.getLast hp.1 = a := by
        have hpl := hp.2.1
        rw [List.getLast?_eq_some_getLast hp.1, Option.some.injEq] at hpl
        exact hpl
      rw [← hlast]
      exact (List.dropLast_concat_getLast hp.1).symm
    have hwalk_drop : ∀ (d : List (Fin 4)) (c : List (Fin 4)) (rest : List (Fin 4)),
        (∀ x ∈ d, x ∉ F) →
        splitHeadsAux F c (d ++ a :: rest) =
          let res := splitHeadsAux F [] rest
          ((((c.reverse ++ d ++ [a]).reverse).reverse, a) :: res.1, res.2) := by
      intro d
      induction d with
      | nil =>
        intro c rest _
        simp [splitHeadsAux, hp.2.2.1]
      | cons x xs ihd =>
        intro c rest hd
        have hx : x ∉ F := hd x List.mem_cons_self
        simp only [List.cons_append, splitHeadsAux, hx, ↓reduceIte]
        rw [ihd (x :: c) rest (fun z hz => hd z (List.mem_cons_of_mem _ hz))]
        simp [List.reverse_cons, List.append_assoc]
    simp only [List.flatMap_cons, List.append_assoc]
    rw [hk_eq, List.append_assoc, List.singleton_append]
    rw [hwalk_drop k.dropLast cur (ps.flatMap (·.1) ++ tail) hp.2.2.2]
    have hrest := ihs tail [] hps htail
    cases ps with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.reverse_reverse, List.append_assoc] at hrest ⊢
      rw [hrest]
      simp [← hk_eq]
    | cons q qs =>
      simp only [List.reverse_reverse, List.append_assoc] at hrest ⊢
      rw [hrest]
      simp [← hk_eq]

theorem isChain_of_append_sublist {α : Type*} {r : α → α → Prop} :
    ∀ (l₁ l₂ : List α), (l₁ ++ l₂).IsChain r → l₁.IsChain r ∧ l₂.IsChain r := by
  intro l₁ l₂ h
  have := List.isChain_append.1 h
  exact ⟨this.1, this.2.1⟩

noncomputable def headIdxValQ (Q : Heads.TypeQ adj) (x : Fin n) : Fin 4 :=
  (headIdxQ Q x).getD 0

theorem headIdxValQ_spec (Q : Heads.TypeQ adj) {x : Fin n} (hx : x ∈ Q.core) (hnv : x ≠ Q.v) :
    Q.h (headIdxValQ Q x) = x := by
  obtain ⟨i, hi⟩ := exists_headIdxQ_of_core Q hx hnv
  have h1 : headIdxQ Q x = some i := (headIdxQ_eq_some_iff Q x i).2 hi
  simp [headIdxValQ, h1, hi]

end StarGainBridgeQ

end OMA.Reid.Four.DenseQ

namespace OMA.Reid.Four.DenseQ

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid OMA.Reid.Four

open OMA.Reid.Four.DenseQKernel OMA.Reid.Four.DenseQReplay

open OMA.Reid.M2

section StarGainBridgeQ

open scoped Classical

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

private theorem getLast_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.getLast h₁ = l₂.getLast h₂ := by
  subst h; rfl

private theorem getElem_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

private theorem sublist_flatMap_fst_expandSegs (segs : List (List (Fin n) × List (Fin n))) :
    (segs.flatMap Prod.fst).Sublist (expandSegs segs) := by
  induction segs with
  | nil => exact .slnil
  | cons p ps ih => simpa [expandSegs] using ((List.Sublist.refl p.1).append (List.nil_sublist p.2)).append ih

private theorem flatten_map_fst_perm_flatMap (segs : List (List (Fin n) × List (Fin n))) :
    (segs.map Prod.fst).flatten.Perm (segs.flatMap Prod.fst) := by
  rw [List.flatMap_def]

private theorem dropLast_map_eq {α β : Type} (f : α → β) (l : List α) :
    (l.map f).dropLast = l.dropLast.map f := by
  induction l with
  | nil => rfl
  | cons a as iha => cases as with | nil => rfl | cons b bs => simp [List.dropLast]

private theorem map_eq_self_of_forall {α : Type} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | a :: as, h => by
    simp [h a List.mem_cons_self, map_eq_self_of_forall (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem getElem_map_attach_apply {α β : Type} (l : List α) (f : {x : α // x ∈ l} → β)
    (i : ℕ) (h1 : i < (l.attach.map f).length) (h2 : i < l.length) :
    (l.attach.map f)[i]'h1 = f ⟨l[i]'h2, List.getElem_mem h2⟩ := by
  simp

private theorem wordOfTriple_segs_getElem (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (hs : List (Fin 4)) (σ : ValidAssignQ Q R)
    (hs_mem : hs ∈ allHeadSeqs) (hchain : stepChainQ Q R σ.1 hs)
    (hall : ∀ p : R.paths, σ.1 p ∈ hs)
    (idx : ℕ) (hi1 : idx < (wordOfTriple Q R hs σ hs_mem hchain hall).segs.length)
    (hi2 : idx < (splitHeadsAux (Finset.univ.image σ.1) [] hs).1.length) :
    let seg := (wordOfTriple Q R hs σ hs_mem hchain hall).segs[idx]'hi1
    let p0 := (splitHeadsAux (Finset.univ.image σ.1) [] hs).1[idx]'hi2
    seg.1 = p0.1.map Q.h ∧ ∃ τ : R.paths, τ.1 = seg.2 ∧ σ.1 τ = p0.2 := by
  have hstep := getElem_map_attach_apply (splitHeadsAux (Finset.univ.image σ.1) [] hs).1 _ idx hi1 hi2
  have hall_p : ∀ (q : { x : List (Fin 4) × Fin 4 // x ∈ (splitHeadsAux (Finset.univ.image σ.1) [] hs).1 }),
      let f : { x : List (Fin 4) × Fin 4 // x ∈ (splitHeadsAux (Finset.univ.image σ.1) [] hs).1 } →
          List (Fin n) × List (Fin n) := fun ⟨(κ, a), hmem⟩ =>
        have haF : a ∈ Finset.univ.image σ.1 :=
          ((splitHeadsAux_props (Finset.univ.image σ.1) hs [] (fun _ h => by cases h)).1 (κ, a) hmem).2.2.1
        (κ.map Q.h, (Classical.choose (show ∃ p : R.paths, σ.1 p = a from by
          rcases Finset.mem_image.1 haF with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩)).1)
      (f q).1 = q.1.1.map Q.h ∧ ∃ τ : R.paths, τ.1 = (f q).2 ∧ σ.1 τ = q.1.2 := by
    rintro ⟨⟨κ, a⟩, hmem⟩
    have haF : a ∈ Finset.univ.image σ.1 :=
      ((splitHeadsAux_props (Finset.univ.image σ.1) hs [] (fun _ h => by cases h)).1 (κ, a) hmem).2.2.1
    have hex : ∃ p : R.paths, σ.1 p = a := by
      rcases Finset.mem_image.1 haF with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    exact ⟨rfl, Classical.choose hex, rfl, Classical.choose_spec hex⟩
  obtain ⟨h1, τ, h2, h3⟩ := hall_p ⟨(splitHeadsAux (Finset.univ.image σ.1) [] hs).1[idx]'hi2, List.getElem_mem hi2⟩
  exact ⟨(congrArg Prod.fst hstep).trans h1, τ, h2.trans (congrArg Prod.snd hstep).symm, h3⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem denseQ_pos_bij (Q : Heads.TypeQ adj) :
    Fintype.card (Σ R : LRecQ Q, PosTripleQ Q R) = (PosPathsSet Q).ncard := by
  let PosSig := Σ R : LRecQ Q, PosTripleQ Q R
  let S := starContextOfTypeQ Q
  let fwd (t : PosSig) : { P : List (Fin n) // P ∈ PosPathsSet Q } :=
    let R := t.1
    let hs := t.2.1.1
    let σ := t.2.1.2
    let w := wordOfTriple Q R hs σ t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
    let P := w.expand
    have hP_nd : P.Nodup := w.expand_nodup
    have hP_ch : P.IsChain (subAdj adj Q.v) := w.expand_isChain_subAdj
    have hres_fl : (splitHeadsAux (Finset.univ.image σ.1) [] hs).1.flatMap (·.1) ++
        (splitHeadsAux (Finset.univ.image σ.1) [] hs).2 = hs := by
      simpa using splitHeadsAux_flatten _ hs []
    have hres_p := splitHeadsAux_props (Finset.univ.image σ.1) hs [] (fun _ hm => by cases hm)
    have hres2_nil : (splitHeadsAux (Finset.univ.image σ.1) [] hs).2 = [] := by
      rw [hres_p.2.2]; right
      rcases t.2.2.2.2.2 with ⟨p, hp⟩
      exact ⟨(allHeadSeqs_mem_iff hs).1 t.2.2.1 |>.1, σ.1 p, Finset.mem_image_of_mem _ (Finset.mem_univ p), hp⟩
    have htc_nil : w.tailCore = [] := by
      dsimp only [w, wordOfTriple]; rw [hres2_nil]; rfl
    have hsegs_ne : w.segs ≠ [] := by
      rcases w.nonempty_word with h | h
      · exact h
      · exact absurd htc_nil h
    have hP_mem : P ∈ PosPathsSet Q := by
      obtain ⟨h0, hs0_tail, hs0⟩ := List.exists_cons_of_ne_nil ((allHeadSeqs_mem_iff hs).1 t.2.2.1 |>.1)
      have hhead_exp : P.head? = some (Q.h h0) := by
        have hfl_core := wordOfTriple_expand_eq Q R hs σ t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
        change w.segs.flatMap Prod.fst ++ w.tailCore = hs.map Q.h at hfl_core
        rcases List.exists_cons_of_ne_nil hsegs_ne with ⟨⟨κ0, τ0⟩, segs', hs_eq⟩
        have hκ0_ne : κ0 ≠ [] := w.segs_core_ne (κ0, τ0) (by rw [hs_eq]; exact List.mem_cons_self)
        obtain ⟨u0, us0, hκ_eq⟩ := List.exists_cons_of_ne_nil hκ0_ne
        have hP_head : P.head? = some u0 := by
          simp [P, LinearWord.expand, hs_eq, expandSegs, hκ_eq]
        have hfl_head : (w.segs.flatMap Prod.fst ++ w.tailCore).head? = some u0 := by
          simp [hs_eq, hκ_eq]
        rw [hfl_core, hs0, List.map_cons, List.head?_cons, Option.some.injEq] at hfl_head
        rw [hP_head, hfl_head]
      obtain ⟨pref, ⟨κL, τL⟩, hsegs_last⟩ : ∃ pref lastS, w.segs = pref ++ [lastS] :=
        ⟨w.segs.dropLast, w.segs.getLast hsegs_ne, (List.dropLast_concat_getLast hsegs_ne).symm⟩
      have hτL_mem : τL ∈ R.paths := by
        have htok : (w.segs.map Prod.snd).toFinset = R.paths := w.tokens_eq
        rw [← htok, List.mem_toFinset]
        exact List.mem_map.2 ⟨(κL, τL), by rw [hsegs_last]; exact List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      have hτL_ext := (R.valid τL hτL_mem).1
      let x := τL.getLast hτL_ext.1
      have hx_not_core : x ∉ Q.core := hτL_ext.2.2.2 x (List.getLast_mem _)
      have hP_last : P.getLast? = some x := by
        have hne_app : κL ++ τL ≠ [] := fun h0' => by simp [hτL_ext.1] at h0'
        simp only [P, LinearWord.expand, htc_nil, List.append_nil, hsegs_last, expandSegs,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [List.getLast?_append_of_ne_nil _ hne_app, List.getLast?_append_of_ne_nil _ hτL_ext.1]
        exact List.getLast?_eq_some_getLast hτL_ext.1
      exact ⟨h0, x, hx_not_core, hP_nd, hP_ch, hhead_exp, hP_last⟩
    ⟨P, hP_mem⟩
  let bwd (Psub : { P : List (Fin n) // P ∈ PosPathsSet Q }) : { t : PosSig // (fwd t).1 = Psub.1 } :=
    let P := Psub.1
    have hP := Psub.2
    let segs := toSegs Q.core P
    have hvs := validSegs_from_posPaths Q P hP
    have hvs_v : ValidSegs Q.core segs := hvs.1
    have hvs_exp : expandSegs segs = P := hvs.2.1
    have hvs_ne : segs ≠ [] := hvs.2.2
    have hnd_P : P.Nodup := by rcases hP with ⟨i, x, hx, hnd, _, _, _⟩; exact hnd
    have hnd_exp : (expandSegs segs).Nodup := by rw [hvs_exp]; exact hnd_P
    have hpw_segs : (segs.map fun p => p.1 ++ p.2).Pairwise List.Disjoint :=
      (List.nodup_flatten.1 (by simpa [expandSegs, List.flatMap_def] using hnd_exp)).2
    have hsegs_disj : ∀ {i₁ i₂ : ℕ} (hi₁ : i₁ < segs.length) (hi₂ : i₂ < segs.length), i₁ ≠ i₂ →
        List.Disjoint (segs[i₁].1 ++ segs[i₁].2) (segs[i₂].1 ++ segs[i₂].2) := by
      intro i₁ i₂ hi₁ hi₂ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h := (List.pairwise_iff_getElem.1 hpw_segs) i₁ i₂ (by simpa using hi₁) (by simpa using hi₂) hlt
        rw [List.getElem_map, List.getElem_map] at h
        exact h
      · have h := ((List.pairwise_iff_getElem.1 hpw_segs) i₂ i₁ (by simpa using hi₂) (by simpa using hi₁) hgt).symm
        rw [List.getElem_map, List.getElem_map] at h
        exact h
    have hch_P : P.IsChain (subAdj adj Q.v) := by rcases hP with ⟨i, x, hx, _, hch, _, _⟩; exact hch
    have hnotv_P : Q.v ∉ P := by
      rcases hP with ⟨i, x, hx, _, hch, hh, _⟩
      exact not_mem_of_isChain_subAdj adj Q.v P hch (fun h hmem => by
        rw [hh, Option.mem_def, Option.some.injEq] at hmem; subst hmem; exact Q.hv i)
    have hsegs_props : ∀ p ∈ segs, IsExteriorPath adj Q.core p.2 ∧
        (∃ i : Fin 4, ∃ z, p.2.head? = some z ∧ adj (Q.h i) z) ∧
        (∀ y ∈ p.1, y ∈ Q.core ∧ y ≠ Q.v) := by
      intro ⟨κ, τ⟩ hp
      have hv := hvs_v (κ, τ) hp
      have hsub_P : ∀ z ∈ κ ++ τ, z ∈ P := fun z hz => by
        rw [← hvs_exp, expandSegs, List.mem_flatMap]
        exact ⟨(κ, τ), hp, hz⟩
      have hκτ_ch : (κ ++ τ).IsChain (subAdj adj Q.v) := by
        obtain ⟨l₁, l₂, hl⟩ : ∃ l₁ l₂, P = l₁ ++ (κ ++ τ) ++ l₂ := by
          obtain ⟨a, b, hab⟩ := List.append_of_mem hp
          refine ⟨expandSegs a, expandSegs b, ?_⟩
          rw [← hvs_exp, hab]
          simp [expandSegs, List.append_assoc]
        rw [hl] at hch_P
        exact (isChain_of_append_sublist _ _ (isChain_of_append_sublist _ _ hch_P).1).2
      have hκτ_nd : (κ ++ τ).Nodup := by
        obtain ⟨l₁, l₂, hl⟩ : ∃ l₁ l₂, P = l₁ ++ (κ ++ τ) ++ l₂ := by
          obtain ⟨a, b, hab⟩ := List.append_of_mem hp
          refine ⟨expandSegs a, expandSegs b, ?_⟩
          rw [← hvs_exp, hab]
          simp [expandSegs, List.append_assoc]
        rw [hl] at hnd_P
        exact (List.nodup_append.1 (List.nodup_append.1 hnd_P).1).2.1
      have hτ_ext : IsExteriorPath adj Q.core τ :=
        ⟨hv.2.2.1, (List.nodup_append.1 hκτ_nd).2.1,
         ((List.isChain_append.1 hκτ_ch).2.1).imp fun _ _ h => h.2.2, hv.2.2.2⟩
      have hκ_nv : ∀ y ∈ κ, y ∈ Q.core ∧ y ≠ Q.v := fun y hy =>
        ⟨hv.2.1 y hy, fun heq => hnotv_P (hsub_P y (List.mem_append_left _ hy) |> (heq ▸ ·))⟩
      have hhead_τ : ∃ i : Fin 4, ∃ z, τ.head? = some z ∧ adj (Q.h i) z := by
        let klast := κ.getLast hv.1
        have hkl_mem : klast ∈ κ := List.getLast_mem hv.1
        obtain ⟨i, hi⟩ := exists_headIdxQ_of_core Q (hκ_nv klast hkl_mem).1 (hκ_nv klast hkl_mem).2
        let z := τ.head hv.2.2.1
        have hadj := (List.isChain_append.1 hκτ_ch).2.2 klast
          (List.getLast?_eq_some_getLast hv.1) z (List.head?_eq_some_head hv.2.2.1)
        exact ⟨i, z, List.head?_eq_some_head hv.2.2.1, hi ▸ hadj.2.2⟩
      exact ⟨hτ_ext, hhead_τ, hκ_nv⟩
    have hdisj_snd : ((segs.map Prod.snd).toFinset : Set (List (Fin n))).Pairwise List.Disjoint := by
      intro τ₁ h₁ τ₂ h₂ hne
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at h₁ h₂
      obtain ⟨⟨κ₁, τ₁'⟩, hp1, rfl⟩ := h₁
      obtain ⟨⟨κ₂, τ₂'⟩, hp2, rfl⟩ := h₂
      obtain ⟨i₁, hi₁, hget1⟩ := List.mem_iff_getElem.1 hp1
      obtain ⟨i₂, hi₂, hget2⟩ := List.mem_iff_getElem.1 hp2
      have hij : i₁ ≠ i₂ := by
        intro e; subst e; rw [hget1] at hget2; exact hne (congrArg Prod.snd hget2)
      have hdisj_i : List.Disjoint (segs[i₁].1 ++ segs[i₁].2) (segs[i₂].1 ++ segs[i₂].2) :=
        hsegs_disj hi₁ hi₂ hij
      rw [hget1, hget2] at hdisj_i
      intro x hx1 hx2
      exact hdisj_i (List.mem_append_right _ hx1) (List.mem_append_right _ hx2)
    have hsnd_nd : (segs.map Prod.snd).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      have hi : i.1 < segs.length := by simpa using i.2
      have hj : j.1 < segs.length := by simpa using j.2
      have hpi := List.getElem_mem hi
      have hvi := hvs_v _ hpi
      have hij_ne : i.1 ≠ j.1 := fun e => hne (Fin.ext e)
      have hdisj_ij : List.Disjoint (segs[i.1].1 ++ segs[i.1].2) (segs[j.1].1 ++ segs[j.1].2) :=
        hsegs_disj hi hj hij_ne
      have heq_snd : segs[i.1].2 = segs[j.1].2 := by simpa using hij
      obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hvi.2.2.1
      have hzin1 : z ∈ segs[i.1].2 := by rw [hz]; exact List.mem_cons_self
      have hzin2 : z ∈ segs[j.1].2 := heq_snd ▸ hzin1
      exact hdisj_ij (List.mem_append_right _ hzin1) (List.mem_append_right _ hzin2)
    have hcard_le : (segs.map Prod.snd).toFinset.card ≤ 4 := by
      rw [List.toFinset_card_of_nodup hsnd_nd, List.length_map]
      have hflat_nd : (segs.map Prod.fst).flatten.Nodup :=
        (flatten_map_fst_perm_flatMap segs).nodup_iff.2 ((sublist_flatMap_fst_expandSegs segs).nodup hnd_exp)
      have hlen_le := length_le_flatten_of_ne_nil (segs.map Prod.fst) (fun κ hκ => by
        rcases List.mem_map.1 hκ with ⟨p, hp, rfl⟩; exact (hvs.1 p hp).1)
      have hsub_fin : (segs.map Prod.fst).flatten.toFinset ⊆ Finset.univ.image Q.h := by
        intro x hx
        rw [List.mem_toFinset, List.mem_flatten] at hx
        obtain ⟨κ, hκ, hxk⟩ := hx
        rcases List.mem_map.1 hκ with ⟨p, hp, rfl⟩
        obtain ⟨i, hi⟩ := exists_headIdxQ_of_core Q ((hsegs_props p hp).2.2 x hxk).1
          ((hsegs_props p hp).2.2 x hxk).2
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩
      calc segs.length = (segs.map Prod.fst).length := (List.length_map _).symm
        _ ≤ (segs.map Prod.fst).flatten.length := hlen_le
        _ = (segs.map Prod.fst).flatten.toFinset.card := (List.toFinset_card_of_nodup hflat_nd).symm
        _ ≤ (Finset.univ.image Q.h).card := Finset.card_le_card hsub_fin
        _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
        _ = 4 := Fintype.card_fin 4
    let R : LRecQ Q :=
      ⟨(segs.map Prod.snd).toFinset, hcard_le, fun τ hτ => by
        rw [List.mem_toFinset, List.mem_map] at hτ
        rcases hτ with ⟨p, hp, rfl⟩
        exact ⟨(hsegs_props p hp).1, (hsegs_props p hp).2.1⟩, hdisj_snd⟩
    let segOf (τ : R.paths) : { p : List (Fin n) × List (Fin n) // p ∈ segs ∧ p.2 = τ.1 } :=
      have hex : ∃ p ∈ segs, p.2 = τ.1 := by
        have := τ.2; rwa [List.mem_toFinset, List.mem_map] at this
      ⟨Classical.choose hex, Classical.choose_spec hex⟩
    let σFun : R.paths → Fin 4 := fun τ =>
      let p := segOf τ
      headIdxValQ Q (p.1.1.getLast (hvs.1 p.1 p.2.1).1)
    have hseg_unique : ∀ p ∈ segs, ∀ τ : R.paths, p.2 = τ.1 → (segOf τ).1 = p := by
      intro p hp τ hτ
      obtain ⟨i₁, hi₁, hg1⟩ := List.mem_iff_getElem.1 hp
      obtain ⟨i₂, hi₂, hg2⟩ := List.mem_iff_getElem.1 (segOf τ).2.1
      have hnd_inj := List.nodup_iff_injective_getElem.1 hsnd_nd
      have hfin : (⟨i₁, by simpa using hi₁⟩ : Fin (segs.map Prod.snd).length) =
          ⟨i₂, by simpa using hi₂⟩ := hnd_inj (by
        simp only [List.getElem_map]
        rw [hg1, hg2, hτ, (segOf τ).2.2])
      have hij : i₁ = i₂ := congrArg (Fin.val : Fin (segs.map Prod.snd).length → ℕ) hfin
      subst hij
      exact hg2.symm.trans hg1
    have hσ_of_seg : ∀ p (hp : p ∈ segs) (τ : R.paths), p.2 = τ.1 →
        σFun τ = headIdxValQ Q (p.1.getLast (hvs_v p hp).1) := by
      intro p hp τ hτ
      exact congrArg (headIdxValQ Q) (getLast_eq_of_eq (congrArg Prod.fst (hseg_unique p hp τ hτ)) _ _)
    have hσ_inj : Function.Injective σFun := by
      intro τ₁ τ₂ heq
      let p₁ := segOf τ₁; let p₂ := segOf τ₂
      have hk1 := (hsegs_props p₁.1 p₁.2.1).2.2 _ (List.getLast_mem (hvs_v p₁.1 p₁.2.1).1)
      have hk2 := (hsegs_props p₂.1 p₂.2.1).2.2 _ (List.getLast_mem (hvs_v p₂.1 p₂.2.1).1)
      have hlast_eq : p₁.1.1.getLast (hvs_v p₁.1 p₁.2.1).1 = p₂.1.1.getLast (hvs_v p₂.1 p₂.2.1).1 := by
        rw [← headIdxValQ_spec Q hk1.1 hk1.2, ← headIdxValQ_spec Q hk2.1 hk2.2]
        exact congrArg Q.h heq
      obtain ⟨i₁, hi₁, hget1⟩ := List.mem_iff_getElem.1 p₁.2.1
      obtain ⟨i₂, hi₂, hget2⟩ := List.mem_iff_getElem.1 p₂.2.1
      have hij : i₁ = i₂ := by
        by_contra hne
        have hdisj_ij : List.Disjoint (segs[i₁].1 ++ segs[i₁].2) (segs[i₂].1 ++ segs[i₂].2) :=
          hsegs_disj hi₁ hi₂ hne
        rw [hget1, hget2] at hdisj_ij
        exact hdisj_ij (List.mem_append_left _ (List.getLast_mem (hvs_v p₁.1 p₁.2.1).1))
          (hlast_eq ▸ List.mem_append_left _ (List.getLast_mem (hvs_v p₂.1 p₂.2.1).1))
      apply Subtype.ext
      subst hij
      rw [← p₁.2.2, ← p₂.2.2, ← hget1, ← hget2]
    have hσ_adj : ∀ τ : R.paths, adj (Q.h (σFun τ)) (τ.1.head (R.valid τ.1 τ.2).1.1) := by
      intro τ
      let p := segOf τ
      have hk := (hsegs_props p.1 p.2.1).2.2 _ (List.getLast_mem (hvs_v p.1 p.2.1).1)
      have hqh : Q.h (σFun τ) = p.1.1.getLast (hvs_v p.1 p.2.1).1 := headIdxValQ_spec Q hk.1 hk.2
      rw [hqh]
      have hκτ_ch : (p.1.1 ++ p.1.2).IsChain (subAdj adj Q.v) := by
        obtain ⟨a, b, hab⟩ := List.append_of_mem p.2.1
        have hl : P = expandSegs a ++ (p.1.1 ++ p.1.2) ++ expandSegs b := by
          have hexp_hab := congrArg expandSegs hab
          rw [← hvs_exp, hexp_hab]; simp [expandSegs, List.append_assoc]
        rw [hl] at hch_P
        exact (isChain_of_append_sublist _ _ (isChain_of_append_sublist _ _ hch_P).1).2
      have hne2 := (hvs_v p.1 p.2.1).2.2.1
      have hadj := (List.isChain_append.1 hκτ_ch).2.2 _ (List.getLast?_eq_some_getLast (hvs_v p.1 p.2.1).1)
        _ (List.head?_eq_some_head hne2)
      simpa [p.2.2] using hadj.2.2
    let σ : ValidAssignQ Q R := ⟨σFun, hσ_inj, hσ_adj⟩
    let hs : List (Fin 4) := (segs.flatMap Prod.fst).map (headIdxValQ Q)
    have hhs_mem : hs ∈ allHeadSeqs := by
      rw [allHeadSeqs_mem_iff]
      refine ⟨?_, ?_⟩
      · rcases List.exists_cons_of_ne_nil hvs_ne with ⟨⟨κ0, τ0⟩, rs, hrs⟩
        have hκ0 : κ0 ≠ [] := (hvs_v (κ0, τ0) (by rw [hrs]; exact List.mem_cons_self)).1
        intro h0
        simp [hs, hrs] at h0
        exact hκ0 h0.1
      · have hnd_flat : (segs.flatMap Prod.fst).Nodup :=
          (sublist_flatMap_fst_expandSegs segs).nodup hnd_exp
        rw [List.nodup_iff_injective_getElem] at hnd_flat ⊢
        intro i j hij
        have hi : i.1 < (segs.flatMap Prod.fst).length := by simpa [hs] using i.2
        have hj : j.1 < (segs.flatMap Prod.fst).length := by simpa [hs] using j.2
        have hmem_flat : ∀ z ∈ segs.flatMap Prod.fst, z ∈ Q.core ∧ z ≠ Q.v := fun z hz => by
          rw [List.mem_flatMap] at hz
          rcases hz with ⟨q, hq, hzq⟩
          exact (hsegs_props q hq).2.2 z hzq
        have h1 := hmem_flat _ (List.getElem_mem hi)
        have h2 := hmem_flat _ (List.getElem_mem hj)
        have hval := congrArg Q.h (by simpa [hs] using hij)
        rw [headIdxValQ_spec Q h1.1 h1.2, headIdxValQ_spec Q h2.1 h2.2] at hval
        have hfin : (⟨i.1, hi⟩ : Fin (segs.flatMap Prod.fst).length) = ⟨j.1, hj⟩ := hnd_flat hval
        exact Fin.ext (congrArg (Fin.val : Fin (segs.flatMap Prod.fst).length → ℕ) hfin)
    let F : Finset (Fin 4) := Finset.univ.image σ.1
    let seg4 : List (List (Fin 4) × Fin 4) := segs.attach.map fun ⟨p, hp⟩ =>
      (p.1.map (headIdxValQ Q), headIdxValQ Q (p.1.getLast (hvs_v p hp).1))
    have hseg4_props : ∀ q ∈ seg4, q.1 ≠ [] ∧ q.1.getLast? = some q.2 ∧ q.2 ∈ F ∧
        ∀ x ∈ q.1.dropLast, x ∉ F := by
      intro q hq
      rcases List.mem_map.1 hq with ⟨⟨p, hp⟩, _, rfl⟩
      dsimp only
      have hpv := hvs_v p hp
      refine ⟨by simp [hpv.1], ?_, ?_, ?_⟩
      · rw [List.getLast?_map, List.getLast?_eq_some_getLast hpv.1]; rfl
      · let τp : R.paths := ⟨p.2, List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩)⟩
        rw [← hσ_of_seg p hp τp rfl]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ τp)
      · intro x hx
        rw [dropLast_map_eq, List.mem_map] at hx
        rcases hx with ⟨y, hy_drop, rfl⟩
        rintro hmemF
        rcases Finset.mem_image.1 hmemF with ⟨τ', _, heqσ⟩
        let p' := segOf τ'
        have hy_mem : y ∈ p.1 := mem_of_mem_dropLast hy_drop
        have hk_y := (hsegs_props p hp).2.2 y hy_mem
        have hk_p' := (hsegs_props p'.1 p'.2.1).2.2 _ (List.getLast_mem (hvs_v p'.1 p'.2.1).1)
        have hyeq : p'.1.1.getLast (hvs_v p'.1 p'.2.1).1 = y := by
          rw [← headIdxValQ_spec Q hk_p'.1 hk_p'.2, ← headIdxValQ_spec Q hk_y.1 hk_y.2]
          exact congrArg Q.h heqσ
        obtain ⟨i₁, hi₁, hg1⟩ := List.mem_iff_getElem.1 hp
        obtain ⟨i₂, hi₂, hg2⟩ := List.mem_iff_getElem.1 p'.2.1
        by_cases hij : i₁ = i₂
        · subst hij
          have hp_eq : p'.1 = p := hg2.symm.trans hg1
          have hyeq' : p.1.getLast (hvs_v p hp).1 = y :=
            (getLast_eq_of_eq (congrArg Prod.fst hp_eq) _ _).symm.trans hyeq
          have hnd_p1 : p.1.Nodup := by
            obtain ⟨a, b, hab⟩ := List.append_of_mem hp
            have hP_eq : P = expandSegs a ++ (p.1 ++ p.2) ++ expandSegs b := by
              rw [← hvs_exp, hab]; simp [expandSegs, List.append_assoc]
            have h1 : (expandSegs a ++ (p.1 ++ p.2) ++ expandSegs b).Nodup := by rw [← hP_eq]; exact hnd_P
            exact ((List.nodup_append.1 (List.nodup_append.1 h1).1).2.1 |> List.nodup_append.1).1
          have hsplit_p : p.1 = p.1.dropLast ++ [p.1.getLast (hvs_v p hp).1] :=
            (List.dropLast_concat_getLast (hvs_v p hp).1).symm
          rw [hsplit_p] at hnd_p1
          exact (List.nodup_append.1 hnd_p1).2.2 y hy_drop _ (List.mem_singleton_self _) hyeq'.symm
        · have hdisj_ij : List.Disjoint (segs[i₁].1 ++ segs[i₁].2) (segs[i₂].1 ++ segs[i₂].2) :=
            hsegs_disj hi₁ hi₂ hij
          rw [hg1, hg2] at hdisj_ij
          exact hdisj_ij (List.mem_append_left _ hy_mem)
            (hyeq ▸ List.mem_append_left _ (List.getLast_mem (hvs_v p'.1 p'.2.1).1))
    have hsplit_eq : splitHeadsAux F [] hs = (seg4, []) := by
      have hfl4 : seg4.flatMap (·.1) = hs := by
        simp only [seg4, hs]
        rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
        exact congrArg List.flatten
          (map_attach_eq_map segs _ (fun p => List.map (headIdxValQ Q) p.1) (fun _ _ => rfl))
      have h := splitHeadsAux_eq_of_segs F seg4 [] [] hseg4_props (fun _ hm => by cases hm)
      rw [List.append_nil, hfl4] at h
      cases hseg4_c : seg4 with
      | nil => exact absurd hseg4_c (by simp [seg4, hvs_ne])
      | cons hd tl =>
        rw [hseg4_c] at h; simpa using h
    have hchain_hs : stepChainQ Q R σFun hs := by
      refine stepChainQ_of_split Q R σFun hs ?_ ?_ ?_ ?_
      · rw [hsplit_eq]; intro q hq
        rcases List.mem_map.1 hq with ⟨⟨p, hp⟩, _, rfl⟩
        have hk_ch : p.1.IsChain (subAdj adj Q.v) := by
          obtain ⟨a, b, hab⟩ := List.append_of_mem hp
          have hl : P = expandSegs a ++ (p.1 ++ p.2) ++ expandSegs b := by
            rw [← hvs_exp, hab]; simp [expandSegs, List.append_assoc]
          rw [hl] at hch_P
          exact (isChain_of_append_sublist _ _ (isChain_of_append_sublist _ _ (isChain_of_append_sublist _ _ hch_P).1).2).1
        rw [List.isChain_iff_getElem] at hk_ch ⊢
        intro k hk
        simp only [List.length_map] at hk
        simp only [List.getElem_map]
        have h1 := (hsegs_props p hp).2.2 _ (List.getElem_mem (by omega : k < p.1.length))
        have h2 := (hsegs_props p hp).2.2 _ (List.getElem_mem (by omega : k + 1 < p.1.length))
        rw [headIdxValQ_spec Q h1.1 h1.2, headIdxValQ_spec Q h2.1 h2.2]
        exact (hk_ch k hk).2.2
      · rw [hsplit_eq]; simp
      · rw [hsplit_eq]; intro ⟨q₁, q₂⟩ hzm
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hzm
        have hseg4_len : seg4.length = segs.length := by simp [seg4]
        simp only [List.length_zip, List.length_tail, hseg4_len] at hidx
        have hi1 : idx < segs.length := by omega
        have hi2 : idx + 1 < segs.length := by omega
        have hp1 := List.getElem_mem hi1
        have hp2 := List.getElem_mem hi2
        let s1 := segs[idx]'hi1; let s2 := segs[idx + 1]'hi2
        have hq1 : q₁ = (s1.1.map (headIdxValQ Q), headIdxValQ Q (s1.1.getLast (hvs_v s1 hp1).1)) := by
          have := congrArg Prod.fst hget
          simpa [seg4, List.getElem_zip, List.getElem_map, List.getElem_attach] using this.symm
        have hq2 : q₂ = (s2.1.map (headIdxValQ Q), headIdxValQ Q (s2.1.getLast (hvs_v s2 hp2).1)) := by
          have := congrArg Prod.snd hget
          simpa [seg4, List.getElem_zip, List.getElem_tail, List.getElem_map, List.getElem_attach] using this.symm
        let τ1 : R.paths := ⟨s1.2, List.mem_toFinset.2 (List.mem_map.2 ⟨s1, hp1, rfl⟩)⟩
        have hσ1 : σFun τ1 = q₁.2 := by rw [hq1]; exact hσ_of_seg s1 hp1 τ1 rfl
        obtain ⟨b0, bs0, hb0⟩ := List.exists_cons_of_ne_nil (hvs_v s2 hp2).1
        let b := headIdxValQ Q b0
        have hb_head : q₂.1.head? = some b := by rw [hq2]; dsimp only; rw [hb0]; simp [b]
        refine ⟨τ1, hσ1, b, hb_head, ?_⟩
        have hb0_nv := (hsegs_props s2 hp2).2.2 b0 (by rw [hb0]; exact List.mem_cons_self)
        rw [headIdxValQ_spec Q hb0_nv.1 hb0_nv.2]
        have hch_adj : adj (s1.2.getLast (hvs_v s1 hp1).2.2.1) b0 := by
          have hs_drop : segs = segs.take idx ++ s1 :: s2 :: segs.drop (idx + 2) := by
            have h1 := List.take_append_drop idx segs
            have h2 := List.drop_eq_getElem_cons hi1
            have h3 := List.drop_eq_getElem_cons hi2
            rw [h2, h3] at h1
            exact h1.symm
          have hP_eq : P = expandSegs (segs.take idx) ++ ((s1.1 ++ s1.2) ++ (s2.1 ++ s2.2)) ++
              expandSegs (segs.drop (idx + 2)) := by
            have hexp_drop := congrArg expandSegs hs_drop
            rw [← hvs_exp, hexp_drop]; simp [expandSegs, List.append_assoc]
          rw [hP_eq] at hch_P
          have hmid := (isChain_of_append_sublist _ _ (isChain_of_append_sublist _ _ hch_P).1).2
          have hlink := (List.isChain_append.1 hmid).2.2 (s1.2.getLast (hvs_v s1 hp1).2.2.1)
            (by rw [List.getLast?_append_of_ne_nil _ (hvs_v s1 hp1).2.2.1,
              List.getLast?_eq_some_getLast (hvs_v s1 hp1).2.2.1]; exact Option.mem_def.2 rfl) b0 (by simp [hb0])
          exact hlink.2.2
        exact hch_adj
      · rw [hsplit_eq]; simp
    have hall_hs : ∀ τ : R.paths, σFun τ ∈ hs := by
      intro τ
      let p := segOf τ
      have hk_in : p.1.1.getLast (hvs_v p.1 p.2.1).1 ∈ segs.flatMap Prod.fst :=
        List.mem_flatMap.2 ⟨p.1, p.2.1, List.getLast_mem (hvs_v p.1 p.2.1).1⟩
      exact List.mem_map.2 ⟨_, hk_in, rfl⟩
    have hlast_hs : ∃ τ : R.paths, hs.getLast? = some (σFun τ) := by
      obtain ⟨pref, pL, hpL_eq⟩ : ∃ pref pL, segs = pref ++ [pL] :=
        ⟨segs.dropLast, segs.getLast hvs_ne, (List.dropLast_concat_getLast hvs_ne).symm⟩
      have hpL_mem : pL ∈ segs := by rw [hpL_eq]; simp
      let τL : R.paths := ⟨pL.2, List.mem_toFinset.2 (List.mem_map.2 ⟨pL, hpL_mem, rfl⟩)⟩
      refine ⟨τL, ?_⟩
      have hfl_last : (segs.flatMap Prod.fst).getLast? = pL.1.getLast? := by
        rw [hpL_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.getLast?_append_of_ne_nil _ (hvs_v pL hpL_mem).1
      rw [show hs = (segs.flatMap Prod.fst).map (headIdxValQ Q) from rfl, List.getLast?_map, hfl_last,
        List.getLast?_eq_some_getLast (hvs_v pL hpL_mem).1, hσ_of_seg pL hpL_mem τL rfl]
      rfl
    have hfwd_eq : (fwd ⟨R, ⟨⟨hs, σ⟩, hhs_mem, hchain_hs, hall_hs, hlast_hs⟩⟩).1 = P := by
      let w := wordOfTriple Q R hs σ hhs_mem hchain_hs hall_hs
      have htc_nil : w.tailCore = [] := by
        dsimp only [w, wordOfTriple]
        change (splitHeadsAux F [] hs).2.map Q.h = []
        rw [hsplit_eq]; rfl
      have hsegs_eq : w.segs = segs := by
        have hres1 : (splitHeadsAux F [] hs).1 = seg4 := congrArg Prod.fst hsplit_eq
        have hlen_res : (splitHeadsAux F [] hs).1.length = segs.length := by rw [hres1]; simp [seg4]
        have hlen : w.segs.length = segs.length := by
          dsimp only [w, wordOfTriple]; simpa [F] using hlen_res
        refine List.ext_getElem hlen fun idx hi1 hi2 => ?_
        have hi_res : idx < (splitHeadsAux F [] hs).1.length := hlen_res.symm ▸ hi2
        have hp_i : segs[idx]'hi2 ∈ segs := List.getElem_mem hi2
        have hget_res : (splitHeadsAux F [] hs).1[idx]'hi_res =
            ((segs[idx]'hi2).1.map (headIdxValQ Q),
              headIdxValQ Q ((segs[idx]'hi2).1.getLast (hvs_v _ hp_i).1)) := by
          have h1 := getElem_eq_of_eq hres1 hi_res (by simpa [seg4] using hi2)
          simpa [seg4, List.getElem_map, List.getElem_attach] using h1
        obtain ⟨hseg1, τ, hτ_val, hτ_σ⟩ := wordOfTriple_segs_getElem Q R hs σ hhs_mem hchain_hs hall_hs idx hi1 hi_res
        refine Prod.ext ?_ ?_
        · rw [hseg1, hget_res]
          dsimp only
          rw [List.map_map]
          exact map_eq_self_of_forall fun y hy => by
            have hy_nv := (hsegs_props _ hp_i).2.2 y hy
            exact headIdxValQ_spec Q hy_nv.1 hy_nv.2
        · let τi : R.paths := ⟨(segs[idx]'hi2).2, List.mem_toFinset.2 (List.mem_map.2 ⟨_, hp_i, rfl⟩)⟩
          have hσ_τi : σ.1 τi = ((splitHeadsAux F [] hs).1[idx]'hi_res).2 := by
            rw [hget_res]; exact hσ_of_seg _ hp_i τi rfl
          have hτ_eq : τ = τi := σ.2.1 (hτ_σ.trans hσ_τi.symm)
          rw [← hτ_val, hτ_eq]
      change expandSegs w.segs ++ w.tailCore = P
      rw [hsegs_eq, htc_nil, List.append_nil, hvs_exp]
    ⟨⟨R, ⟨⟨hs, σ⟩, hhs_mem, hchain_hs, hall_hs, hlast_hs⟩⟩, hfwd_eq⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · intro t₁ t₂ heq
      have hP_eq : (fwd t₁).1 = (fwd t₂).1 := congrArg Subtype.val heq
      let w₁ := wordOfTriple Q t₁.1 t₁.2.1.1 t₁.2.1.2 t₁.2.2.1 t₁.2.2.2.1 t₁.2.2.2.2.1
      let w₂ := wordOfTriple Q t₂.1 t₂.2.1.1 t₂.2.1.2 t₂.2.2.1 t₂.2.2.2.1 t₂.2.2.2.2.1
      have hres2_1 : (splitHeadsAux (Finset.univ.image t₁.2.1.2.1) [] t₁.2.1.1).2 = [] := by
        rw [(splitHeadsAux_props _ _ [] (fun _ h => by cases h)).2.2]; right
        rcases t₁.2.2.2.2.2 with ⟨p, hp⟩
        exact ⟨(allHeadSeqs_mem_iff _).1 t₁.2.2.1 |>.1, t₁.2.1.2.1 p, Finset.mem_image_of_mem _ (Finset.mem_univ p), hp⟩
      have hres2_2 : (splitHeadsAux (Finset.univ.image t₂.2.1.2.1) [] t₂.2.1.1).2 = [] := by
        rw [(splitHeadsAux_props _ _ [] (fun _ h => by cases h)).2.2]; right
        rcases t₂.2.2.2.2.2 with ⟨p, hp⟩
        exact ⟨(allHeadSeqs_mem_iff _).1 t₂.2.2.1 |>.1, t₂.2.1.2.1 p, Finset.mem_image_of_mem _ (Finset.mem_univ p), hp⟩
      have htc1 : w₁.tailCore = [] := by dsimp only [w₁, wordOfTriple]; rw [hres2_1]; rfl
      have htc2 : w₂.tailCore = [] := by dsimp only [w₂, wordOfTriple]; rw [hres2_2]; rfl
      have hexp_eq : expandSegs w₁.segs = expandSegs w₂.segs := by
        change expandSegs w₁.segs ++ w₁.tailCore = expandSegs w₂.segs ++ w₂.tailCore at hP_eq
        simpa [htc1, htc2] using hP_eq
      have hv_segs : ∀ {R : LRecQ Q} (w : LinearWord adj (starContextOfTypeQ Q)
          ⟨R.paths, R.card_le, fun p hp => (R.valid p hp).1, R.disjoint⟩), ValidSegs Q.core w.segs := by
        intro R w p hp
        have htok : (w.segs.map Prod.snd).toFinset = R.paths := w.tokens_eq
        have hr : p.2 ∈ R.paths := by rw [← htok, List.mem_toFinset]; exact List.mem_map.2 ⟨p, hp, rfl⟩
        have hc := w.core_heads p.1 (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩))
        have ho := (R.valid p.2 hr).1
        exact ⟨w.segs_core_ne p hp, fun x hx => (hc.1 x hx).1, ho.1, ho.2.2.2⟩
      have hsegs_eq : w₁.segs = w₂.segs := by
        rw [← toSegs_expandSegs Q.core w₁.segs (hv_segs w₁),
          ← toSegs_expandSegs Q.core w₂.segs (hv_segs w₂), hexp_eq]
      have hR_eq : t₁.1 = t₂.1 := lrecQ_ext (by
        have htok1 : (w₁.segs.map Prod.snd).toFinset = t₁.1.paths := w₁.tokens_eq
        have htok2 : (w₂.segs.map Prod.snd).toFinset = t₂.1.paths := w₂.tokens_eq
        rw [← htok1, ← htok2, hsegs_eq])
      have hhs_eq : t₁.2.1.1 = t₂.2.1.1 := by
        have hfl1 := wordOfTriple_expand_eq Q t₁.1 t₁.2.1.1 t₁.2.1.2 t₁.2.2.1 t₁.2.2.2.1 t₁.2.2.2.2.1
        have hfl2 := wordOfTriple_expand_eq Q t₂.1 t₂.2.1.1 t₂.2.1.2 t₂.2.2.1 t₂.2.2.2.1 t₂.2.2.2.2.1
        change w₁.segs.flatMap Prod.fst ++ w₁.tailCore = t₁.2.1.1.map Q.h at hfl1
        change w₂.segs.flatMap Prod.fst ++ w₂.tailCore = t₂.2.1.1.map Q.h at hfl2
        rw [htc1, List.append_nil] at hfl1
        rw [htc2, List.append_nil, ← hsegs_eq, hfl1] at hfl2
        exact List.map_injective_iff.2 Q.h.injective hfl2
      rcases t₁ with ⟨R₁, ⟨⟨hs₁, σ₁⟩, p₁⟩⟩
      rcases t₂ with ⟨R₂, ⟨⟨hs₂, σ₂⟩, p₂⟩⟩
      dsimp at hR_eq hhs_eq
      subst hR_eq; subst hhs_eq
      have hσ_eq : σ₁ = σ₂ := by
        apply Subtype.ext; funext τ
        have hmem_s₁ : ∃ k, (k, τ.1) ∈ w₁.segs := by
          have : τ.1 ∈ w₁.segs.map Prod.snd := by rw [← List.mem_toFinset, w₁.tokens_eq]; exact τ.2
          rcases List.mem_map.1 this with ⟨⟨k, b⟩, hkb, rfl⟩; exact ⟨k, hkb⟩
        rcases hmem_s₁ with ⟨k, hk1⟩
        have hk2 : (k, τ.1) ∈ w₂.segs := hsegs_eq ▸ hk1
        have hget_σ : ∀ (σ' : ValidAssignQ Q R₁) (hc' : _) (ha' : _)
            (hmem : (k, τ.1) ∈ (wordOfTriple Q R₁ hs₁ σ' p₁.1 hc' ha').segs),
            k.getLast? = some (Q.h (σ'.1 τ)) := by
          intro σ' hc' ha' hmem
          dsimp [wordOfTriple] at hmem
          rcases List.mem_map.1 hmem with ⟨⟨⟨k0, a0⟩, hm0⟩, _, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, hpeq⟩
          have hσ_a : σ'.1 τ = a0 := by
            have h1 := Classical.choose_spec (show ∃ p : R₁.paths, σ'.1 p = a0 from by
              rcases Finset.mem_image.1 ((splitHeadsAux_props (Finset.univ.image σ'.1) hs₁ []
                (fun _ h => by cases h)).1 (k0, a0) hm0).2.2.1 with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩)
            have h2 : Classical.choose _ = τ := Subtype.ext hpeq
            rw [← h2]; exact h1
          rw [hσ_a, List.getLast?_map,
            ((splitHeadsAux_props (Finset.univ.image σ'.1) hs₁ [] (fun _ h => by cases h)).1 (k0, a0) hm0).2.1]
          rfl
        have g1 := hget_σ σ₁ p₁.2.1 p₁.2.2.1 hk1
        have g2 := hget_σ σ₂ p₂.2.1 p₂.2.2.1 hk2
        rw [g1, Option.some.injEq] at g2
        exact Q.h.injective g2
      subst hσ_eq
      rfl
    · intro Psub
      exact ⟨(bwd Psub).1, Subtype.ext (bwd Psub).2⟩
  letI := (posPathsSet_finite Q).fintype
  have hcard_eq := Fintype.card_congr (Equiv.ofBijective fwd hbij)
  rw [hcard_eq, Set.ncard_eq_toFinset_card (PosPathsSet Q) (posPathsSet_finite Q)]
  exact (Set.toFinset_card (PosPathsSet Q)).symm

theorem validSegs_from_negPaths (Q : Heads.TypeQ adj) (P : List (Fin n))
    (hP : P ∈ NegPathsSet Q) :
    let revKb := splitKBlock Q.core P.reverse
    let tailK := revKb.1.reverse
    let prefP := revKb.2.reverse
    let segs := toSegs Q.core prefP
    tailK ≠ [] ∧ (∀ x ∈ tailK, x ∈ Q.core) ∧
    ValidSegs Q.core segs ∧ expandSegs segs ++ tailK = P ∧ 2 ≤ P.length := by
  rcases hP with ⟨i, j, hjne, hnd, hch, hh, hl⟩
  let revKb := splitKBlock Q.core P.reverse
  let tailK := revKb.1.reverse
  let prefP := revKb.2.reverse
  let segs := toSegs Q.core prefP
  have hlen2 : 2 ≤ P.length := by
    rcases P with _ | ⟨a, _ | ⟨b, bs⟩⟩
    · simp at hh
    · simp only [List.head?_singleton, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd (Q.h.injective (hh.symm.trans hl)) hjne
    · simp
  have hrev_app : revKb.1 ++ revKb.2 = P.reverse := splitKBlock_append Q.core P.reverse
  have happ : prefP ++ tailK = P := by
    have := congrArg List.reverse hrev_app
    simpa [prefP, tailK, List.reverse_append] using this
  have hrev_hd : P.reverse.head? = some (Q.h i) := by
    have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.head?_reverse (l := P), hl]
  have hrev_kb1_ne : revKb.1 ≠ [] := by
    intro h0
    have h2 := splitKBlock_snd_head Q.core P.reverse (Q.h i)
    rw [show (splitKBlock Q.core P.reverse).2 = revKb.2 from rfl] at h2
    have h1 : revKb.2 = P.reverse := by simpa [h0] using hrev_app
    rw [h1] at h2
    exact h2 hrev_hd (Q.head_mem_core i)
  have htail_ne : tailK ≠ [] := by simp [tailK, hrev_kb1_ne]
  have htail_core : ∀ x ∈ tailK, x ∈ Q.core := fun x hx =>
    splitKBlock_fst_mem Q.core P.reverse x (List.mem_reverse.1 hx)
  by_cases hpref : prefP = []
  · have hsegs_nil : segs = [] := by simp [segs, hpref, toSegs_nil]
    refine ⟨htail_ne, htail_core, ?_, ?_, hlen2⟩
    · intro p hp; have hp' : p ∈ segs := hp; rw [hsegs_nil] at hp'; cases hp'
    · change expandSegs segs ++ tailK = P
      rw [hsegs_nil, expandSegs, List.flatMap_nil, List.nil_append]
      simpa [hpref] using happ
  · have hpref_hd : ∀ z ∈ prefP.head?, z ∈ Q.core := fun z hz => by
      have hne_pr : prefP ≠ [] := hpref
      have heq : P.head? = prefP.head? := by
        rw [← happ, List.head?_append_of_ne_nil _ hne_pr]
      rw [← heq, hh, Option.mem_def, Option.some.injEq] at hz
      subst hz; exact Q.head_mem_core j
    have hpref_last : ∀ z ∈ prefP.getLast?, z ∉ Q.core := fun z hz => by
      have hne_rk2 : revKb.2 ≠ [] := by simp [prefP] at hpref; exact hpref
      have hhd_rk2 : revKb.2.head? = prefP.getLast? := by
        simpa [prefP, List.reverse_reverse] using List.head?_reverse (l := revKb.2)
      rw [← hhd_rk2] at hz
      exact splitKBlock_snd_head Q.core P.reverse z hz
    obtain ⟨hv, hexp⟩ := expandSegs_toSegs_of_ends_out Q.core prefP hpref_hd hpref_last
    exact ⟨htail_ne, htail_core, hv, by rw [hexp, happ], hlen2⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem denseQ_neg_bij (Q : Heads.TypeQ adj) :
    Fintype.card (Σ R : LRecQ Q, NegTripleQ Q R) = (NegPathsSet Q).ncard := by
  let NegSig := Σ R : LRecQ Q, NegTripleQ Q R
  let S := starContextOfTypeQ Q
  let fwd (t : NegSig) : { P : List (Fin n) // P ∈ NegPathsSet Q } :=
    let R := t.1
    let hs := t.2.1.1
    let σ := t.2.1.2
    let w := wordOfTriple Q R hs σ t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
    let P := w.expand
    have hP_nd : P.Nodup := w.expand_nodup
    have hP_ch : P.IsChain (subAdj adj Q.v) := w.expand_isChain_subAdj
    have hres_p := splitHeadsAux_props (Finset.univ.image σ.1) hs [] (fun _ hm => by cases hm)
    have hres2_ne : (splitHeadsAux (Finset.univ.image σ.1) [] hs).2 ≠ [] := by
      intro h0
      rw [hres_p.2.2] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨_, a, haF, hlast⟩
      · exact (allHeadSeqs_mem_iff hs).1 t.2.2.1 |>.1 h1
      · rcases Finset.mem_image.1 haF with ⟨p, _, rfl⟩
        exact t.2.2.2.2.2.1 p hlast
    have htc_ne : w.tailCore ≠ [] := by
      dsimp only [w, wordOfTriple]
      intro h0
      exact hres2_ne (List.map_eq_nil_iff.1 h0)
    have hP_mem : P ∈ NegPathsSet Q := by
      have hhs_ne : hs ≠ [] := (allHeadSeqs_mem_iff hs).1 t.2.2.1 |>.1
      have hhs_nd : hs.Nodup := (allHeadSeqs_mem_iff hs).1 t.2.2.1 |>.2
      have hhs_len2 : 2 ≤ hs.length := t.2.2.2.2.2.2
      obtain ⟨h0, hs0_tail, hs0⟩ := List.exists_cons_of_ne_nil hhs_ne
      have hfl_core := wordOfTriple_expand_eq Q R hs σ t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
      change w.segs.flatMap Prod.fst ++ w.tailCore = hs.map Q.h at hfl_core
      have hhead_exp : P.head? = some (Q.h h0) := by
        cases hs_eq : w.segs with
        | nil =>
          simp only [P, LinearWord.expand, hs_eq, expandSegs, List.flatMap_nil, List.nil_append]
          rw [hs_eq, List.flatMap_nil, List.nil_append] at hfl_core
          rw [hfl_core, hs0, List.map_cons, List.head?_cons]
        | cons seg0 segs' =>
          have hκ0_ne := w.segs_core_ne seg0 (by rw [hs_eq]; exact List.mem_cons_self)
          obtain ⟨u0, us0, hκ_eq⟩ := List.exists_cons_of_ne_nil hκ0_ne
          have hP_head : P.head? = some u0 := by
            simp [P, LinearWord.expand, hs_eq, expandSegs, hκ_eq]
          have hfl_head : (w.segs.flatMap Prod.fst ++ w.tailCore).head? = some u0 := by
            simp [hs_eq, hκ_eq]
          rw [hfl_core, hs0, List.map_cons, List.head?_cons, Option.some.injEq] at hfl_head
          rw [hP_head, hfl_head]
      let hL := hs.getLast hhs_ne
      have hlast_exp : P.getLast? = some (Q.h hL) := by
        have h1 : P.getLast? = w.tailCore.getLast? :=
          List.getLast?_append_of_ne_nil _ htc_ne
        have h2 : (w.segs.flatMap Prod.fst ++ w.tailCore).getLast? = w.tailCore.getLast? :=
          List.getLast?_append_of_ne_nil _ htc_ne
        rw [h1, ← h2, hfl_core, List.getLast?_map, List.getLast?_eq_some_getLast hhs_ne]; rfl
      have hne_0L : h0 ≠ hL := by
        intro heq
        have hget0 : hs[0]'(by omega) = h0 := by simp [hs0]
        have hgetL : hs[hs.length - 1]'(by omega) = hL := (List.getLast_eq_getElem hhs_ne).symm
        have hnd_inj := List.nodup_iff_injective_getElem.1 hhs_nd
        have hfin : (⟨0, by omega⟩ : Fin hs.length) = ⟨hs.length - 1, by omega⟩ :=
          hnd_inj (by simpa [hget0, hgetL] using heq)
        have hidx_eq : (0 : ℕ) = hs.length - 1 := congrArg (Fin.val : Fin hs.length → ℕ) hfin
        omega
      exact ⟨hL, h0, hne_0L, hP_nd, hP_ch, hhead_exp, hlast_exp⟩
    ⟨P, hP_mem⟩
  let bwd (Psub : { P : List (Fin n) // P ∈ NegPathsSet Q }) : { t : NegSig // (fwd t).1 = Psub.1 } :=
    let P := Psub.1
    have hP := Psub.2
    let revKb := splitKBlock Q.core P.reverse
    let tailK := revKb.1.reverse
    let prefP := revKb.2.reverse
    let segs := toSegs Q.core prefP
    have hvn := validSegs_from_negPaths Q P hP
    have htail_ne : tailK ≠ [] := hvn.1
    have htail_core : ∀ x ∈ tailK, x ∈ Q.core := hvn.2.1
    have hvs_v : ValidSegs Q.core segs := hvn.2.2.1
    have happ_P : expandSegs segs ++ tailK = P := hvn.2.2.2.1
    have hlen2_P : 2 ≤ P.length := hvn.2.2.2.2
    have hnd_P : P.Nodup := by rcases hP with ⟨i, j, _, hnd, _, _, _⟩; exact hnd
    have hnd_app : (expandSegs segs ++ tailK).Nodup := by rw [happ_P]; exact hnd_P
    have hnd_exp : (expandSegs segs).Nodup := (List.nodup_append.1 hnd_app).1
    have hpw_segs : (segs.map fun p => p.1 ++ p.2).Pairwise List.Disjoint :=
      (List.nodup_flatten.1 (by simpa [expandSegs, List.flatMap_def] using hnd_exp)).2
    have hsegs_disj : ∀ {i₁ i₂ : ℕ} (hi₁ : i₁ < segs.length) (hi₂ : i₂ < segs.length), i₁ ≠ i₂ →
        List.Disjoint (segs[i₁].1 ++ segs[i₁].2) (segs[i₂].1 ++ segs[i₂].2) := by
      intro i₁ i₂ hi₁ hi₂ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h := (List.pairwise_iff_getElem.1 hpw_segs) i₁ i₂ (by simpa using hi₁) (by simpa using hi₂) hlt
        rw [List.getElem_map, List.getElem_map] at h
        exact h
      · have h := ((List.pairwise_iff_getElem.1 hpw_segs) i₂ i₁ (by simpa using hi₂) (by simpa using hi₁) hgt).symm
        rw [List.getElem_map, List.getElem_map] at h
        exact h
    have hch_P : P.IsChain (subAdj adj Q.v) := by rcases hP with ⟨i, j, _, _, hch, _, _⟩; exact hch
    have hnotv_P : Q.v ∉ P := by
      rcases hP with ⟨i, j, _, _, hch, hh, _⟩
      exact not_mem_of_isChain_subAdj adj Q.v P hch (fun h hmem => by
        rw [hh, Option.mem_def, Option.some.injEq] at hmem; subst hmem; exact Q.hv j)
    have htail_nv : ∀ y ∈ tailK, y ∈ Q.core ∧ y ≠ Q.v := fun y hy =>
      ⟨htail_core y hy, fun heq => hnotv_P (happ_P ▸ List.mem_append_right _ (heq ▸ hy))⟩
    have hsegs_props : ∀ p ∈ segs, IsExteriorPath adj Q.core p.2 ∧
        (∃ i : Fin 4, ∃ z, p.2.head? = some z ∧ adj (Q.h i) z) ∧
        (∀ y ∈ p.1, y ∈ Q.core ∧ y ≠ Q.v) := by
      intro ⟨κ, τ⟩ hp
      have hv := hvs_v (κ, τ) hp
      have hsub_P : ∀ z ∈ κ ++ τ, z ∈ P := fun z hz => by
        rw [← happ_P, List.mem_append]; left
        rw [expandSegs, List.mem_flatMap]; exact ⟨(κ, τ), hp, hz⟩
      have hκτ_ch : (κ ++ τ).IsChain (subAdj adj Q.v) := by
        obtain ⟨a, b, hab⟩ := List.append_of_mem hp
        have hl : P = expandSegs a ++ (κ ++ τ) ++ (expandSegs b ++ tailK) := by
          rw [← happ_P, hab]; simp [expandSegs, List.append_assoc]
        rw [hl] at hch_P
        exact (isChain_of_append_sublist _ _ (isChain_of_append_sublist _ _ hch_P).1).2
      have hκτ_nd : (κ ++ τ).Nodup := by
        obtain ⟨a, b, hab⟩ := List.append_of_mem hp
        have hl : P = expandSegs a ++ (κ ++ τ) ++ (expandSegs b ++ tailK) := by
          rw [← happ_P, hab]; simp [expandSegs, List.append_assoc]
        rw [hl] at hnd_P
        exact (List.nodup_append.1 (List.nodup_append.1 hnd_P).1).2.1
      have hτ_ext : IsExteriorPath adj Q.core τ :=
        ⟨hv.2.2.1, (List.nodup_append.1 hκτ_nd).2.1,
         ((List.isChain_append.1 hκτ_ch).2.1).imp fun _ _ h => h.2.2, hv.2.2.2⟩
      have hκ_nv : ∀ y ∈ κ, y ∈ Q.core ∧ y ≠ Q.v := fun y hy =>
        ⟨hv.2.1 y hy, fun heq => hnotv_P (hsub_P y (List.mem_append_left _ hy) |> (heq ▸ ·))⟩
      have hhead_τ : ∃ i : Fin 4, ∃ z, τ.head? = some z ∧ adj (Q.h i) z := by
        let klast := κ.getLast hv.1
        have hkl_mem : klast ∈ κ := List.getLast_mem hv.1
        obtain ⟨i, hi⟩ := exists_headIdxQ_of_core Q (hκ_nv klast hkl_mem).1 (hκ_nv klast hkl_mem).2
        let z := τ.head hv.2.2.1
        have hadj := (List.isChain_append.1 hκτ_ch).2.2 klast
          (List.getLast?_eq_some_getLast hv.1) z (List.head?_eq_some_head hv.2.2.1)
        exact ⟨i, z, List.head?_eq_some_head hv.2.2.1, hi ▸ hadj.2.2⟩
      exact ⟨hτ_ext, hhead_τ, hκ_nv⟩
    have hdisj_snd : ((segs.map Prod.snd).toFinset : Set (List (Fin n))).Pairwise List.Disjoint := by
      intro τ₁ h₁ τ₂ h₂ hne
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at h₁ h₂
      obtain ⟨⟨κ₁, τ₁'⟩, hp1, rfl⟩ := h₁
      obtain ⟨⟨κ₂, τ₂'⟩, hp2, rfl⟩ := h₂
      obtain ⟨i₁, hi₁, hget1⟩ := List.mem_iff_getElem.1 hp1
      obtain ⟨i₂, hi₂, hget2⟩ := List.mem_iff_getElem.1 hp2
      have hij : i₁ ≠ i₂ := fun e => by subst e; rw [hget1] at hget2; exact hne (congrArg Prod.snd hget2)
      have hdisj_i : List.Disjoint (segs[i₁].1 ++ segs[i₁].2) (segs[i₂].1 ++ segs[i₂].2) :=
        hsegs_disj hi₁ hi₂ hij
      rw [hget1, hget2] at hdisj_i
      intro x hx1 hx2
      exact hdisj_i (List.mem_append_right _ hx1) (List.mem_append_right _ hx2)
    have hsnd_nd : (segs.map Prod.snd).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      have hi : i.1 < segs.length := by simpa using i.2
      have hj : j.1 < segs.length := by simpa using j.2
      have hij_ne : i.1 ≠ j.1 := fun e => hne (Fin.ext e)
      have hdisj_ij : List.Disjoint (segs[i.1].1 ++ segs[i.1].2) (segs[j.1].1 ++ segs[j.1].2) :=
        hsegs_disj hi hj hij_ne
      have hvi := hvs_v _ (List.getElem_mem hi)
      obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hvi.2.2.1
      have hz1 : z ∈ segs[i.1].2 := by rw [hz]; exact List.mem_cons_self
      have hz2 : z ∈ segs[j.1].2 := (by simpa using hij : segs[i.1].2 = segs[j.1].2) ▸ hz1
      exact hdisj_ij (List.mem_append_right _ hz1) (List.mem_append_right _ hz2)
    have hcard_le : (segs.map Prod.snd).toFinset.card ≤ 4 := by
      rw [List.toFinset_card_of_nodup hsnd_nd, List.length_map]
      have hflat_nd : (segs.map Prod.fst).flatten.Nodup :=
        (flatten_map_fst_perm_flatMap segs).nodup_iff.2 ((sublist_flatMap_fst_expandSegs segs).nodup hnd_exp)
      have hlen_le := length_le_flatten_of_ne_nil (segs.map Prod.fst) (fun κ hκ => by
        rcases List.mem_map.1 hκ with ⟨p, hp, rfl⟩; exact (hvs_v p hp).1)
      have hsub_fin : (segs.map Prod.fst).flatten.toFinset ⊆ Finset.univ.image Q.h := by
        intro x hx
        rw [List.mem_toFinset, List.mem_flatten] at hx
        obtain ⟨κ, hκ, hxk⟩ := hx
        rcases List.mem_map.1 hκ with ⟨p, hp, rfl⟩
        obtain ⟨i, hi⟩ := exists_headIdxQ_of_core Q ((hsegs_props p hp).2.2 x hxk).1
          ((hsegs_props p hp).2.2 x hxk).2
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩
      calc segs.length = (segs.map Prod.fst).length := (List.length_map _).symm
        _ ≤ (segs.map Prod.fst).flatten.length := hlen_le
        _ = (segs.map Prod.fst).flatten.toFinset.card := (List.toFinset_card_of_nodup hflat_nd).symm
        _ ≤ (Finset.univ.image Q.h).card := Finset.card_le_card hsub_fin
        _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
        _ = 4 := Fintype.card_fin 4
    let R : LRecQ Q :=
      ⟨(segs.map Prod.snd).toFinset, hcard_le, fun τ hτ => by
        rw [List.mem_toFinset, List.mem_map] at hτ
        rcases hτ with ⟨p, hp, rfl⟩
        exact ⟨(hsegs_props p hp).1, (hsegs_props p hp).2.1⟩, hdisj_snd⟩
    let segOf (τ : R.paths) : { p : List (Fin n) × List (Fin n) // p ∈ segs ∧ p.2 = τ.1 } :=
      have hex : ∃ p ∈ segs, p.2 = τ.1 := by
        have := τ.2; rwa [List.mem_toFinset, List.mem_map] at this
      ⟨Classical.choose hex, Classical.choose_spec hex⟩
    let σFun : R.paths → Fin 4 := fun τ =>
      let p := segOf τ
      headIdxValQ Q (p.1.1.getLast (hvs_v p.1 p.2.1).1)
    have hseg_unique : ∀ p ∈ segs, ∀ τ : R.paths, p.2 = τ.1 → (segOf τ).1 = p := by
      intro p hp τ hτ
      obtain ⟨i₁, hi₁, hg1⟩ := List.mem_iff_getElem.1 hp
      obtain ⟨i₂, hi₂, hg2⟩ := List.mem_iff_getElem.1 (segOf τ).2.1
      have hnd_inj := List.nodup_iff_injective_getElem.1 hsnd_nd
      have hfin : (⟨i₁, by simpa using hi₁⟩ : Fin (segs.map Prod.snd).length) =
          ⟨i₂, by simpa using hi₂⟩ := hnd_inj (by
        simp only [List.getElem_map]
        rw [hg1, hg2, hτ, (segOf τ).2.2])
      have hij : i₁ = i₂ := congrArg (Fin.val : Fin (segs.map Prod.snd).length → ℕ) hfin
      subst hij
      exact hg2.symm.trans hg1
    have hσ_of_seg : ∀ p (hp : p ∈ segs) (τ : R.paths), p.2 = τ.1 →
        σFun τ = headIdxValQ Q (p.1.getLast (hvs_v p hp).1) := by
      intro p hp τ hτ
      exact congrArg (headIdxValQ Q) (getLast_eq_of_eq (congrArg Prod.fst (hseg_unique p hp τ hτ)) _ _)
    have hσ_inj : Function.Injective σFun := by
      intro τ₁ τ₂ heq
      let p₁ := segOf τ₁; let p₂ := segOf τ₂
      have hk1 := (hsegs_props p₁.1 p₁.2.1).2.2 _ (List.getLast_mem (hvs_v p₁.1 p₁.2.1).1)
      have hk2 := (hsegs_props p₂.1 p₂.2.1).2.2 _ (List.getLast_mem (hvs_v p₂.1 p₂.2.1).1)
      have hlast_eq : p₁.1.1.getLast (hvs_v p₁.1 p₁.2.1).1 = p₂.1.1.getLast (hvs_v p₂.1 p₂.2.1).1 := by
        rw [← headIdxValQ_spec Q hk1.1 hk1.2, ← headIdxValQ_spec Q hk2.1 hk2.2]
        exact congrArg Q.h heq
      obtain ⟨i₁, hi₁, hget1⟩ := List.mem_iff_getElem.1 p₁.2.1
      obtain ⟨i₂, hi₂, hget2⟩ := List.mem_iff_getElem.1 p₂.2.1
      have hij : i₁ = i₂ := by
        by_contra hne
        have hdisj_ij : List.Disjoint (segs[i₁].1 ++ segs[i₁].2) (segs[i₂].1 ++ segs[i₂].2) :=
          hsegs_disj hi₁ hi₂ hne
        rw [hget1, hget2] at hdisj_ij
        exact hdisj_ij (List.mem_append_left _ (List.getLast_mem (hvs_v p₁.1 p₁.2.1).1))
          (hlast_eq ▸ List.mem_append_left _ (List.getLast_mem (hvs_v p₂.1 p₂.2.1).1))
      apply Subtype.ext
      subst hij
      rw [← p₁.2.2, ← p₂.2.2, ← hget1, ← hget2]
    have hσ_adj : ∀ τ : R.paths, adj (Q.h (σFun τ)) (τ.1.head (R.valid τ.1 τ.2).1.1) := by
      intro τ
      let p := segOf τ
      have hk := (hsegs_props p.1 p.2.1).2.2 _ (List.getLast_mem (hvs_v p.1 p.2.1).1)
      have hqh : Q.h (σFun τ) = p.1.1.getLast (hvs_v p.1 p.2.1).1 := headIdxValQ_spec Q hk.1 hk.2
      rw [hqh]
      have hκτ_ch : (p.1.1 ++ p.1.2).IsChain (subAdj adj Q.v) := by
        obtain ⟨a, b, hab⟩ := List.append_of_mem p.2.1
        have hl : P = expandSegs a ++ (p.1.1 ++ p.1.2) ++ (expandSegs b ++ tailK) := by
          have hexp_hab := congrArg expandSegs hab
          rw [← happ_P, hexp_hab]; simp [expandSegs, List.append_assoc]
        rw [hl] at hch_P
        exact (isChain_of_append_sublist _ _ (isChain_of_append_sublist _ _ hch_P).1).2
      have hne2 := (hvs_v p.1 p.2.1).2.2.1
      have hadj := (List.isChain_append.1 hκτ_ch).2.2 _ (List.getLast?_eq_some_getLast (hvs_v p.1 p.2.1).1)
        _ (List.head?_eq_some_head hne2)
      simpa [p.2.2] using hadj.2.2
    let σ : ValidAssignQ Q R := ⟨σFun, hσ_inj, hσ_adj⟩
    let hs : List (Fin 4) := (segs.flatMap Prod.fst ++ tailK).map (headIdxValQ Q)
    have hflat_sub : (segs.flatMap Prod.fst ++ tailK).Sublist P := by
      rw [← happ_P]
      exact List.Sublist.append (sublist_flatMap_fst_expandSegs segs) (List.Sublist.refl tailK)
    have hmem_core_all : ∀ z ∈ (segs.flatMap Prod.fst ++ tailK), z ∈ Q.core ∧ z ≠ Q.v := fun z hz => by
      rcases List.mem_append.1 hz with hz1 | hz2
      · rcases List.mem_flatMap.1 hz1 with ⟨q, hq, hzq⟩; exact (hsegs_props q hq).2.2 z hzq
      · exact htail_nv z hz2
    have hhs_mem : hs ∈ allHeadSeqs := by
      rw [allHeadSeqs_mem_iff]
      refine ⟨?_, ?_⟩
      · simp [hs, htail_ne]
      · have hnd_f : (segs.flatMap Prod.fst ++ tailK).Nodup := hflat_sub.nodup hnd_P
        rw [List.nodup_iff_injective_getElem] at hnd_f ⊢
        intro i j hij
        have hi : i.1 < (segs.flatMap Prod.fst ++ tailK).length := by simpa [hs] using i.2
        have hj : j.1 < (segs.flatMap Prod.fst ++ tailK).length := by simpa [hs] using j.2
        have h1 := hmem_core_all _ (List.getElem_mem hi)
        have h2 := hmem_core_all _ (List.getElem_mem hj)
        have hval := congrArg Q.h (by simpa only [hs, List.getElem_map] using hij)
        rw [headIdxValQ_spec Q h1.1 h1.2, headIdxValQ_spec Q h2.1 h2.2] at hval
        have hfin : (⟨i.1, hi⟩ : Fin (segs.flatMap Prod.fst ++ tailK).length) = ⟨j.1, hj⟩ := hnd_f hval
        exact Fin.ext (congrArg (Fin.val : Fin (segs.flatMap Prod.fst ++ tailK).length → ℕ) hfin)
    let F : Finset (Fin 4) := Finset.univ.image σ.1
    let seg4 : List (List (Fin 4) × Fin 4) := segs.attach.map fun ⟨p, hp⟩ =>
      (p.1.map (headIdxValQ Q), headIdxValQ Q (p.1.getLast (hvs_v p hp).1))
    let tail4 : List (Fin 4) := tailK.map (headIdxValQ Q)
    have hseg4_props : ∀ q ∈ seg4, q.1 ≠ [] ∧ q.1.getLast? = some q.2 ∧ q.2 ∈ F ∧
        ∀ x ∈ q.1.dropLast, x ∉ F := by
      intro q hq
      rcases List.mem_map.1 hq with ⟨⟨p, hp⟩, _, rfl⟩
      dsimp only
      have hpv := hvs_v p hp
      refine ⟨by simp [hpv.1], ?_, ?_, ?_⟩
      · rw [List.getLast?_map, List.getLast?_eq_some_getLast hpv.1]; rfl
      · let τp : R.paths := ⟨p.2, List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩)⟩
        rw [← hσ_of_seg p hp τp rfl]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ τp)
      · intro x hx
        rw [dropLast_map_eq, List.mem_map] at hx
        rcases hx with ⟨y, hy_drop, rfl⟩
        rintro hmemF
        rcases Finset.mem_image.1 hmemF with ⟨τ', _, heqσ⟩
        let p' := segOf τ'
        have hy_mem : y ∈ p.1 := mem_of_mem_dropLast hy_drop
        have hk_y := (hsegs_props p hp).2.2 y hy_mem
        have hk_p' := (hsegs_props p'.1 p'.2.1).2.2 _ (List.getLast_mem (hvs_v p'.1 p'.2.1).1)
        have hyeq : p'.1.1.getLast (hvs_v p'.1 p'.2.1).1 = y := by
          rw [← headIdxValQ_spec Q hk_p'.1 hk_p'.2, ← headIdxValQ_spec Q hk_y.1 hk_y.2]
          exact congrArg Q.h heqσ
        obtain ⟨i₁, hi₁, hg1⟩ := List.mem_iff_getElem.1 hp
        obtain ⟨i₂, hi₂, hg2⟩ := List.mem_iff_getElem.1 p'.2.1
        by_cases hij : i₁ = i₂
        · subst hij
          have hp_eq : p'.1 = p := hg2.symm.trans hg1
          have hyeq' : p.1.getLast (hvs_v p hp).1 = y :=
            (getLast_eq_of_eq (congrArg Prod.fst hp_eq) _ _).symm.trans hyeq
          have hnd_p1 : p.1.Nodup := by
            obtain ⟨a, b, hab⟩ := List.append_of_mem hp
            have hP_eq : P = expandSegs a ++ (p.1 ++ p.2) ++ (expandSegs b ++ tailK) := by
              rw [← happ_P, hab]; simp [expandSegs, List.append_assoc]
            have h1 : (expandSegs a ++ (p.1 ++ p.2) ++ (expandSegs b ++ tailK)).Nodup := by rw [← hP_eq]; exact hnd_P
            exact ((List.nodup_append.1 (List.nodup_append.1 h1).1).2.1 |> List.nodup_append.1).1
          rw [show p.1 = p.1.dropLast ++ [p.1.getLast (hvs_v p hp).1] from
            (List.dropLast_concat_getLast (hvs_v p hp).1).symm] at hnd_p1
          exact (List.nodup_append.1 hnd_p1).2.2 y hy_drop _ (List.mem_singleton_self _) hyeq'.symm
        · have hdisj_ij : List.Disjoint (segs[i₁].1 ++ segs[i₁].2) (segs[i₂].1 ++ segs[i₂].2) :=
            hsegs_disj hi₁ hi₂ hij
          rw [hg1, hg2] at hdisj_ij
          exact hdisj_ij (List.mem_append_left _ hy_mem)
            (hyeq ▸ List.mem_append_left _ (List.getLast_mem (hvs_v p'.1 p'.2.1).1))
    have htail4_notin : ∀ x ∈ tail4, x ∉ F := by
      intro x hx hmemF
      rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.1 hmemF with ⟨τ', _, heqσ⟩
      let p' := segOf τ'
      have hk_y := htail_nv y hy
      have hk_p' := (hsegs_props p'.1 p'.2.1).2.2 _ (List.getLast_mem (hvs_v p'.1 p'.2.1).1)
      have hyeq : p'.1.1.getLast (hvs_v p'.1 p'.2.1).1 = y := by
        rw [← headIdxValQ_spec Q hk_p'.1 hk_p'.2, ← headIdxValQ_spec Q hk_y.1 hk_y.2]
        exact congrArg Q.h heqσ
      have hmem_exp : p'.1.1.getLast (hvs_v p'.1 p'.2.1).1 ∈ expandSegs segs := by
        rw [expandSegs, List.mem_flatMap]
        exact ⟨p'.1, p'.2.1, List.mem_append_left _ (List.getLast_mem (hvs_v p'.1 p'.2.1).1)⟩
      exact (List.nodup_append.1 hnd_app).2.2 _ hmem_exp y hy hyeq
    have hsplit_eq : splitHeadsAux F [] hs = (seg4, tail4) := by
      have hfl4 : seg4.flatMap (·.1) ++ tail4 = hs := by
        simp only [seg4, tail4, hs, List.map_append]
        congr 1
        rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
        exact congrArg List.flatten
          (map_attach_eq_map segs _ (fun p => List.map (headIdxValQ Q) p.1) (fun _ _ => rfl))
      have h := splitHeadsAux_eq_of_segs F seg4 tail4 [] hseg4_props htail4_notin
      rw [hfl4] at h
      cases hseg4_c : seg4 with
      | nil => rw [hseg4_c] at h; simpa using h
      | cons hd tl => rw [hseg4_c] at h; simpa using h
    have hchain_hs : stepChainQ Q R σFun hs := by
      refine stepChainQ_of_split Q R σFun hs ?_ ?_ ?_ ?_
      · rw [hsplit_eq]; intro q hq
        rcases List.mem_map.1 hq with ⟨⟨p, hp⟩, _, rfl⟩
        have hk_ch : p.1.IsChain (subAdj adj Q.v) := by
          obtain ⟨a, b, hab⟩ := List.append_of_mem hp
          have hl : P = expandSegs a ++ (p.1 ++ p.2) ++ (expandSegs b ++ tailK) := by
            rw [← happ_P, hab]; simp [expandSegs, List.append_assoc]
          rw [hl] at hch_P
          exact (isChain_of_append_sublist _ _ (isChain_of_append_sublist _ _ (isChain_of_append_sublist _ _ hch_P).1).2).1
        rw [List.isChain_iff_getElem] at hk_ch ⊢
        intro k hk
        simp only [List.length_map] at hk
        simp only [List.getElem_map]
        have h1 := (hsegs_props p hp).2.2 _ (List.getElem_mem (by omega : k < p.1.length))
        have h2 := (hsegs_props p hp).2.2 _ (List.getElem_mem (by omega : k + 1 < p.1.length))
        rw [headIdxValQ_spec Q h1.1 h1.2, headIdxValQ_spec Q h2.1 h2.2]
        exact (hk_ch k hk).2.2
      · rw [hsplit_eq]
        have htk_ch : tailK.IsChain (subAdj adj Q.v) := by
          rw [← happ_P] at hch_P
          exact (isChain_of_append_sublist _ _ hch_P).2
        rw [List.isChain_iff_getElem] at htk_ch ⊢
        intro k hk
        simp only [tail4, List.length_map] at hk
        simp only [tail4, List.getElem_map]
        have h1 := htail_nv _ (List.getElem_mem (by omega : k < tailK.length))
        have h2 := htail_nv _ (List.getElem_mem (by omega : k + 1 < tailK.length))
        rw [headIdxValQ_spec Q h1.1 h1.2, headIdxValQ_spec Q h2.1 h2.2]
        exact (htk_ch k hk).2.2
      · rw [hsplit_eq]; intro ⟨q₁, q₂⟩ hzm
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hzm
        have hseg4_len : seg4.length = segs.length := by simp [seg4]
        simp only [List.length_zip, List.length_tail, hseg4_len] at hidx
        have hi1 : idx < segs.length := by omega
        have hi2 : idx + 1 < segs.length := by omega
        have hp1 := List.getElem_mem hi1; have hp2 := List.getElem_mem hi2
        let s1 := segs[idx]'hi1; let s2 := segs[idx + 1]'hi2
        have hq1 : q₁ = (s1.1.map (headIdxValQ Q), headIdxValQ Q (s1.1.getLast (hvs_v s1 hp1).1)) := by
          simpa [seg4, List.getElem_zip, List.getElem_map, List.getElem_attach] using (congrArg Prod.fst hget).symm
        have hq2 : q₂ = (s2.1.map (headIdxValQ Q), headIdxValQ Q (s2.1.getLast (hvs_v s2 hp2).1)) := by
          simpa [seg4, List.getElem_zip, List.getElem_tail, List.getElem_map, List.getElem_attach] using (congrArg Prod.snd hget).symm
        let τ1 : R.paths := ⟨s1.2, List.mem_toFinset.2 (List.mem_map.2 ⟨s1, hp1, rfl⟩)⟩
        have hσ1 : σFun τ1 = q₁.2 := by rw [hq1]; exact hσ_of_seg s1 hp1 τ1 rfl
        obtain ⟨b0, bs0, hb0⟩ := List.exists_cons_of_ne_nil (hvs_v s2 hp2).1
        let b := headIdxValQ Q b0
        have hb_head : q₂.1.head? = some b := by rw [hq2]; dsimp only; rw [hb0]; simp [b]
        refine ⟨τ1, hσ1, b, hb_head, ?_⟩
        have hb0_nv := (hsegs_props s2 hp2).2.2 b0 (by rw [hb0]; exact List.mem_cons_self)
        rw [headIdxValQ_spec Q hb0_nv.1 hb0_nv.2]
        have hs_drop : segs = segs.take idx ++ s1 :: s2 :: segs.drop (idx + 2) := by
          have h1 := List.take_append_drop idx segs
          rw [List.drop_eq_getElem_cons hi1, List.drop_eq_getElem_cons hi2] at h1
          exact h1.symm
        have hP_eq : P = expandSegs (segs.take idx) ++ ((s1.1 ++ s1.2) ++ (s2.1 ++ s2.2)) ++
            (expandSegs (segs.drop (idx + 2)) ++ tailK) := by
          have hexp_drop := congrArg expandSegs hs_drop
          rw [← happ_P, hexp_drop]; simp [expandSegs, List.append_assoc]
        rw [hP_eq] at hch_P
        have hmid := (isChain_of_append_sublist _ _ (isChain_of_append_sublist _ _ hch_P).1).2
        have hlink := (List.isChain_append.1 hmid).2.2 (s1.2.getLast (hvs_v s1 hp1).2.2.1)
          (by rw [List.getLast?_append_of_ne_nil _ (hvs_v s1 hp1).2.2.1,
            List.getLast?_eq_some_getLast (hvs_v s1 hp1).2.2.1]; exact Option.mem_def.2 rfl) b0 (by simp [hb0])
        exact hlink.2.2
      · rw [hsplit_eq]; intro hne_t q hq
        obtain ⟨pref, pL, hpL_eq⟩ : ∃ pref pL, segs = pref ++ [pL] := by
          have hne_s : segs ≠ [] := by
            intro h0
            have hnil : seg4 = [] := List.eq_nil_of_length_eq_zero (by simp [seg4, h0])
            rw [hnil] at hq
            simp at hq
          exact ⟨segs.dropLast, segs.getLast hne_s, (List.dropLast_concat_getLast hne_s).symm⟩
        have hpL_mem : pL ∈ segs := by rw [hpL_eq]; simp
        have hlast_s4 : seg4.getLast? = some (pL.1.map (headIdxValQ Q), headIdxValQ Q (pL.1.getLast (hvs_v pL hpL_mem).1)) := by
          have hne_s4 : seg4 ≠ [] := by simp [seg4, hpL_eq]
          rw [List.getLast?_eq_some_getLast hne_s4, List.getLast_eq_getElem hne_s4]
          simp [seg4, hpL_eq, List.getElem_map, List.getElem_attach]
        rw [hlast_s4, Option.mem_def, Option.some.injEq] at hq
        subst hq
        let τL : R.paths := ⟨pL.2, List.mem_toFinset.2 (List.mem_map.2 ⟨pL, hpL_mem, rfl⟩)⟩
        have hσL : σFun τL = headIdxValQ Q (pL.1.getLast (hvs_v pL hpL_mem).1) :=
          hσ_of_seg pL hpL_mem τL rfl
        obtain ⟨b0, bs0, hb0⟩ := List.exists_cons_of_ne_nil htail_ne
        let b := headIdxValQ Q b0
        have hb_head : tail4.head? = some b := by simp [tail4, hb0, b]
        refine ⟨τL, hσL, b, hb_head, ?_⟩
        have hb0_nv := htail_nv b0 (by rw [hb0]; exact List.mem_cons_self)
        rw [headIdxValQ_spec Q hb0_nv.1 hb0_nv.2]
        have hP_eq : P = expandSegs pref ++ ((pL.1 ++ pL.2) ++ tailK) := by
          rw [← happ_P, hpL_eq]; simp [expandSegs, List.append_assoc]
        rw [hP_eq] at hch_P
        have hmid := (isChain_of_append_sublist _ _ hch_P).2
        have hlink := (List.isChain_append.1 hmid).2.2 (pL.2.getLast (hvs_v pL hpL_mem).2.2.1)
          (by rw [List.getLast?_append_of_ne_nil _ (hvs_v pL hpL_mem).2.2.1,
            List.getLast?_eq_some_getLast (hvs_v pL hpL_mem).2.2.1]; exact Option.mem_def.2 rfl) b0 (by simp [hb0])
        exact hlink.2.2
    have hall_hs : ∀ τ : R.paths, σFun τ ∈ hs := fun τ => by
      let p := segOf τ
      have hk_in : p.1.1.getLast (hvs_v p.1 p.2.1).1 ∈ segs.flatMap Prod.fst ++ tailK :=
        List.mem_append_left _ (List.mem_flatMap.2 ⟨p.1, p.2.1, List.getLast_mem (hvs_v p.1 p.2.1).1⟩)
      exact List.mem_map.2 ⟨_, hk_in, rfl⟩
    have hnotlast_hs : ∀ τ : R.paths, hs.getLast? ≠ some (σFun τ) := fun τ heq => by
      have hlast_hs : hs.getLast? = some (headIdxValQ Q (tailK.getLast htail_ne)) := by
        rw [show hs = (segs.flatMap Prod.fst ++ tailK).map (headIdxValQ Q) from rfl,
          List.getLast?_map, List.getLast?_append_of_ne_nil _ htail_ne,
          List.getLast?_eq_some_getLast htail_ne]; rfl
      rw [hlast_hs, Option.some.injEq] at heq
      exact htail4_notin _ (List.mem_map.2 ⟨_, List.getLast_mem htail_ne, rfl⟩)
        (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ τ))
    have hlen2_hs : 2 ≤ hs.length := by
      rcases hP with ⟨i, j, hij, _, _, hh, hl⟩
      cases htc : tailK with
      | nil => exact absurd htc htail_ne
      | cons t ts =>
        by_cases hs_e : segs = []
        · have heq : tailK = P := by simpa [hs_e, expandSegs] using happ_P
          simpa [hs, hs_e, heq] using hlen2_P
        · obtain ⟨s0, rest0, hs0⟩ := List.exists_cons_of_ne_nil hs_e
          have hs0_len := List.length_pos_of_ne_nil (hvs_v s0 (by rw [hs0]; exact List.mem_cons_self)).1
          have ht_len := List.length_pos_of_ne_nil htail_ne
          simp only [hs, List.length_map, List.length_append, hs0, List.flatMap_cons, List.length_append]
          omega
    have hfwd_eq : (fwd ⟨R, ⟨⟨hs, σ⟩, hhs_mem, hchain_hs, hall_hs, hnotlast_hs, hlen2_hs⟩⟩).1 = P := by
      let w := wordOfTriple Q R hs σ hhs_mem hchain_hs hall_hs
      have hsegs_eq : w.segs = segs := by
        have hres1 : (splitHeadsAux F [] hs).1 = seg4 := congrArg Prod.fst hsplit_eq
        have hlen_res : (splitHeadsAux F [] hs).1.length = segs.length := by rw [hres1]; simp [seg4]
        have hlen : w.segs.length = segs.length := by
          dsimp only [w, wordOfTriple]; simpa [F] using hlen_res
        refine List.ext_getElem hlen fun idx hi1 hi2 => ?_
        have hi_res : idx < (splitHeadsAux F [] hs).1.length := hlen_res.symm ▸ hi2
        have hp_i : segs[idx]'hi2 ∈ segs := List.getElem_mem hi2
        have hget_res : (splitHeadsAux F [] hs).1[idx]'hi_res =
            ((segs[idx]'hi2).1.map (headIdxValQ Q),
              headIdxValQ Q ((segs[idx]'hi2).1.getLast (hvs_v _ hp_i).1)) := by
          have h1 := getElem_eq_of_eq hres1 hi_res (by simpa [seg4] using hi2)
          simpa [seg4, List.getElem_map, List.getElem_attach] using h1
        obtain ⟨hseg1, τ, hτ_val, hτ_σ⟩ := wordOfTriple_segs_getElem Q R hs σ hhs_mem hchain_hs hall_hs idx hi1 hi_res
        refine Prod.ext ?_ ?_
        · rw [hseg1, hget_res]
          dsimp only
          rw [List.map_map]
          exact map_eq_self_of_forall fun y hy => by
            have hy_nv := (hsegs_props _ hp_i).2.2 y hy
            exact headIdxValQ_spec Q hy_nv.1 hy_nv.2
        · let τi : R.paths := ⟨(segs[idx]'hi2).2, List.mem_toFinset.2 (List.mem_map.2 ⟨_, hp_i, rfl⟩)⟩
          have hσ_τi : σ.1 τi = ((splitHeadsAux F [] hs).1[idx]'hi_res).2 := by
            rw [hget_res]; exact hσ_of_seg _ hp_i τi rfl
          have hτ_eq : τ = τi := σ.2.1 (hτ_σ.trans hσ_τi.symm)
          rw [← hτ_val, hτ_eq]
      have htail_eq : w.tailCore = tailK := by
        dsimp only [w, wordOfTriple]
        change (splitHeadsAux F [] hs).2.map Q.h = tailK
        rw [hsplit_eq]
        simp only [tail4, List.map_map]
        exact map_eq_self_of_forall fun y hy => by
          have hyn := htail_nv y hy
          exact headIdxValQ_spec Q hyn.1 hyn.2
      change expandSegs w.segs ++ w.tailCore = P
      rw [hsegs_eq, htail_eq, happ_P]
    ⟨⟨R, ⟨⟨hs, σ⟩, hhs_mem, hchain_hs, hall_hs, hnotlast_hs, hlen2_hs⟩⟩, hfwd_eq⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · intro t₁ t₂ heq
      have hP_eq : (fwd t₁).1 = (fwd t₂).1 := congrArg Subtype.val heq
      let w₁ := wordOfTriple Q t₁.1 t₁.2.1.1 t₁.2.1.2 t₁.2.2.1 t₁.2.2.2.1 t₁.2.2.2.2.1
      let w₂ := wordOfTriple Q t₂.1 t₂.2.1.1 t₂.2.1.2 t₂.2.2.1 t₂.2.2.2.1 t₂.2.2.2.2.1
      have htc_ne1 : w₁.tailCore ≠ [] := by
        intro h0
        have hres2 : (splitHeadsAux (Finset.univ.image t₁.2.1.2.1) [] t₁.2.1.1).2 = [] := by
          cases h' : (splitHeadsAux (Finset.univ.image t₁.2.1.2.1) [] t₁.2.1.1).2 <;> simp_all [w₁, wordOfTriple]
        rw [(splitHeadsAux_props _ _ [] (fun _ h => by cases h)).2.2] at hres2
        rcases hres2 with ⟨h1, _⟩ | ⟨_, a, haF, hlast⟩
        · exact (allHeadSeqs_mem_iff _).1 t₁.2.2.1 |>.1 h1
        · rcases Finset.mem_image.1 haF with ⟨p, _, rfl⟩
          exact t₁.2.2.2.2.2.1 p hlast
      have htc_ne2 : w₂.tailCore ≠ [] := by
        intro h0
        have hres2 : (splitHeadsAux (Finset.univ.image t₂.2.1.2.1) [] t₂.2.1.1).2 = [] := by
          cases h' : (splitHeadsAux (Finset.univ.image t₂.2.1.2.1) [] t₂.2.1.1).2 <;> simp_all [w₂, wordOfTriple]
        rw [(splitHeadsAux_props _ _ [] (fun _ h => by cases h)).2.2] at hres2
        rcases hres2 with ⟨h1, _⟩ | ⟨_, a, haF, hlast⟩
        · exact (allHeadSeqs_mem_iff _).1 t₂.2.2.1 |>.1 h1
        · rcases Finset.mem_image.1 haF with ⟨p, _, rfl⟩
          exact t₂.2.2.2.2.2.1 p hlast
      have hv_segs : ∀ {R : LRecQ Q} (w : LinearWord adj (starContextOfTypeQ Q)
          ⟨R.paths, R.card_le, fun p hp => (R.valid p hp).1, R.disjoint⟩), ValidSegs Q.core w.segs := by
        intro R w p hp
        have htok : (w.segs.map Prod.snd).toFinset = R.paths := w.tokens_eq
        have hr : p.2 ∈ R.paths := by rw [← htok, List.mem_toFinset]; exact List.mem_map.2 ⟨p, hp, rfl⟩
        have hc := w.core_heads p.1 (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩))
        have ho := (R.valid p.2 hr).1
        exact ⟨w.segs_core_ne p hp, fun x hx => (hc.1 x hx).1, ho.1, ho.2.2.2⟩
      have htc_core : ∀ {R : LRecQ Q} (w : LinearWord adj (starContextOfTypeQ Q)
          ⟨R.paths, R.card_le, fun p hp => (R.valid p hp).1, R.disjoint⟩), ∀ x ∈ w.tailCore, x ∈ Q.core :=
        fun w x hx => ((w.core_heads w.tailCore List.mem_cons_self).1 x hx).1
      have hts1 := toSegs_expandSegs_append_K Q.core w₁.segs w₁.tailCore (hv_segs w₁) (htc_core w₁)
      have hts2 := toSegs_expandSegs_append_K Q.core w₂.segs w₂.tailCore (hv_segs w₂) (htc_core w₂)
      have hP_eq' : expandSegs w₁.segs ++ w₁.tailCore = expandSegs w₂.segs ++ w₂.tailCore := hP_eq
      rw [if_neg htc_ne1] at hts1
      rw [if_neg htc_ne2] at hts2
      have hto_eq : w₁.segs ++ [(w₁.tailCore, [])] = w₂.segs ++ [(w₂.tailCore, [])] := by
        rw [← hts1, ← hts2, hP_eq']
      have hlen_eq : w₁.segs.length = w₂.segs.length := by
        have := congrArg List.length hto_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hsegs_eq : w₁.segs = w₂.segs := by
        have := congrArg (List.take w₁.segs.length) hto_eq
        simpa [hlen_eq] using this
      have htc_eq : w₁.tailCore = w₂.tailCore := by
        have := congrArg (List.drop w₁.segs.length) hto_eq
        simpa [hlen_eq] using this
      have hR_eq : t₁.1 = t₂.1 := lrecQ_ext (by
        have htok1 : (w₁.segs.map Prod.snd).toFinset = t₁.1.paths := w₁.tokens_eq
        have htok2 : (w₂.segs.map Prod.snd).toFinset = t₂.1.paths := w₂.tokens_eq
        rw [← htok1, ← htok2, hsegs_eq])
      have hhs_eq : t₁.2.1.1 = t₂.2.1.1 := by
        have hfl1 := wordOfTriple_expand_eq Q t₁.1 t₁.2.1.1 t₁.2.1.2 t₁.2.2.1 t₁.2.2.2.1 t₁.2.2.2.2.1
        have hfl2 := wordOfTriple_expand_eq Q t₂.1 t₂.2.1.1 t₂.2.1.2 t₂.2.2.1 t₂.2.2.2.1 t₂.2.2.2.2.1
        change w₁.segs.flatMap Prod.fst ++ w₁.tailCore = t₁.2.1.1.map Q.h at hfl1
        change w₂.segs.flatMap Prod.fst ++ w₂.tailCore = t₂.2.1.1.map Q.h at hfl2
        rw [← hsegs_eq, ← htc_eq, hfl1] at hfl2
        exact List.map_injective_iff.2 Q.h.injective hfl2
      rcases t₁ with ⟨R₁, ⟨⟨hs₁, σ₁⟩, p₁⟩⟩
      rcases t₂ with ⟨R₂, ⟨⟨hs₂, σ₂⟩, p₂⟩⟩
      dsimp at hR_eq hhs_eq
      subst hR_eq; subst hhs_eq
      have hσ_eq : σ₁ = σ₂ := by
        apply Subtype.ext; funext τ
        have hmem_s₁ : ∃ k, (k, τ.1) ∈ w₁.segs := by
          have : τ.1 ∈ w₁.segs.map Prod.snd := by rw [← List.mem_toFinset, w₁.tokens_eq]; exact τ.2
          rcases List.mem_map.1 this with ⟨⟨k, b⟩, hkb, rfl⟩; exact ⟨k, hkb⟩
        rcases hmem_s₁ with ⟨k, hk1⟩
        have hk2 : (k, τ.1) ∈ w₂.segs := hsegs_eq ▸ hk1
        have hget_σ : ∀ (σ' : ValidAssignQ Q R₁) (hc' : _) (ha' : _)
            (hmem : (k, τ.1) ∈ (wordOfTriple Q R₁ hs₁ σ' p₁.1 hc' ha').segs),
            k.getLast? = some (Q.h (σ'.1 τ)) := by
          intro σ' hc' ha' hmem
          dsimp [wordOfTriple] at hmem
          rcases List.mem_map.1 hmem with ⟨⟨⟨k0, a0⟩, hm0⟩, _, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, hpeq⟩
          have hσ_a : σ'.1 τ = a0 := by
            have h1 := Classical.choose_spec (show ∃ p : R₁.paths, σ'.1 p = a0 from by
              rcases Finset.mem_image.1 ((splitHeadsAux_props (Finset.univ.image σ'.1) hs₁ []
                (fun _ h => by cases h)).1 (k0, a0) hm0).2.2.1 with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩)
            have h2 : Classical.choose _ = τ := Subtype.ext hpeq
            rw [← h2]; exact h1
          rw [hσ_a, List.getLast?_map,
            ((splitHeadsAux_props (Finset.univ.image σ'.1) hs₁ [] (fun _ h => by cases h)).1 (k0, a0) hm0).2.1]
          rfl
        have g1 := hget_σ σ₁ p₁.2.1 p₁.2.2.1 hk1
        have g2 := hget_σ σ₂ p₂.2.1 p₂.2.2.1 hk2
        rw [g1, Option.some.injEq] at g2
        exact Q.h.injective g2
      subst hσ_eq
      rfl
    · intro Psub; exact ⟨(bwd Psub).1, Subtype.ext (bwd Psub).2⟩
  letI := (negPathsSet_finite Q).fintype
  have hcard_eq := Fintype.card_congr (Equiv.ofBijective fwd hbij)
  rw [hcard_eq, Set.ncard_eq_toFinset_card (NegPathsSet Q) (negPathsSet_finite Q)]
  exact (Set.toFinset_card (NegPathsSet Q)).symm

end StarGainBridgeQ

end OMA.Reid.Four.DenseQ

namespace OMA.Reid.Four.DenseQ

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid OMA.Reid.Four

open OMA.Reid.Four.DenseQKernel OMA.Reid.Four.DenseQReplay

open OMA.Reid.M2

section LRecQTransfers

open scoped Classical

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

private theorem eq_of_perm_le : ∀ {l₁ l₂ : List ℕ},
    l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: l₁, b :: l₂, hp, h1, h2 => by
    have hab : a ≤ b := by
      rcases List.mem_cons.1 (hp.symm.subset List.mem_cons_self) with rfl | hb
      · exact le_refl _
      · exact (List.pairwise_cons.1 h1).1 b hb
    have hba : b ≤ a := by
      rcases List.mem_cons.1 (hp.subset List.mem_cons_self) with rfl | ha
      · exact le_refl _
      · exact (List.pairwise_cons.1 h2).1 a ha
    have heq : a = b := le_antisymm hab hba
    subst heq
    exact congrArg (a :: ·)
      (eq_of_perm_le hp.cons_inv (List.pairwise_cons.1 h1).2 (List.pairwise_cons.1 h2).2)

theorem sort4_perm_eq' (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ)
    (hperm : [a₁, b₁, c₁, d₁].Perm [a₂, b₂, c₂, d₂]) :
    sort4 a₁ b₁ c₁ d₁ = sort4 a₂ b₂ c₂ d₂ := by
  obtain ⟨x0, x1, x2, x3, hx_eq, hx01, hx12, hx23, hxp⟩ := DenseQReplay.sort4_eq_swap_perm a₁ b₁ c₁ d₁
  obtain ⟨y0, y1, y2, y3, hy_eq, hy01, hy12, hy23, hyp⟩ := DenseQReplay.sort4_eq_swap_perm a₂ b₂ c₂ d₂
  rw [hx_eq, hy_eq]
  have hp : [x0, x1, x2, x3].Perm [y0, y1, y2, y3] := hxp.trans (hperm.trans hyp.symm)
  have heq := eq_of_perm_le hp
    (by simp [hx01, hx12, hx23, le_trans hx01 hx12, le_trans hx12 hx23, le_trans (le_trans hx01 hx12) hx23])
    (by simp [hy01, hy12, hy23, le_trans hy01 hy12, le_trans hy12 hy23, le_trans (le_trans hy01 hy12) hy23])
  simp only [List.cons.injEq, and_true] at heq
  rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]

def rawCodeOfList (ts : List ℕ) : ℕ :=
  sort4 (ts.getD 0 255) (ts.getD 1 255) (ts.getD 2 255) (ts.getD 3 255)

theorem rawCodeOfList_perm_eq {ts₁ ts₂ : List ℕ} (hp : ts₁.Perm ts₂)
    (hlen : ts₁.length ≤ 4) : rawCodeOfList ts₁ = rawCodeOfList ts₂ := by
  have hlen2 : ts₂.length ≤ 4 := hp.length_eq ▸ hlen
  have h4 : ∀ ts : List ℕ, ts.length ≤ 4 →
      [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255].Perm
        (ts ++ List.replicate (4 - ts.length) 255) := by
    intro ts ht
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, es⟩⟩⟩⟩⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp at ht; omega
  refine sort4_perm_eq' _ _ _ _ _ _ _ _ ?_
  exact (h4 ts₁ hlen).trans ((hp.append (by rw [hp.length_eq])).trans (h4 ts₂ hlen2).symm)

theorem rawCodeOfList_cons {t : ℕ} {ts : List ℕ}
    (ht : t < 256) (hts : ∀ z ∈ ts, z < 256) (hlen : ts.length ≤ 3) :
    rawCodeOfList (t :: ts) = insertT (rawCodeOfList ts) t := by
  obtain ⟨x0, x1, x2, x3, hx_eq, hx01, hx12, hx23, hxp⟩ := DenseQReplay.sort4_eq_swap_perm
    (ts.getD 0 255) (ts.getD 1 255) (ts.getD 2 255) (ts.getD 3 255)
  have hle255 : ∀ z ∈ [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255], z ≤ 255 := by
    intro z hz
    have hmem : ∀ k, ts.getD k 255 = 255 ∨ ts.getD k 255 ∈ ts := fun k => by
      by_cases hk : k < ts.length
      · right; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      · left; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rcases hmem 0 with h | h
      · omega
      · exact Nat.lt_succ_iff.1 (hts _ h)
    · rcases hmem 1 with h | h
      · omega
      · exact Nat.lt_succ_iff.1 (hts _ h)
    · rcases hmem 2 with h | h
      · omega
      · exact Nat.lt_succ_iff.1 (hts _ h)
    · rcases hmem 3 with h | h
      · omega
      · exact Nat.lt_succ_iff.1 (hts _ h)
  have hx0 := hle255 x0 (hxp.subset List.mem_cons_self)
  have hx1 := hle255 x1 (hxp.subset (List.mem_cons_of_mem _ List.mem_cons_self))
  have hx2 := hle255 x2 (hxp.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hx3 := hle255 x3 (hxp.subset (by simp))
  have hs := slotAt_pack4_le x0 x1 x2 x3 (by omega) (by omega) (by omega) (by omega)
  have hx3_255 : x3 = 255 := by
    have hcnt : [x0, x1, x2, x3].countP (· == 255) =
        [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255].countP (· == 255) :=
      hxp.countP_eq _
    have hget3 : ts.getD 3 255 = 255 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have hc_ge : 1 ≤ [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255, ts.getD 3 255].countP (· == 255) := by
      rw [hget3]; simp
    rw [← hcnt] at hc_ge
    by_contra hne
    have hlt3 : x3 < 255 := by omega
    have : [x0, x1, x2, x3].countP (· == 255) = 0 := by
      simp [show x0 ≠ 255 from by omega, show x1 ≠ 255 from by omega,
        show x2 ≠ 255 from by omega, show x3 ≠ 255 from by omega]
    omega
  change sort4 t (ts.getD 0 255) (ts.getD 1 255) (ts.getD 2 255) =
    insertT (rawCodeOfList ts) t
  unfold rawCodeOfList
  rw [hx_eq]
  unfold insertT
  rw [hs.1, hs.2.1, hs.2.2.1]
  refine sort4_perm_eq' _ _ _ _ _ _ _ _ ?_
  have hget3 : ts.getD 3 255 = 255 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  rw [hx3_255, hget3] at hxp
  have h3 : [ts.getD 0 255, ts.getD 1 255, ts.getD 2 255].Perm [x0, x1, x2] :=
    ((List.perm_append_right_iff [255]).1
      (show ([x0, x1, x2] ++ [255]).Perm ([ts.getD 0 255, ts.getD 1 255, ts.getD 2 255] ++ [255]) from hxp)).symm
  exact (List.Perm.cons t h3).trans (List.perm_append_singleton t [x0, x1, x2]).symm

theorem removeSlot_rawCode (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (plist : List (List (Fin n))) (hp_perm : plist.Perm R.paths.toList)
    (hslots : ∀ i : Fin plist.length, slotAt (rawCodeOfRecordQ Q R) i.1 = tokOfPath Q plist[i])
    (j : Fin plist.length) :
    removeSlot (rawCodeOfRecordQ Q R) j.1 = rawCodeOfList ((plist.eraseIdx j.1).map (tokOfPath Q)) := by
  let w := rawCodeOfRecordQ Q R
  have hlt_len : plist.length ≤ 4 := hp_perm.length_eq ▸ Finset.length_toList _ ▸ R.card_le
  have hw_lt : w < 4294967296 := (rawCodeOfRecordQ_lt_and_sorted Q R).1
  have hlen_w : lenT w = plist.length := by
    rw [lenT_rawCodeOfRecordQ Q R, ← Finset.length_toList R.paths, ← hp_perm.length_eq]
  have hs_ge : ∀ k, plist.length ≤ k → k < 4 → slotAt w k = 255 := by
    intro k hk1 hk2
    have hsort := (rawCodeOfRecordQ_lt_and_sorted Q R).2
    have hlt4 : ∀ x < 4, slotAt w x ≤ 255 := fun x _ => by
      unfold slotAt; exact Nat.and_le_right
    have h01 : slotAt w 0 ≤ slotAt w 1 := by
      unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.1.1
    have h12 : slotAt w 1 ≤ slotAt w 2 := by
      unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.1.2
    have h23 : slotAt w 2 ≤ slotAt w 3 := by
      unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.2
    have hcnt : [slotAt w 0, slotAt w 1, slotAt w 2, slotAt w 3].countP (· < 255) = plist.length := by
      rw [← hlen_w]; unfold lenT
      have hs0 := hlt4 0 (by omega); have hs1 := hlt4 1 (by omega)
      have hs2 := hlt4 2 (by omega); have hs3 := hlt4 3 (by omega)
      split_ifs <;> simp_all <;> omega
    by_contra hne
    have hk_lt : slotAt w k < 255 := Nat.lt_of_le_of_ne (hlt4 k hk2) hne
    have : ∀ x ≤ k, slotAt w x < 255 := fun x hx => by
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> omega
    have hge_cnt : k + 1 ≤ [slotAt w 0, slotAt w 1, slotAt w 2, slotAt w 3].countP (· < 255) := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · simp [this 0 (by omega)]
      · simp [this 0 (by omega), this 1 (by omega)]
      · simp [this 0 (by omega), this 1 (by omega), this 2 (by omega)]
      · simp [this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]
    omega
  have hslot_getD : ∀ k, k < 4 → slotAt w k = (plist.map (tokOfPath Q)).getD k 255 := fun k hk => by
    by_cases hk_p : k < plist.length
    · rw [hslots ⟨k, hk_p⟩]
      simp [List.getD_eq_getElem, hk_p]
    · rw [hs_ge k (by omega) hk, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (by omega)]
      rfl
  have hpack_eq : removeSlot w j.1 = pack4
      ((plist.eraseIdx j.1).map (tokOfPath Q) |>.getD 0 255)
      ((plist.eraseIdx j.1).map (tokOfPath Q) |>.getD 1 255)
      ((plist.eraseIdx j.1).map (tokOfPath Q) |>.getD 2 255) 255 := by
    unfold removeSlot
    have hj4 : j.1 < 4 := by omega
    rw [hslot_getD 0 (by omega), hslot_getD 1 (by omega), hslot_getD 2 (by omega), hslot_getD 3 (by omega)]
    rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3) with hj | hj | hj | hj <;>
    simp [hj] <;>
    rcases plist with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, ps⟩⟩⟩⟩⟩ <;>
    simp_all <;> try omega
  rw [hpack_eq]
  unfold rawCodeOfList
  have hgetD3 : ((plist.eraseIdx j.1).map (tokOfPath Q)).getD 3 255 = 255 := by
    have hl : ((plist.eraseIdx j.1).map (tokOfPath Q)).length ≤ 3 := by
      rw [List.length_map, List.length_eraseIdx_of_lt j.2]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
  rw [hgetD3]
  have hord : ∀ a b c d : ℕ, a ≤ b → b ≤ c → c ≤ d → d < 256 → sort4 a b c d = pack4 a b c d := by
    intro a b c d hab hbc hcd hd
    obtain ⟨x0, x1, x2, x3, h1, h2, h3, h4, hp⟩ := DenseQReplay.sort4_eq_swap_perm a b c d
    rw [h1]
    have heq := eq_of_perm_le hp
      (by simp [h2, h3, h4, le_trans h2 h3, le_trans h3 h4, le_trans (le_trans h2 h3) h4])
      (by simp [hab, hbc, hcd, le_trans hab hbc, le_trans hbc hcd, le_trans (le_trans hab hbc) hcd])
    simp only [List.cons.injEq, and_true] at heq
    rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
  have htok_lt : ∀ p ∈ plist, tokOfPath Q p < 255 := fun p hp => by
    have hpR : p ∈ R.paths := Finset.mem_toList.1 (hp_perm.subset hp)
    exact (tokOfPath_props Q p (R.valid p hpR).1 (R.valid p hpR).2).1
  have hsort : sortedT w = true := (rawCodeOfRecordQ_lt_and_sorted Q R).2
  have h01 : slotAt w 0 ≤ slotAt w 1 := by
    unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.1.1
  have h12 : slotAt w 1 ≤ slotAt w 2 := by
    unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.1.2
  have h23 : slotAt w 2 ≤ slotAt w 3 := by
    unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.2
  rcases plist with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, ps⟩⟩⟩⟩⟩
  · exact absurd j.2 (by simp)
  · have hj0 : j.1 = 0 := by have hj2 := j.2; simp only [List.length_cons, List.length_nil] at hj2; omega
    simp only [hj0, List.eraseIdx_zero, List.tail_cons, List.map_nil, List.getD_nil]
    exact (hord 255 255 255 255 (le_refl _) (le_refl _) (le_refl _) (by omega)).symm
  · have ht0 := htok_lt p0 (by simp)
    have ht1 := htok_lt p1 (by simp)
    rcases (by have hj2 := j.2; simp only [List.length_cons, List.length_nil] at hj2; omega : j.1 = 0 ∨ j.1 = 1) with hj | hj <;>
    simp only [hj, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.eraseIdx_zero,
      List.tail_cons, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil] <;>
    exact (hord _ _ 255 255 (by omega) (by omega) (le_refl _) (by omega)).symm
  · have ht0 := htok_lt p0 (by simp)
    have ht1 := htok_lt p1 (by simp)
    have ht2 := htok_lt p2 (by simp)
    have hs0 : slotAt w 0 = tokOfPath Q p0 := hslots ⟨0, by simp⟩
    have hs1 : slotAt w 1 = tokOfPath Q p1 := hslots ⟨1, by simp⟩
    have hs2 : slotAt w 2 = tokOfPath Q p2 := hslots ⟨2, by simp⟩
    rcases (by have hj2 := j.2; simp only [List.length_cons, List.length_nil] at hj2; omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with hj | hj | hj <;>
    simp only [hj, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.eraseIdx_zero,
      List.tail_cons, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil] <;>
    exact (hord _ _ 255 255 (by omega) (by omega) (le_refl _) (by omega)).symm
  · have ht0 := htok_lt p0 (by simp)
    have ht1 := htok_lt p1 (by simp)
    have ht2 := htok_lt p2 (by simp)
    have ht3 := htok_lt p3 (by simp)
    have hs0 : slotAt w 0 = tokOfPath Q p0 := hslots ⟨0, by simp⟩
    have hs1 : slotAt w 1 = tokOfPath Q p1 := hslots ⟨1, by simp⟩
    have hs2 : slotAt w 2 = tokOfPath Q p2 := hslots ⟨2, by simp⟩
    have hs3 : slotAt w 3 = tokOfPath Q p3 := hslots ⟨3, by simp⟩
    rcases (by have hj2 := j.2; simp only [List.length_cons, List.length_nil] at hj2; omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3) with
      hj | hj | hj | hj <;>
    simp only [hj, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.eraseIdx_zero,
      List.tail_cons, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil] <;>
    exact (hord _ _ _ 255 (by omega) (by omega) (by omega) (by omega)).symm
  · simp at hlt_len; omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eraseIdx_rawCode_props (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (plist : List (List (Fin n))) (hp_perm : plist.Perm R.paths.toList)
    (hslots : ∀ i : Fin plist.length, slotAt (rawCodeOfRecordQ Q R) i.1 = tokOfPath Q plist[i])
    (j : Fin plist.length) :
    let plist' := plist.eraseIdx j.1
    let rest := removeSlot (rawCodeOfRecordQ Q R) j.1
    rest = rawCodeOfList (plist'.map (tokOfPath Q)) ∧
    (∀ i : Fin plist'.length, slotAt rest i.1 = tokOfPath Q plist'[i]) ∧
    (∀ i : Fin plist'.length,
      removeSlot rest i.1 = rawCodeOfList ((plist'.eraseIdx i.1).map (tokOfPath Q))) := by
  have hrest_eq := removeSlot_rawCode Q R plist hp_perm hslots j
  have hlt_len : plist.length ≤ 4 := hp_perm.length_eq ▸ Finset.length_toList _ ▸ R.card_le
  have htok_lt : ∀ p ∈ plist, tokOfPath Q p < 255 := fun p hp => by
    have hpR : p ∈ R.paths := Finset.mem_toList.1 (hp_perm.subset hp)
    exact (tokOfPath_props Q p (R.valid p hpR).1 (R.valid p hpR).2).1
  have hsort : sortedT (rawCodeOfRecordQ Q R) = true := (rawCodeOfRecordQ_lt_and_sorted Q R).2
  have h01 : slotAt (rawCodeOfRecordQ Q R) 0 ≤ slotAt (rawCodeOfRecordQ Q R) 1 := by
    unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.1.1
  have h12 : slotAt (rawCodeOfRecordQ Q R) 1 ≤ slotAt (rawCodeOfRecordQ Q R) 2 := by
    unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.1.2
  have h23 : slotAt (rawCodeOfRecordQ Q R) 2 ≤ slotAt (rawCodeOfRecordQ Q R) 3 := by
    unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.2
  have hpw : (plist.map (tokOfPath Q)).Pairwise (· ≤ ·) := by
    rcases plist with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, ps⟩⟩⟩⟩⟩
    · simp
    · simp
    · have hs0 : slotAt (rawCodeOfRecordQ Q R) 0 = tokOfPath Q p0 := hslots ⟨0, by simp⟩
      have hs1 : slotAt (rawCodeOfRecordQ Q R) 1 = tokOfPath Q p1 := hslots ⟨1, by simp⟩
      simp [show tokOfPath Q p0 ≤ tokOfPath Q p1 by omega]
    · have hs0 : slotAt (rawCodeOfRecordQ Q R) 0 = tokOfPath Q p0 := hslots ⟨0, by simp⟩
      have hs1 : slotAt (rawCodeOfRecordQ Q R) 1 = tokOfPath Q p1 := hslots ⟨1, by simp⟩
      have hs2 : slotAt (rawCodeOfRecordQ Q R) 2 = tokOfPath Q p2 := hslots ⟨2, by simp⟩
      simp [show tokOfPath Q p0 ≤ tokOfPath Q p1 by omega,
        show tokOfPath Q p0 ≤ tokOfPath Q p2 by omega,
        show tokOfPath Q p1 ≤ tokOfPath Q p2 by omega]
    · have hs0 : slotAt (rawCodeOfRecordQ Q R) 0 = tokOfPath Q p0 := hslots ⟨0, by simp⟩
      have hs1 : slotAt (rawCodeOfRecordQ Q R) 1 = tokOfPath Q p1 := hslots ⟨1, by simp⟩
      have hs2 : slotAt (rawCodeOfRecordQ Q R) 2 = tokOfPath Q p2 := hslots ⟨2, by simp⟩
      have hs3 : slotAt (rawCodeOfRecordQ Q R) 3 = tokOfPath Q p3 := hslots ⟨3, by simp⟩
      simp [show tokOfPath Q p0 ≤ tokOfPath Q p1 by omega,
        show tokOfPath Q p0 ≤ tokOfPath Q p2 by omega,
        show tokOfPath Q p0 ≤ tokOfPath Q p3 by omega,
        show tokOfPath Q p1 ≤ tokOfPath Q p2 by omega,
        show tokOfPath Q p1 ≤ tokOfPath Q p3 by omega,
        show tokOfPath Q p2 ≤ tokOfPath Q p3 by omega]
    · simp at hlt_len; omega
  have hord : ∀ a b c d : ℕ, a ≤ b → b ≤ c → c ≤ d → d < 256 → sort4 a b c d = pack4 a b c d := by
    intro a b c d hab hbc hcd hd
    obtain ⟨x0, x1, x2, x3, h1, h2, h3, h4, hp⟩ := DenseQReplay.sort4_eq_swap_perm a b c d
    rw [h1]
    have heq := eq_of_perm_le hp
      (by simp [h2, h3, h4, le_trans h2 h3, le_trans h3 h4, le_trans (le_trans h2 h3) h4])
      (by simp [hab, hbc, hcd, le_trans hab hbc, le_trans hbc hcd, le_trans (le_trans hab hbc) hcd])
    simp only [List.cons.injEq, and_true] at heq
    rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
  have hpack_sorted_list : ∀ ts : List ℕ, ts.length ≤ 3 → (∀ z ∈ ts, z < 255) →
      ts.Pairwise (· ≤ ·) →
      rawCodeOfList ts = pack4 (ts.getD 0 255) (ts.getD 1 255) (ts.getD 2 255) 255 ∧
      (∀ k : Fin ts.length, slotAt (rawCodeOfList ts) k.1 = ts[k]) := by
    intro ts htl htz htpw
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩
    · refine ⟨by unfold rawCodeOfList; simp; exact hord 255 255 255 255 (le_refl _) (le_refl _) (le_refl _) (by omega),
        fun k => absurd k.2 (by simp)⟩
    · have ha := htz a List.mem_cons_self
      have hrc : rawCodeOfList [a] = pack4 a 255 255 255 := by
        unfold rawCodeOfList; simp; exact hord a 255 255 255 (by omega) (le_refl _) (le_refl _) (by omega)
      refine ⟨hrc, fun k => ?_⟩
      have hk0 : k.1 = 0 := by have hk2 := k.2; simp only [List.length_cons, List.length_nil] at hk2; omega
      have hk_eq : k = ⟨0, by simp⟩ := Fin.ext hk0
      subst hk_eq
      simp [hrc, (slotAt_pack4_le a 255 255 255 (by omega) (by omega) (by omega) (by omega)).1]
    · have ha := htz a List.mem_cons_self
      have hb := htz b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hab : a ≤ b := (List.pairwise_cons.1 htpw).1 b List.mem_cons_self
      have hrc : rawCodeOfList [a, b] = pack4 a b 255 255 := by
        unfold rawCodeOfList; simp; exact hord a b 255 255 hab (by omega) (le_refl _) (by omega)
      refine ⟨hrc, fun k => ?_⟩
      have hs := slotAt_pack4_le a b 255 255 (by omega) (by omega) (by omega) (by omega)
      rcases (by have hk2 := k.2; simp only [List.length_cons, List.length_nil] at hk2; omega : k.1 = 0 ∨ k.1 = 1) with hk | hk <;>
      simp [hk, hrc, hs.1, hs.2.1]
    · have ha := htz a List.mem_cons_self
      have hb := htz b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hc := htz c (by simp)
      have hab : a ≤ b := (List.pairwise_cons.1 htpw).1 b List.mem_cons_self
      have hbc : b ≤ c := (List.pairwise_cons.1 (List.pairwise_cons.1 htpw).2).1 c List.mem_cons_self
      have hrc : rawCodeOfList [a, b, c] = pack4 a b c 255 := by
        unfold rawCodeOfList; simp; exact hord a b c 255 hab hbc (by omega) (by omega)
      refine ⟨hrc, fun k => ?_⟩
      have hs := slotAt_pack4_le a b c 255 (by omega) (by omega) (by omega) (by omega)
      rcases (by have hk2 := k.2; simp only [List.length_cons, List.length_nil] at hk2; omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2) with hk | hk | hk <;>
      simp [hk, hrc, hs.1, hs.2.1, hs.2.2.1]
    · simp at htl; omega
  let plist' := plist.eraseIdx j.1
  have hlen' : plist'.length ≤ 3 := by
    dsimp [plist']; rw [List.length_eraseIdx_of_lt j.2]; omega
  have hpw' : (plist'.map (tokOfPath Q)).Pairwise (· ≤ ·) := by
    dsimp [plist']
    rw [← List.eraseIdx_map]
    exact hpw.sublist (List.eraseIdx_sublist _ _)
  have htz' : ∀ z ∈ plist'.map (tokOfPath Q), z < 255 := by
    intro z hz
    rcases List.mem_map.1 hz with ⟨p, hp, rfl⟩
    exact htok_lt p ((List.eraseIdx_sublist _ _).mem hp)
  obtain ⟨hpack', hslot'⟩ := hpack_sorted_list (plist'.map (tokOfPath Q)) (by simpa using hlen') htz' hpw'
  refine ⟨hrest_eq, ?_, ?_⟩
  · intro i
    rw [hrest_eq]
    have hsi := hslot' ⟨i.1, by simpa [plist'] using i.2⟩
    simpa [List.getElem_map] using hsi
  · intro i
    have hi2 : i.1 < plist'.length := i.2
    have hi_len : (plist'.eraseIdx i.1).length ≤ 2 := by
      rw [List.length_eraseIdx_of_lt hi2]; omega
    have hpw'' : ((plist'.eraseIdx i.1).map (tokOfPath Q)).Pairwise (· ≤ ·) := by
      rw [← List.eraseIdx_map]
      exact hpw'.sublist (List.eraseIdx_sublist _ _)
    have htz'' : ∀ z ∈ (plist'.eraseIdx i.1).map (tokOfPath Q), z < 255 := by
      intro z hz
      rcases List.mem_map.1 hz with ⟨p, hp, rfl⟩
      exact htok_lt p ((List.eraseIdx_sublist _ _).mem ((List.eraseIdx_sublist _ _).mem hp))
    obtain ⟨hpack'', _⟩ := hpack_sorted_list ((plist'.eraseIdx i.1).map (tokOfPath Q))
      (by simpa using by omega : ((plist'.eraseIdx i.1).map (tokOfPath Q)).length ≤ 3) htz'' hpw''
    rw [hpack'', hrest_eq, hpack']
    have hs := slotAt_pack4_le
      ((plist'.map (tokOfPath Q)).getD 0 255)
      ((plist'.map (tokOfPath Q)).getD 1 255)
      ((plist'.map (tokOfPath Q)).getD 2 255)
      255
      (by
        by_cases h0 : 0 < (plist'.map (tokOfPath Q)).length
        · rw [List.getD_eq_getElem _ _ h0]; exact Nat.lt_trans (htz' _ (List.getElem_mem h0)) (by omega)
        · have hk' : plist'.length ≤ 0 := by simpa using Nat.le_of_not_lt h0
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hk']; simp)
      (by
        by_cases h1 : 1 < (plist'.map (tokOfPath Q)).length
        · rw [List.getD_eq_getElem _ _ h1]; exact Nat.lt_trans (htz' _ (List.getElem_mem h1)) (by omega)
        · have hk' : plist'.length ≤ 1 := by simpa using Nat.le_of_not_lt h1
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hk']; simp)
      (by
        by_cases h2 : 2 < (plist'.map (tokOfPath Q)).length
        · rw [List.getD_eq_getElem _ _ h2]; exact Nat.lt_trans (htz' _ (List.getElem_mem h2)) (by omega)
        · have hk' : plist'.length ≤ 2 := by simpa using Nat.le_of_not_lt h2
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hk']; simp)
      (by omega)
    unfold removeSlot
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with hi | hi | hi <;>
    simp only [hi] <;>
    (rcases hpl' : plist' with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, ps⟩⟩⟩⟩ <;>
      [simp [hpl'] at hi2; simp; simp; simp; (simp [hpl'] at hlen'; omega)])

noncomputable def splitPathAtPred (p : List (Fin n)) (P : Fin n → Bool) :
    List (Fin n) × List (Fin n) :=
  (p.takeWhile (fun z => !P z), p.dropWhile (fun z => !P z))

theorem takeWhile_mem_true {α : Type*} (f : α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l.takeWhile f → f x = true
  | [], _, hx => by simp at hx
  | a :: as, x, hx => by
    simp only [List.takeWhile_cons] at hx
    by_cases ha : f a = true
    · simp only [ha, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact takeWhile_mem_true f as hx
    · simp [ha] at hx

theorem dropWhile_head_false {α : Type*} (f : α → Bool) :
    ∀ (l : List α) (h : l.dropWhile f ≠ []), f ((l.dropWhile f).head h) = false
  | [], h => absurd rfl h
  | a :: as, h => by
    by_cases ha : f a = true
    · have heq : (a :: as).dropWhile f = as.dropWhile f := by simp [List.dropWhile_cons, ha]
      have has : as.dropWhile f ≠ [] := by rw [← heq]; exact h
      simpa [heq] using dropWhile_head_false f as has
    · have ha' : f a = false := Bool.eq_false_iff.2 ha
      have heq : (a :: as).dropWhile f = a :: as := by simp [List.dropWhile_cons, ha']
      simp [heq, ha']

theorem splitPathAtPred_fst_ne_nil (p : List (Fin n)) (hp1 : p ≠ []) (P : Fin n → Bool)
    (hhead : P (p.head hp1) = false) : (splitPathAtPred p P).1 ≠ [] := by
  cases p with
  | nil => exact absurd rfl hp1
  | cons a as =>
    simp only [List.head_cons] at hhead
    simp [splitPathAtPred, List.takeWhile_cons, hhead]

theorem splitPathAtPred_snd_ne_nil (p : List (Fin n)) (P : Fin n → Bool)
    (hex : ∃ z ∈ p, P z = true) : (splitPathAtPred p P).2 ≠ [] := by
  intro h0
  have happ : (splitPathAtPred p P).1 ++ (splitPathAtPred p P).2 = p :=
    List.takeWhile_append_dropWhile
  rw [h0, List.append_nil] at happ
  obtain ⟨z, hzp, hPz⟩ := hex
  rw [← happ] at hzp
  have htw := takeWhile_mem_true (fun z => !P z) p hzp
  simp [hPz] at htw

theorem splitPathAtPred_spec (Q : Heads.TypeQ adj) (p : List (Fin n))
    (hp : IsExteriorPath adj Q.core p) (P : Fin n → Bool)
    (hhead : P (p.head hp.1) = false) (hex : ∃ z ∈ p, P z = true) :
    let (p₁, p₂) := splitPathAtPred p P
    p₁ ++ p₂ = p ∧ p₁ ≠ [] ∧ p₂ ≠ [] ∧ p₁.Nodup ∧ p₂.Nodup ∧ List.Disjoint p₁ p₂ ∧
    IsExteriorPath adj Q.core p₁ ∧ IsExteriorPath adj Q.core p₂ ∧
    p₁.head? = p.head? ∧ p₂.getLast? = p.getLast? ∧
    (∃ z, p₂.head? = some z ∧ P z = true) ∧
    (∀ x ∈ p₁, P x = false) := by
  have hne1 : (splitPathAtPred p P).1 ≠ [] := splitPathAtPred_fst_ne_nil p hp.1 P hhead
  have hne2 : (splitPathAtPred p P).2 ≠ [] := splitPathAtPred_snd_ne_nil p P hex
  have happ : (splitPathAtPred p P).1 ++ (splitPathAtPred p P).2 = p :=
    List.takeWhile_append_dropWhile
  have hnd := hp.2.1
  have hch := hp.2.2.1
  rw [← happ] at hnd hch
  have hnd_app := List.nodup_append.1 hnd
  have hdisj : List.Disjoint (splitPathAtPred p P).1 (splitPathAtPred p P).2 :=
    fun a ha1 ha2 => hnd_app.2.2 a ha1 a ha2 rfl
  have hP1 : ∀ x ∈ (splitPathAtPred p P).1, P x = false := fun x hx => by
    have := takeWhile_mem_true (fun z => !P z) p hx
    simpa using this
  have hP2 : P ((splitPathAtPred p P).2.head hne2) = true := by
    have := dropWhile_head_false (fun z => !P z) p hne2
    simpa [splitPathAtPred] using this
  have hhead1 : (splitPathAtPred p P).1.head? = p.head? := by
    rcases h1 : (splitPathAtPred p P).1 with _ | ⟨a, as⟩
    · exact absurd h1 hne1
    · rw [← happ, h1]; simp
  have hlast2 : (splitPathAtPred p P).2.getLast? = p.getLast? := by
    have h1 := List.getLast?_append_of_ne_nil (splitPathAtPred p P).1 hne2
    rw [happ] at h1
    exact h1.symm
  refine ⟨happ, hne1, hne2, hnd_app.1, hnd_app.2.1, hdisj,
    ⟨hne1, hnd_app.1, hch.left_of_append, fun x hx => hp.2.2.2 x (by rw [← happ]; exact List.mem_append_left _ hx)⟩,
    ⟨hne2, hnd_app.2.1, hch.right_of_append, fun x hx => hp.2.2.2 x (by rw [← happ]; exact List.mem_append_right _ hx)⟩,
    hhead1, hlast2,
    ⟨(splitPathAtPred p P).2.head hne2, List.head?_eq_some_head hne2, hP2⟩,
    hP1⟩

theorem splitBefore_eq_of_append {p₁ p₂ p : List (Fin n)} {z : Fin n}
    (happ : p₁ ++ p₂ = p) (h1 : ∀ x ∈ p₁, x ≠ z) (h2 : p₂.head? = some z) :
    splitBefore z p = (p₁, p₂) := by
  subst happ
  induction p₁ with
  | nil =>
    cases p₂ with
    | nil => cases h2
    | cons y ys =>
      simp only [List.head?_cons, Option.some.injEq] at h2
      subst h2
      simp [splitBefore]
  | cons x xs ih =>
    have hx : x ≠ z := h1 x List.mem_cons_self
    simp only [List.cons_append, splitBefore, hx, ↓reduceIte]
    rw [ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))]

noncomputable def insertSingletonLRecQ (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (hcard : R.paths.card ≤ 3) (z : Fin n) (hzK : z ∉ Q.core)
    (hz_head : ∃ i : Fin 4, adj (Q.h i) z) (hdisj : ∀ q ∈ R.paths, z ∉ q) : LRecQ Q where
  paths := insert [z] R.paths
  card_le := (Finset.card_insert_le _ _).trans (by omega)
  valid := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hqR
    · obtain ⟨i, hi⟩ := hz_head
      exact ⟨⟨List.cons_ne_nil _ _, List.nodup_singleton z, List.isChain_singleton z,
        fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hzK⟩,
        i, z, rfl, hi⟩
    · exact R.valid q hqR
  disjoint := by
    rw [Finset.coe_insert]
    exact Set.pairwise_insert.2 ⟨R.disjoint, fun q hq _ =>
      ⟨fun x hx1 hx2 => by simp only [List.mem_singleton] at hx1; subst hx1; exact hdisj q hq hx2,
       fun x hx1 hx2 => by simp only [List.mem_singleton] at hx2; subst hx2; exact hdisj q hq hx1⟩⟩

noncomputable def splitSlotLRecQ (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (hcard : R.paths.card ≤ 3) (p : List (Fin n)) (hp : p ∈ R.paths)
    (p₁ p₂ : List (Fin n)) (happ : p₁ ++ p₂ = p)
    (hdisj12 : List.Disjoint p₁ p₂)
    (hp1_ext : IsExteriorPath adj Q.core p₁) (hp2_ext : IsExteriorPath adj Q.core p₂)
    (hp1_head : ∃ i : Fin 4, ∃ x, p₁.head? = some x ∧ adj (Q.h i) x)
    (hp2_head : ∃ i : Fin 4, ∃ x, p₂.head? = some x ∧ adj (Q.h i) x) : LRecQ Q where
  paths := insert p₂ (insert p₁ (R.paths.erase p))
  card_le := by
    have h1 : (insert p₂ (insert p₁ (R.paths.erase p))).card ≤ (insert p₁ (R.paths.erase p)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (insert p₁ (R.paths.erase p)).card ≤ (R.paths.erase p).card + 1 :=
      Finset.card_insert_le _ _
    have h3 : (R.paths.erase p).card = R.paths.card - 1 := Finset.card_erase_of_mem hp
    have hpos : 1 ≤ R.paths.card := Finset.card_pos.2 ⟨p, hp⟩
    omega
  valid := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hq1
    · exact ⟨hp2_ext, hp2_head⟩
    · rcases Finset.mem_insert.1 hq1 with rfl | hq2
      · exact ⟨hp1_ext, hp1_head⟩
      · exact R.valid q (Finset.mem_of_mem_erase hq2)
  disjoint := by
    have hR_er : ((R.paths.erase p : Finset (List (Fin n))) : Set (List (Fin n))).Pairwise List.Disjoint :=
      R.disjoint.mono (by intro x hx; exact Finset.mem_of_mem_erase hx)
    have hp1_disj : ∀ q ∈ R.paths.erase p, p₁ ≠ q → List.Disjoint p₁ q := fun q hq _ x hx1 hx2 => by
      have hne : p ≠ q := (Finset.mem_erase.1 hq).1.symm
      exact R.disjoint hp (Finset.mem_of_mem_erase hq) hne
        (by rw [← happ]; exact List.mem_append_left _ hx1) hx2
    have hp2_disj : ∀ q ∈ insert p₁ (R.paths.erase p), p₂ ≠ q → List.Disjoint p₂ q := fun q hq _ => by
      rcases Finset.mem_insert.1 hq with rfl | hq'
      · exact hdisj12.symm
      · intro x hx1 hx2
        have hne : p ≠ q := (Finset.mem_erase.1 hq').1.symm
        exact R.disjoint hp (Finset.mem_of_mem_erase hq') hne
          (by rw [← happ]; exact List.mem_append_right _ hx1) hx2
    rw [Finset.coe_insert]
    refine Set.pairwise_insert.2 ⟨?_, fun q hq hne => ⟨hp2_disj q hq hne, (hp2_disj q hq hne).symm⟩⟩
    rw [Finset.coe_insert]
    exact Set.pairwise_insert.2 ⟨hR_er, fun q hq hne => ⟨hp1_disj q hq hne, (hp1_disj q hq hne).symm⟩⟩

theorem slotAt_rawCode_ge_eq_255 (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (plist : List (List (Fin n))) (hp_perm : plist.Perm R.paths.toList) :
    ∀ k, plist.length ≤ k → k < 4 → slotAt (rawCodeOfRecordQ Q R) k = 255 := by
  let w := rawCodeOfRecordQ Q R
  have hlen_w : lenT w = plist.length := by
    rw [lenT_rawCodeOfRecordQ Q R, ← Finset.length_toList R.paths, ← hp_perm.length_eq]
  have hsort := (rawCodeOfRecordQ_lt_and_sorted Q R).2
  have hlt4 : ∀ x < 4, slotAt w x ≤ 255 := fun x _ => by
    unfold slotAt; exact Nat.and_le_right
  have h01 : slotAt w 0 ≤ slotAt w 1 := by
    unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.1.1
  have h12 : slotAt w 1 ≤ slotAt w 2 := by
    unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.1.2
  have h23 : slotAt w 2 ≤ slotAt w 3 := by
    unfold sortedT at hsort; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1.2
  have hcnt : [slotAt w 0, slotAt w 1, slotAt w 2, slotAt w 3].countP (· < 255) = plist.length := by
    rw [← hlen_w]; unfold lenT
    have hs0 := hlt4 0 (by omega); have hs1 := hlt4 1 (by omega)
    have hs2 := hlt4 2 (by omega); have hs3 := hlt4 3 (by omega)
    split_ifs <;> simp_all <;> omega
  intro k hk1 hk2
  by_contra hne
  have hk_lt : slotAt w k < 255 := Nat.lt_of_le_of_ne (hlt4 k hk2) hne
  have : ∀ x ≤ k, slotAt w x < 255 := fun x hx => by
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> omega
  have hge_cnt : k + 1 ≤ [slotAt w 0, slotAt w 1, slotAt w 2, slotAt w 3].countP (· < 255) := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · simp [this 0 (by omega)]
    · simp [this 0 (by omega), this 1 (by omega)]
    · simp [this 0 (by omega), this 1 (by omega), this 2 (by omega)]
    · simp [this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]
  omega

private theorem perm_cons_eraseIdx {α : Type*} :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), (l[i]'hi :: l.eraseIdx i).Perm l
  | [], _, hi => absurd hi (by simp)
  | _ :: _, 0, _ => List.Perm.refl _
  | a :: l, i + 1, hi => by
    have hi' : i < l.length := Nat.lt_of_succ_lt_succ hi
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons a (perm_cons_eraseIdx l i hi'))

theorem insertSingleton_plist_recovery (Q : Heads.TypeQ adj) (R R' : LRecQ Q)
    (z : Fin n) (hpaths : R'.paths = insert [z] R.paths) (hnot : [z] ∉ R.paths)
    (plist' : List (List (Fin n))) (hperm' : plist'.Perm R'.paths.toList)
    (hslots' : ∀ k : Fin plist'.length, slotAt (rawCodeOfRecordQ Q R') k.1 = tokOfPath Q plist'[k]) :
    ∃ j : Fin plist'.length, plist'[j] = [z] ∧
      slotAt (rawCodeOfRecordQ Q R') j.1 = tokOfPath Q [z] ∧
      removeSlot (rawCodeOfRecordQ Q R') j.1 = rawCodeOfRecordQ Q R := by
  have hz_mem : [z] ∈ plist' := hperm'.symm.subset (Finset.mem_toList.2 (hpaths ▸ Finset.mem_insert_self _ _))
  obtain ⟨j, hj⟩ := List.mem_iff_getElem.1 hz_mem
  let jfin : Fin plist'.length := ⟨j, hj.1⟩
  have hj_eq : plist'[jfin] = [z] := hj.2
  have hslot_j : slotAt (rawCodeOfRecordQ Q R') jfin.1 = tokOfPath Q [z] := by
    rw [hslots' jfin, hj_eq]
  have hperm_ins : plist'.Perm ([z] :: R.paths.toList) := by
    refine hperm'.trans ?_; rw [hpaths]; exact Finset.toList_insert hnot
  have hperm_er : (plist'.eraseIdx jfin.1).Perm R.paths.toList := by
    have hcons : ([z] :: plist'.eraseIdx jfin.1).Perm plist' := by
      simpa [jfin, hj.2] using perm_cons_eraseIdx plist' j hj.1
    exact List.Perm.cons_inv (hcons.trans hperm_ins)
  have hrem : removeSlot (rawCodeOfRecordQ Q R') jfin.1 = rawCodeOfRecordQ Q R := by
    rw [removeSlot_rawCode Q R' plist' hperm' hslots' jfin]
    change rawCodeOfList ((plist'.eraseIdx jfin.1).map (tokOfPath Q)) =
      rawCodeOfList (R.paths.toList.map (tokOfPath Q))
    exact rawCodeOfList_perm_eq (hperm_er.map (tokOfPath Q)) (by
      rw [List.length_map, hperm_er.length_eq, Finset.length_toList]; exact R.card_le)
  exact ⟨jfin, hj_eq, hslot_j, hrem⟩

theorem splitSlot_plist_recovery (Q : Heads.TypeQ adj) (R R' : LRecQ Q)
    (p : List (Fin n)) (hp : p ∈ R.paths)
    (p₁ p₂ : List (Fin n)) (happ : p₁ ++ p₂ = p)
    (hdisj12 : List.Disjoint p₁ p₂)
    (hp1_ext : IsExteriorPath adj Q.core p₁) (hp2_ext : IsExteriorPath adj Q.core p₂)
    (hpaths : R'.paths = insert p₂ (insert p₁ (R.paths.erase p)))
    (plist' : List (List (Fin n))) (hperm' : plist'.Perm R'.paths.toList)
    (hslots' : ∀ k : Fin plist'.length, slotAt (rawCodeOfRecordQ Q R') k.1 = tokOfPath Q plist'[k]) :
    ∃ j : Fin plist'.length, plist'[j] = p₂ ∧
      ∃ i : Fin (plist'.eraseIdx j.1).length, (plist'.eraseIdx j.1)[i] = p₁ ∧
        slotAt (rawCodeOfRecordQ Q R') j.1 = tokOfPath Q p₂ ∧
        slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1 = tokOfPath Q p₁ ∧
        insertT (removeSlot (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1) (tokOfPath Q p) =
          rawCodeOfRecordQ Q R := by
  have hp2_mem : p₂ ∈ plist' := hperm'.symm.subset (Finset.mem_toList.2 (hpaths ▸ Finset.mem_insert_self _ _))
  obtain ⟨j, hj⟩ := List.mem_iff_getElem.1 hp2_mem
  let jfin : Fin plist'.length := ⟨j, hj.1⟩
  have hj_eq : plist'[jfin] = p₂ := hj.2
  have hp1_ne_p2 : p₁ ≠ p₂ := fun e => by
    subst e
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p₁ hp1_ext.1
    exact hdisj12 hx hx
  have hp1_not_er : p₁ ∉ R.paths.erase p := fun h => by
    have hne : p₁ ≠ p := (Finset.mem_erase.1 h).1
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p₁ hp1_ext.1
    exact R.disjoint (Finset.mem_of_mem_erase h) hp hne hx (by rw [← happ]; exact List.mem_append_left _ hx)
  have hp2_not_er : p₂ ∉ R.paths.erase p := fun h => by
    have hne : p₂ ≠ p := (Finset.mem_erase.1 h).1
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p₂ hp2_ext.1
    exact R.disjoint (Finset.mem_of_mem_erase h) hp hne hx (by rw [← happ]; exact List.mem_append_right _ hx)
  have hp2_not_ins : p₂ ∉ insert p₁ (R.paths.erase p) := fun h => by
    rcases Finset.mem_insert.1 h with h1 | h2
    · exact hp1_ne_p2 h1.symm
    · exact hp2_not_er h2
  have hperm_ins : plist'.Perm (p₂ :: (insert p₁ (R.paths.erase p)).toList) := by
    refine hperm'.trans ?_; rw [hpaths]; exact Finset.toList_insert hp2_not_ins
  have hperm_er1 : (plist'.eraseIdx jfin.1).Perm (insert p₁ (R.paths.erase p)).toList := by
    have hcons : (p₂ :: plist'.eraseIdx jfin.1).Perm plist' := by
      simpa [jfin, hj.2] using perm_cons_eraseIdx plist' j hj.1
    exact List.Perm.cons_inv (hcons.trans hperm_ins)
  have hp1_mem : p₁ ∈ plist'.eraseIdx jfin.1 :=
    hperm_er1.symm.subset (Finset.mem_toList.2 (Finset.mem_insert_self _ _))
  obtain ⟨i, hi⟩ := List.mem_iff_getElem.1 hp1_mem
  let ifin : Fin (plist'.eraseIdx jfin.1).length := ⟨i, hi.1⟩
  have hi_eq : (plist'.eraseIdx jfin.1)[ifin] = p₁ := hi.2
  have hperm_er2 : ((plist'.eraseIdx jfin.1).eraseIdx ifin.1).Perm (R.paths.erase p).toList := by
    have hcons : (p₁ :: (plist'.eraseIdx jfin.1).eraseIdx ifin.1).Perm (plist'.eraseIdx jfin.1) := by
      simpa [ifin, hi.2] using perm_cons_eraseIdx (plist'.eraseIdx jfin.1) i hi.1
    exact List.Perm.cons_inv (hcons.trans (hperm_er1.trans (Finset.toList_insert hp1_not_er)))
  have hperm_R : (p :: (plist'.eraseIdx jfin.1).eraseIdx ifin.1).Perm R.paths.toList :=
    (List.Perm.cons p hperm_er2).trans (Finset.toList_insert (Finset.notMem_erase p R.paths) |>.symm.trans
      (by rw [Finset.insert_erase hp]))
  obtain ⟨_, hslot_rest, hrem_rest⟩ := eraseIdx_rawCode_props Q R' plist' hperm' hslots' jfin
  have hslot_j : slotAt (rawCodeOfRecordQ Q R') jfin.1 = tokOfPath Q p₂ := by
    rw [hslots' jfin, hj_eq]
  have hslot_i : slotAt (removeSlot (rawCodeOfRecordQ Q R') jfin.1) ifin.1 = tokOfPath Q p₁ := by
    rw [hslot_rest ifin, hi_eq]
  have hrem_ij : insertT (removeSlot (removeSlot (rawCodeOfRecordQ Q R') jfin.1) ifin.1) (tokOfPath Q p) =
      rawCodeOfRecordQ Q R := by
    rw [hrem_rest ifin]
    have hltp : tokOfPath Q p < 256 :=
      Nat.lt_trans (tokOfPath_props Q p (R.valid p hp).1 (R.valid p hp).2).1 (by omega)
    have hlt_er2 : ∀ t ∈ ((plist'.eraseIdx jfin.1).eraseIdx ifin.1).map (tokOfPath Q), t < 256 := by
      intro t ht
      rcases List.mem_map.1 ht with ⟨q, hq, rfl⟩
      have hqR : q ∈ R.paths := Finset.mem_toList.1 (hperm_R.subset (List.mem_cons_of_mem _ hq))
      exact Nat.lt_trans (tokOfPath_props Q q (R.valid q hqR).1 (R.valid q hqR).2).1 (by omega)
    have hlen_er2 : (((plist'.eraseIdx jfin.1).eraseIdx ifin.1).map (tokOfPath Q)).length ≤ 3 := by
      have hp_len : (p :: (plist'.eraseIdx jfin.1).eraseIdx ifin.1).length = R.paths.card := by
        rw [hperm_R.length_eq, Finset.length_toList]
      have hR_le : R.paths.card ≤ 4 := R.card_le
      simp at hp_len ⊢; omega
    rw [← rawCodeOfList_cons hltp hlt_er2 hlen_er2]
    change rawCodeOfList ((p :: (plist'.eraseIdx jfin.1).eraseIdx ifin.1).map (tokOfPath Q)) =
      rawCodeOfList (R.paths.toList.map (tokOfPath Q))
    exact rawCodeOfList_perm_eq (hperm_R.map (tokOfPath Q)) (by
      rw [List.length_map, hperm_R.length_eq, Finset.length_toList]; exact R.card_le)
  exact ⟨jfin, hj_eq, ifin, hi_eq, hslot_j, hslot_i, hrem_ij⟩

theorem mkTok_merge_eq (Q : Heads.TypeQ adj) (p p₁ p₂ : List (Fin n))
    (hp : IsExteriorPath adj Q.core p) (hh : ∃ i : Fin 4, ∃ x, p.head? = some x ∧ adj (Q.h i) x)
    (hp1 : IsExteriorPath adj Q.core p₁) (hh1 : ∃ i : Fin 4, ∃ x, p₁.head? = some x ∧ adj (Q.h i) x)
    (hp2 : IsExteriorPath adj Q.core p₂) (hh2 : ∃ i : Fin 4, ∃ x, p₂.head? = some x ∧ adj (Q.h i) x)
    (happ : p₁ ++ p₂ = p) :
    mkTok (tokA (tokOfPath Q p₁)) (tokB (tokOfPath Q p₂)) false = tokOfPath Q p := by
  have htp := tokOfPath_props Q p hp hh
  have htp1 := tokOfPath_props Q p₁ hp1 hh1
  have htp2 := tokOfPath_props Q p₂ hp2 hh2
  have hhead_eq : p₁.head hp1.1 = p.head hp.1 := by
    obtain ⟨a, as, h1⟩ := List.exists_cons_of_ne_nil hp1.1
    have ho : p₁.head? = p.head? := by rw [← happ, h1]; rfl
    rw [List.head?_eq_some_head hp1.1, List.head?_eq_some_head hp.1, Option.some.injEq] at ho
    exact ho
  have hlast_eq : p₂.getLast hp2.1 = p.getLast hp.1 := by
    have ho : p₂.getLast? = p.getLast? := by
      rw [← happ, List.getLast?_append_of_ne_nil _ hp2.1]
    rw [List.getLast?_eq_some_getLast hp2.1, List.getLast?_eq_some_getLast hp.1, Option.some.injEq] at ho
    exact ho
  have hlen2 : 2 ≤ p.length := by
    rw [← happ, List.length_append]
    have := List.length_pos_of_ne_nil hp1.1
    have := List.length_pos_of_ne_nil hp2.1
    omega
  have hnsing : tokSing (tokOfPath Q p) = false := by
    rw [htp.2.2.2]; exact decide_eq_false (by omega)
  have hp_lt : tokOfPath Q p < 240 := by
    unfold tokSing at hnsing; simp only [decide_eq_false_iff_not, not_le] at hnsing; exact hnsing
  rw [htp1.2.1, htp2.2.2.1, hhead_eq, hlast_eq, ← htp.2.1, ← htp.2.2.1]
  unfold tokA tokB mkTok
  simp only [hp_lt, ↓reduceIte, Bool.false_eq_true]
  omega

def invStep1 (par mode pm u : ℕ) (j : Fin 4) : Bool :=
  let y := slotAt u j.1
  !(y >= 255) && ((pm >>> tokA y) &&& 1 == 1) &&
  tokSing y && (mode == 0 || mode == 2) && removeSlot u j.1 == par

def invStep2 (par mode pm sel u : ℕ) (j : Fin 4) (i : Fin 3) : Bool :=
  let y := slotAt u j.1
  let rest := removeSlot u j.1
  let x := slotAt rest i.1
  !(y >= 255) && ((pm >>> tokA y) &&& 1 == 1) &&
  !(mode == 1 && !tokSing y) &&
  !(x >= 255) &&
  !((mode == 2 || mode == 3) && ((pm >>> tokB x) &&& 1 == 1)) &&
  !(sel != 255 && mkTok (tokA x) (tokB y) false != sel) &&
  insertT (removeSlot rest i.1) (mkTok (tokA x) (tokB y) false) == par

def invStepJ (par mode pm sel u : ℕ) (j : ℕ) (acc : ℕ) : ℕ :=
  let y := slotAt u j
  if y >= 255 then acc
  else
    let c := tokA y; let b := tokB y; let sing := tokSing y
    if !(((pm >>> c) &&& 1) == 1) then acc
    else
      let rest := removeSlot u j
      let acc1 := if sing && (mode == 0 || mode == 2) && rest == par then acc + 1 else acc
      if mode == 1 && !sing then acc1
      else
        [0, 1, 2].foldl (fun acc2 i =>
          let x := slotAt rest i
          if x >= 255 then acc2
          else
            let a := tokA x; let d := tokB x
            if (mode == 2 || mode == 3) && ((pm >>> d) &&& 1) == 1 then acc2
            else
              let merged := mkTok a b false
              if sel != 255 && merged != sel then acc2
              else if insertT (removeSlot rest i) merged == par then acc2 + 1 else acc2) acc1

theorem invStepJ_eq (par mode pm sel u : ℕ) (j : Fin 4) (acc : ℕ) :
    invStepJ par mode pm sel u j.1 acc =
      acc + (if invStep1 par mode pm u j then 1 else 0) +
        ((if invStep2 par mode pm sel u j 0 then 1 else 0) +
         (if invStep2 par mode pm sel u j 1 then 1 else 0) +
         (if invStep2 par mode pm sel u j 2 then 1 else 0)) := by
  unfold invStepJ invStep1 invStep2
  by_cases h1 : slotAt u j.1 >= 255
  · simp [h1]
  · simp only [h1, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
    by_cases h2 : ((pm >>> tokA (slotAt u j.1)) &&& 1 == 1) = true
    · simp only [h2, Bool.not_true, ↓reduceIte, Bool.true_and, Bool.not_false]
      by_cases h3 : (mode == 1 && !tokSing (slotAt u j.1)) = true
      · have hm1 : mode = 1 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at h3; exact h3.1
        have hsing : tokSing (slotAt u j.1) = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3; exact h3.2
        simp [h3, hm1, hsing]
      · have h3f : (mode == 1 && !tokSing (slotAt u j.1)) = false := Bool.eq_false_iff.2 h3
        have hstepI : ∀ (i : Fin 3) (a2 : ℕ),
            (let rest := removeSlot u j.1
             let x := slotAt rest i.1
             if x >= 255 then a2
             else
               let a := tokA x; let d := tokB x
               if (mode == 2 || mode == 3) && ((pm >>> d) &&& 1) == 1 then a2
               else
                 let merged := mkTok a (tokB (slotAt u j.1)) false
                 if sel != 255 && merged != sel then a2
                 else if insertT (removeSlot rest i.1) merged == par then a2 + 1 else a2) =
            a2 + (if invStep2 par mode pm sel u j i then 1 else 0) := by
          intro i a2
          unfold invStep2
          simp only [h1, h2, h3f, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp_all <;> tauto
        have hstep0 := hstepI 0
        have hstep1 := hstepI 1
        have hstep2 := hstepI 2
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hstep0 hstep1 hstep2
        simp only [h3f, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.true_and,
          List.foldl_cons, List.foldl_nil]
        rw [hstep2, hstep1, hstep0]
        unfold invStep2
        simp only [h1, h2, h3f, decide_false, Bool.not_false, Bool.true_and]
        cases (tokSing (slotAt u j.1) && (mode == 0 || mode == 2) && removeSlot u j.1 == par) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · have h2f : (((pm >>> tokA (slotAt u j.1)) &&& 1) == 1) = false := Bool.eq_false_iff.2 h2
      rw [h2f]; simp

theorem invOp_eq_card_sum (par mode pm sel u : ℕ) :
    invOp par mode pm sel u =
      (Finset.univ.filter fun j : Fin 4 => invStep1 par mode pm u j = true).card +
      (Finset.univ.filter fun ji : Fin 4 × Fin 3 => invStep2 par mode pm sel u ji.1 ji.2 = true).card := by
  have hinv : invOp par mode pm sel u = [0, 1, 2, 3].foldl (fun acc j => invStepJ par mode pm sel u j acc) 0 := rfl
  rw [hinv]
  simp only [List.foldl_cons, List.foldl_nil]
  have h0 : invStepJ par mode pm sel u 0 0 = _ := invStepJ_eq par mode pm sel u 0 0
  have h1 : ∀ a, invStepJ par mode pm sel u 1 a = _ := fun a => invStepJ_eq par mode pm sel u 1 a
  have h2 : ∀ a, invStepJ par mode pm sel u 2 a = _ := fun a => invStepJ_eq par mode pm sel u 2 a
  have h3 : ∀ a, invStepJ par mode pm sel u 3 a = _ := fun a => invStepJ_eq par mode pm sel u 3 a
  rw [h3, h2, h1, h0]
  have hc1 : (Finset.univ.filter fun j : Fin 4 => invStep1 par mode pm u j = true).card =
      (if invStep1 par mode pm u 0 then 1 else 0) +
      (if invStep1 par mode pm u 1 then 1 else 0) +
      (if invStep1 par mode pm u 2 then 1 else 0) +
      (if invStep1 par mode pm u 3 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
  have hc2 : (Finset.univ.filter fun ji : Fin 4 × Fin 3 => invStep2 par mode pm sel u ji.1 ji.2 = true).card =
      ∑ j : Fin 4, ∑ i : Fin 3, (if invStep2 par mode pm sel u j i then 1 else 0) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [hc1, hc2, Fin.sum_univ_four]
  simp_rw [Fin.sum_univ_three]
  omega

private theorem card_le_of_rel_inj {α β : Type*} [Inhabited β]
    (S : Finset α) (T : Finset β) (Rel : α → β → Prop)
    (htot : ∀ a ∈ S, ∃ b ∈ T, Rel a b)
    (hinj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, ∀ b, Rel a₁ b → Rel a₂ b → a₁ = a₂) :
    S.card ≤ T.card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun a => if h : a ∈ S then Classical.choose (htot a h) else default) ?_ ?_
  · intro a ha
    have ha' : a ∈ S := Finset.mem_coe.1 ha
    dsimp only
    rw [dif_pos ha']
    exact Finset.mem_coe.2 (Classical.choose_spec (htot a ha')).1
  · intro a₁ ha₁ a₂ ha₂ heq
    have ha₁' : a₁ ∈ S := Finset.mem_coe.1 ha₁
    have ha₂' : a₂ ∈ S := Finset.mem_coe.1 ha₂
    dsimp only at heq
    rw [dif_pos ha₁', dif_pos ha₂'] at heq
    have h1 := (Classical.choose_spec (htot a₁ ha₁')).2
    have h2 := (Classical.choose_spec (htot a₂ ha₂')).2
    rw [heq] at h1
    exact hinj a₁ ha₁' a₂ ha₂' _ h1 h2

theorem fib_card_le_invOp (Q : Heads.TypeQ adj) (par mode pm sel : ℕ)
    (PSet : Finset (LRecQ Q)) (MSet : Finset (Fin n))
    (Pairs : LRecQ Q → Fin n → Prop) (step : LRecQ Q → Fin n → LRecQ Q)
    (R' : LRecQ Q)
    [inst : DecidablePred fun pm_pair : LRecQ Q × Fin n => Pairs pm_pair.1 pm_pair.2 ∧ step pm_pair.1 pm_pair.2 = R']
    (hwit : ∀ (plist' : List (List (Fin n))), plist'.Perm R'.paths.toList →
      (∀ k : Fin plist'.length, slotAt (rawCodeOfRecordQ Q R') k.1 = tokOfPath Q plist'[k]) →
      ∀ R ∈ PSet, ∀ z ∈ MSet, Pairs R z → step R z = R' →
        (∃ j : Fin plist'.length, plist'[j] = [z] ∧ [z] ∉ R.paths ∧
          R'.paths = insert [z] R.paths ∧
          ∀ h4 : j.1 < 4, invStep1 par mode pm (rawCodeOfRecordQ Q R') ⟨j.1, h4⟩ = true) ∨
        (∃ p₁ p₂ : List (Fin n), p₁ ≠ [] ∧ p₂ ≠ [] ∧ p₁ ++ p₂ ∈ R.paths ∧ p₂.head? = some z ∧
          p₁ ≠ p₂ ∧ p₁ ∉ R.paths.erase (p₁ ++ p₂) ∧ p₂ ∉ insert p₁ (R.paths.erase (p₁ ++ p₂)) ∧
          R'.paths = insert p₂ (insert p₁ (R.paths.erase (p₁ ++ p₂))) ∧
          ∃ j : Fin plist'.length, plist'[j] = p₂ ∧
            ∃ i : Fin (plist'.eraseIdx j.1).length, (plist'.eraseIdx j.1)[i] = p₁ ∧
              ∀ (h4 : j.1 < 4) (h3 : i.1 < 3),
                invStep2 par mode pm sel (rawCodeOfRecordQ Q R') ⟨j.1, h4⟩ ⟨i.1, h3⟩ = true)) :
    (@Finset.filter _ (fun pm_pair => Pairs pm_pair.1 pm_pair.2 ∧ step pm_pair.1 pm_pair.2 = R') inst (PSet ×ˢ MSet)).card ≤
      invOp par mode pm sel (rawCodeOfRecordQ Q R') := by
  let fib := @Finset.filter _ (fun pm_pair => Pairs pm_pair.1 pm_pair.2 ∧ step pm_pair.1 pm_pair.2 = R') inst (PSet ×ˢ MSet)
  let u := rawCodeOfRecordQ Q R'
  let S1 := Finset.univ.filter fun j : Fin 4 => invStep1 par mode pm u j = true
  let S2 := Finset.univ.filter fun ji : Fin 4 × Fin 3 => invStep2 par mode pm sel u ji.1 ji.2 = true
  rw [invOp_eq_card_sum par mode pm sel u]
  obtain ⟨plist', hperm', hlen_pl', hslots'⟩ := rawCode_slot_perm Q R'
  have hpl_le4 : plist'.length ≤ 4 := hlen_pl' ▸ R'.card_le
  let spec (rz : LRecQ Q × Fin n) : Prop :=
    ∃ j : Fin plist'.length, plist'[j] = [rz.2] ∧ [rz.2] ∉ rz.1.paths ∧
      R'.paths = insert [rz.2] rz.1.paths ∧
      ∀ h4 : j.1 < 4, invStep1 par mode pm u ⟨j.1, h4⟩ = true
  have hpart := Finset.card_filter_add_card_filter_not (s := fib) spec
  have hle1 : (fib.filter spec).card ≤ S1.card := by
    refine card_le_of_rel_inj (fib.filter spec) S1
      (fun rz b => ∃ j : Fin plist'.length, j.1 = b.1 ∧ plist'[j] = [rz.2] ∧
        [rz.2] ∉ rz.1.paths ∧ R'.paths = insert [rz.2] rz.1.paths) ?_ ?_
    · intro rz hmem
      obtain ⟨j, hj1, hj2, hj3, hj4⟩ := (Finset.mem_filter.1 hmem).2
      have h4 : j.1 < 4 := Nat.lt_of_lt_of_le j.2 hpl_le4
      exact ⟨⟨j.1, h4⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj4 h4⟩, j, rfl, hj1, hj2, hj3⟩
    · intro a _ b _ _ ⟨ja, hja0, hja1, hja2, hja3⟩ ⟨jb, hjb0, hjb1, hjb2, hjb3⟩
      have hj_eq : ja = jb := Fin.ext (hja0.trans hjb0.symm)
      have hsing : [a.2] = [b.2] := hja1.symm.trans (congrArg (plist'[·]) hj_eq |>.trans hjb1)
      have hz_eq : a.2 = b.2 := List.singleton_inj.1 hsing
      have hpaths_eq : a.1.paths = b.1.paths := by
        rw [show a.1.paths = R'.paths.erase [a.2] by rw [hja3, Finset.erase_insert hja2],
            show b.1.paths = R'.paths.erase [b.2] by rw [hjb3, Finset.erase_insert hjb2], hz_eq]
      exact Prod.ext (lrecQ_ext hpaths_eq) hz_eq
  have hle2 : (fib.filter fun rz => ¬ spec rz).card ≤ S2.card := by
    refine card_le_of_rel_inj (fib.filter fun rz => ¬ spec rz) S2
      (fun rz ji => ∃ p₁ p₂ : List (Fin n),
        p₁ ++ p₂ ∈ rz.1.paths ∧ p₂.head? = some rz.2 ∧
        p₁ ∉ rz.1.paths.erase (p₁ ++ p₂) ∧ p₂ ∉ insert p₁ (rz.1.paths.erase (p₁ ++ p₂)) ∧
        R'.paths = insert p₂ (insert p₁ (rz.1.paths.erase (p₁ ++ p₂))) ∧
        ∃ j : Fin plist'.length, j.1 = ji.1.1 ∧ plist'[j] = p₂ ∧
          ∃ i : Fin (plist'.eraseIdx j.1).length, i.1 = ji.2.1 ∧ (plist'.eraseIdx j.1)[i] = p₁) ?_ ?_
    · intro rz hmem
      have h : rz ∈ fib ∧ ¬ spec rz := Finset.mem_filter.1 hmem
      have h2 := (hwit plist' hperm' hslots' rz.1
        (Finset.mem_product.1 (Finset.mem_filter.1 h.1).1).1
        rz.2 (Finset.mem_product.1 (Finset.mem_filter.1 h.1).1).2
        (Finset.mem_filter.1 h.1).2.1 (Finset.mem_filter.1 h.1).2.2).resolve_left h.2
      obtain ⟨p₁, p₂, _, _, hpp, hhead, _, hner1, hner2, hR', j, hj, i, hi, hinv⟩ := h2
      have hj4 : j.1 < 4 := Nat.lt_of_lt_of_le j.2 hpl_le4
      have hi3 : i.1 < 3 := by
        have hi_lt : i.1 < (plist'.eraseIdx j.1).length := i.2
        have hi_len : (plist'.eraseIdx j.1).length = plist'.length - 1 := List.length_eraseIdx_of_lt j.2
        omega
      exact ⟨(⟨j.1, hj4⟩, ⟨i.1, hi3⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, hinv hj4 hi3⟩,
        p₁, p₂, hpp, hhead, hner1, hner2, hR', j, rfl, hj, i, rfl, hi⟩
    · intro a _ b _ ji
        ⟨p1a, p2a, hppa, hheada, hner1a, hner2a, hR'a, ja, hja0, hja1, ia, hia0, hia1⟩
        ⟨p1b, p2b, hppb, hheadb, hner1b, hner2b, hR'b, jb, hjb0, hjb1, ib, hib0, hib1⟩
      have hjeq : ja = jb := Fin.ext (hja0.trans hjb0.symm)
      subst hjeq
      have hieq : ia = ib := Fin.ext (hia0.trans hib0.symm)
      subst hieq
      have hp2_eq : p2a = p2b := hja1.symm.trans hjb1
      have hp1_eq : p1a = p1b := hia1.symm.trans hib1
      subst hp2_eq
      subst hp1_eq
      have hz_eq : a.2 = b.2 := Option.some.inj (hheada.symm.trans hheadb)
      have hpaths_eq : a.1.paths = b.1.paths := by
        have ha_ins : a.1.paths = insert (p1a ++ p2a) ((R'.paths.erase p2a).erase p1a) := by
          rw [hR'a, Finset.erase_insert hner2a, Finset.erase_insert hner1a, Finset.insert_erase hppa]
        have hb_ins : b.1.paths = insert (p1a ++ p2a) ((R'.paths.erase p2a).erase p1a) := by
          rw [hR'b, Finset.erase_insert hner2b, Finset.erase_insert hner1b, Finset.insert_erase hppb]
        rw [ha_ins, hb_ins]
      exact Prod.ext (lrecQ_ext hpaths_eq) hz_eq
  change fib.card ≤ S1.card + S2.card
  omega

theorem isHeadPoolSubset_outlets_le (Q : Heads.TypeQ adj) (hQ : ∀ i : Fin 4, 4 ≤ Q.outletCount i)
    (pm : ℕ) (hsub : isHeadPoolSubset pm = true) :
    4 ≤ (Finset.univ.filter fun z : Fin n => z ∉ Q.core ∧ ((pm >>> qCol Q z) &&& 1) == 1).card := by
  unfold isHeadPoolSubset at hsub
  rw [List.any_eq_true] at hsub
  obtain ⟨h, hh_mem, hh_all⟩ := hsub
  have hh4 : h < 4 := by simp at hh_mem; rcases hh_mem with rfl | rfl | rfl | rfl <;> omega
  let hf : Fin 4 := ⟨h, hh4⟩
  have hsub_out : Q.outlets hf ⊆
      Finset.univ.filter fun z : Fin n => z ∉ Q.core ∧ ((pm >>> qCol Q z) &&& 1) == 1 := by
    intro z hz
    have hzm := (mem_outlets_iff_qCol Q hf z).1 hz
    rw [starContextOfTypeQ_K] at hzm
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hzm.1, ?_⟩
    have hc_lt := qCol_lt_16 Q z
    have hbit := (qCol_bit_iff Q z hf).2 hzm.2
    rw [List.all_eq_true] at hh_all
    have hspec := hh_all (qCol Q z) (List.mem_range.2 hc_lt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hspec
    rcases hspec with hfalse | htrue
    · exact absurd hbit hfalse
    · exact htrue
  exact (hQ hf).trans (Finset.card_le_card hsub_out)

noncomputable def markStepQ (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (hcard : R.paths.card ≤ 3) (z : Fin n) (hzK : z ∉ Q.core)
    (hz_head : ∃ i : Fin 4, adj (Q.h i) z)
    (hnotStart : ∀ q ∈ R.paths, q.head? ≠ some z) : LRecQ Q :=
  if hex : ∃ q ∈ R.paths, z ∈ q then
    let q := Classical.choose hex
    let hq : q ∈ R.paths ∧ z ∈ q := Classical.choose_spec hex
    let sp := splitBefore z q
    have hsp := splitBefore_valid adj Q.core z (R.valid q hq.1).1 hq.2 (hnotStart q hq.1)
    have hhead1 : ∃ i : Fin 4, ∃ x, sp.1.head? = some x ∧ adj (Q.h i) x := by
      obtain ⟨i, x, hxh, hadjx⟩ := (R.valid q hq.1).2
      refine ⟨i, x, ?_, hadjx⟩
      have hne_xz : x ≠ z := fun e => hnotStart q hq.1 (e ▸ hxh)
      obtain ⟨a, as, hq_eq⟩ := List.exists_cons_of_ne_nil (R.valid q hq.1).1.1
      rw [hq_eq] at hxh
      simp only [List.head?_cons, Option.some.injEq] at hxh
      subst hxh
      rw [show sp = splitBefore z q from rfl, hq_eq]
      simp [splitBefore, hne_xz]
    have hhead2 : ∃ i : Fin 4, ∃ x, sp.2.head? = some x ∧ adj (Q.h i) x := by
      obtain ⟨i, hi⟩ := hz_head
      exact ⟨i, z, splitBefore_snd_head z q hq.2, hi⟩
    splitSlotLRecQ Q R hcard q hq.1 sp.1 sp.2 (splitBefore_append z q)
      hsp.2.2 hsp.1 hsp.2.1 hhead1 hhead2
  else
    insertSingletonLRecQ Q R hcard z hzK hz_head (fun q hq hmem => hex ⟨q, hq, hmem⟩)

def packV (w : Fin 4 → Fin 256) : ℕ := pack4 (w 0).1 (w 1).1 (w 2).1 (w 3).1

theorem slotAt_packV (w : Fin 4 → Fin 256) (i : Fin 4) : slotAt (packV w) i.1 = (w i).1 := by
  obtain ⟨h0, h1, h2, h3⟩ :=
    DenseQReplay.slotAt_pack4 (w 0).1 (w 1).1 (w 2).1 (w 3).1 (w 0).2 (w 1).2 (w 2).2 (w 3).2
  fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

theorem slotAt_lt_256 (w k : ℕ) : slotAt w k < 256 := Nat.lt_succ_of_le Nat.and_le_right

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem pack4_slotAt (w : ℕ) (hw : w < 4294967296) :
    pack4 (slotAt w 0) (slotAt w 1) (slotAt w 2) (slotAt w 3) = w := by
  have hs : ∀ k i, (slotAt w k).testBit i = (w.testBit (8 * k + i) && decide (i < 8)) := by
    intro k i
    unfold slotAt
    rw [Nat.testBit_and, Nat.testBit_shiftRight, DenseQReplay.testBit_255_ra]
  apply Nat.eq_of_testBit_eq
  intro i
  unfold pack4
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, hs]
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ 32 ≤ i) with
    h | h | h | h | h
  · simp [h, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
  · simp [h.1, show ¬ i < 8 by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
      show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · simp [h.1, show ¬ i < 8 by omega, show 8 ≤ i by omega, show ¬ 24 ≤ i by omega,
      show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
  · simp [h.1, show ¬ i < 8 by omega, show 8 ≤ i by omega, show 16 ≤ i by omega,
      show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega, show i - 24 < 8 by omega,
      show 24 + (i - 24) = i by omega]
  · have hb : w.testBit i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hw (by rw [show (4294967296 : ℕ) = 2 ^ 32 from rfl]; exact Nat.pow_le_pow_right (by omega) h))
    simp [hb, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
      show ¬ i - 24 < 8 by omega]

noncomputable def vecQ (Q : Heads.TypeQ adj) (R : LRecQ Q) : Fin 4 → Fin 256 :=
  fun i => ⟨slotAt (rawCodeOfRecordQ Q R) i.1, slotAt_lt_256 _ _⟩

theorem packV_vecQ (Q : Heads.TypeQ adj) (R : LRecQ Q) : packV (vecQ Q R) = rawCodeOfRecordQ Q R :=
  pack4_slotAt _ (rawCodeOfRecordQ_lt_and_sorted Q R).1

def ValidQ (par mode pm sel : ℕ) : Prop :=
  match mode with
  | 0 => sel = 255 ∧ isHeadPoolSubset pm = true
  | 1 => sel < 240 ∧ tokB sel ≠ 0 ∧ pm = 1 <<< tokB sel
  | 2 => sel = 255 ∧ countPoolA par pm = 0 ∧ isHeadPoolSubset pm = true
  | _ => sel < 240 ∧ (pm >>> tokA sel) &&& 1 = 0 ∧ (pm >>> tokB sel) &&& 1 = 1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem denseQ_h6 (Q : Heads.TypeQ adj) (hQ : ∀ i : Fin 4, 4 ≤ Q.outletCount i)
    (v : Fin 4 → Fin 256) (par : ℕ) (hpar : packV v = par) (mode pm sel : ℕ) (hpar_len : lenT par < 4)
    (hmode_lt : mode < 4) (hpm0 : (pm &&& 1 == 0) = true) (hvalid : ValidQ par mode pm sel) :
    budgetOp par mode pm sel * (Finset.univ.filter fun R : LRecQ Q => vecQ Q R = v).card ≤
      ∑ w, invOp par mode pm sel (packV w) *
        (Finset.univ.filter fun R : LRecQ Q => vecQ Q R = w).card := by
  let PSet : Finset (LRecQ Q) := Finset.univ.filter fun R : LRecQ Q => vecQ Q R = v
  let CSet : Finset (LRecQ Q) := Finset.univ
  have hR_raw : ∀ R ∈ PSet, rawCodeOfRecordQ Q R = par := fun R hR => by
    rw [← packV_vecQ, (Finset.mem_filter.1 hR).2, hpar]
  have hR_card3 : ∀ R ∈ PSet, R.paths.card ≤ 3 := fun R hR => by
    rw [← lenT_rawCodeOfRecordQ Q R, hR_raw R hR]
    omega
  have hz_head_of_pm : ∀ z : Fin n, ((pm >>> qCol Q z) &&& 1 == 1) = true →
      ∃ i : Fin 4, adj (Q.h i) z := fun z hbit => by
    apply (qCol_pos_iff Q z).1
    intro h0
    rw [h0, Nat.shiftRight_zero] at hbit
    simp only [beq_iff_eq] at hpm0 hbit
    omega
  rcases (by omega : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3) with rfl | rfl | rfl | rfl
  ·
    obtain ⟨hsel255, hisHead⟩ := hvalid
    let MSet : Finset (Fin n) := Finset.univ.filter fun z : Fin n =>
      z ∉ Q.core ∧ ((pm >>> qCol Q z) &&& 1) == 1
    have hM_card : 4 ≤ MSet.card := isHeadPoolSubset_outlets_le Q hQ pm hisHead
    let Pairs : LRecQ Q → Fin n → Prop := fun R z => ∀ q ∈ R.paths, q.head? ≠ some z
    let step : LRecQ Q → Fin n → LRecQ Q := fun R z =>
      if h : R ∈ PSet ∧ z ∈ MSet then
        let hm := Finset.mem_filter.1 h.2
        if hp : Pairs R z then
          markStepQ Q R (hR_card3 R h.1) z hm.2.1 (hz_head_of_pm z hm.2.2) hp
        else R
      else R
    refine double_count_parent_child PSet CSet MSet (vecQ Q) Finset.univ Pairs step
      (budgetOp par 0 pm sel) (fun w => invOp par 0 pm sel (packV w))
      (fun _ _ _ _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro R hR
      have hbad_le : (MSet.filter fun z => ¬ Pairs R z).card ≤ countPoolA par pm := by
        obtain ⟨plist, hp_perm, _, hslots⟩ := rawCode_slot_perm Q R
        have hlen_pl : plist.length ≤ 4 := hp_perm.length_eq ▸ Finset.length_toList _ ▸ R.card_le
        let fBad : Fin 4 → Finset (Fin n) := fun j =>
          if hj : j.1 < plist.length then
            match plist[j.1].head? with
            | none => ∅
            | some x => if x ∈ MSet then {x} else ∅
          else ∅
        have hsub : MSet.filter (fun z => ¬ Pairs R z) ⊆ Finset.univ.biUnion fBad := by
          intro z hz
          simp only [Finset.mem_filter, Pairs, not_forall, Classical.not_not] at hz
          obtain ⟨hzM, q, hqR, hqh⟩ := hz
          have hq_pl : q ∈ plist := hp_perm.symm.subset (Finset.mem_toList.2 hqR)
          obtain ⟨j, hj⟩ := List.mem_iff_getElem.1 hq_pl
          have hj4 : j < 4 := Nat.lt_of_lt_of_le hj.1 hlen_pl
          refine Finset.mem_biUnion.2 ⟨⟨j, hj4⟩, Finset.mem_univ _, ?_⟩
          simp [fBad, hj.1, hj.2, hqh, hzM]
        have hj_le : ∀ j : Fin 4, (fBad j).card ≤
            if slotAt par j.1 < 255 && ((pm >>> tokA (slotAt par j.1)) &&& 1) == 1 then 1 else 0 := by
          intro j
          dsimp [fBad]
          by_cases hj : j.1 < plist.length
          · rw [dif_pos hj]
            have hslot_eq : slotAt par j.1 = tokOfPath Q plist[j.1] := by
              rw [← hR_raw R hR]; exact hslots ⟨j.1, hj⟩
            have hqR : plist[j.1] ∈ R.paths :=
              Finset.mem_toList.1 (hp_perm.subset (List.getElem_mem hj))
            have hvp := (R.valid _ hqR).1
            have hvp2 := (R.valid _ hqR).2
            have htp := tokOfPath_props Q plist[j.1] hvp hvp2
            rw [hslot_eq, List.head?_eq_some_head hvp.1]
            dsimp only
            by_cases hxM : plist[j.1].head hvp.1 ∈ MSet
            · have hbit := (Finset.mem_filter.1 hxM).2.2
              rw [if_pos hxM, Finset.card_singleton, if_pos (by rw [htp.2.1, hbit]; simp [htp.1])]
            · rw [if_neg hxM, Finset.card_empty]; exact Nat.zero_le _
          · rw [dif_neg hj, Finset.card_empty]; exact Nat.zero_le _
        calc (MSet.filter fun z => ¬ Pairs R z).card
            ≤ (Finset.univ.biUnion fBad).card := Finset.card_le_card hsub
          _ ≤ ∑ j : Fin 4, (fBad j).card := Finset.card_biUnion_le
          _ ≤ ∑ j : Fin 4, (if slotAt par j.1 < 255 && ((pm >>> tokA (slotAt par j.1)) &&& 1) == 1 then 1 else 0) :=
              Finset.sum_le_sum fun j _ => hj_le j
          _ = countPoolA par pm := by
              rw [Fin.sum_univ_four]; unfold countPoolA; rfl
      have hpart := Finset.card_filter_add_card_filter_not (s := MSet) (fun z => Pairs R z)
      change 4 - countPoolA par pm ≤ (MSet.filter fun z => Pairs R z).card
      omega
    · intro R' _
      change _ ≤ invOp _ _ _ _ (packV (vecQ Q R'))
      rw [packV_vecQ]
      refine fib_card_le_invOp Q par 0 pm sel PSet MSet Pairs step R' fun plist' hperm' hslots' R hR z hzM hP hstep => ?_
      have hzM' := Finset.mem_filter.1 hzM
      have hstep' : markStepQ Q R (hR_card3 R hR) z hzM'.2.1 (hz_head_of_pm z hzM'.2.2) hP = R' := by
        simpa [step, hR, hzM, hP] using hstep
      by_cases hex : ∃ q ∈ R.paths, z ∈ q
      · right
        set q := Classical.choose hex
        have hq := Classical.choose_spec hex
        set sp := splitBefore z q
        have hsp := splitBefore_valid adj Q.core z (R.valid q hq.1).1 hq.2 (hP q hq.1)
        have hhead1 : ∃ i : Fin 4, ∃ x, sp.1.head? = some x ∧ adj (Q.h i) x := by
          obtain ⟨i, x, hxh, hadjx⟩ := (R.valid q hq.1).2
          refine ⟨i, x, ?_, hadjx⟩
          have hne_xz : x ≠ z := fun e => hP q hq.1 (e ▸ hxh)
          obtain ⟨a, as, hq_eq⟩ := List.exists_cons_of_ne_nil (R.valid q hq.1).1.1
          rw [hq_eq] at hxh
          simp only [List.head?_cons, Option.some.injEq] at hxh
          subst hxh
          rw [show sp = splitBefore z q from rfl, hq_eq]
          simp [splitBefore, hne_xz]
        have hhead2 : ∃ i : Fin 4, ∃ x, sp.2.head? = some x ∧ adj (Q.h i) x := by
          obtain ⟨i, hi⟩ := hz_head_of_pm z hzM'.2.2
          exact ⟨i, z, splitBefore_snd_head z q hq.2, hi⟩
        have hR'_paths : R'.paths = insert sp.2 (insert sp.1 (R.paths.erase q)) := by
          rw [← hstep']; unfold markStepQ; rw [dif_pos hex]; rfl
        have hhapp := splitBefore_append z q
        have hq_eq : sp.1 ++ sp.2 ∈ R.paths := hhapp ▸ hq.1
        have hp1_ne_p2 : sp.1 ≠ sp.2 := fun e => by
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil sp.1 hsp.1.1
          exact hsp.2.2 hx (e ▸ hx)
        have hp1_not_er : sp.1 ∉ R.paths.erase (sp.1 ++ sp.2) := fun h => by
          have hne : sp.1 ≠ sp.1 ++ sp.2 := (Finset.mem_erase.1 h).1
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil sp.1 hsp.1.1
          exact R.disjoint (Finset.mem_of_mem_erase h) hq_eq hne hx (List.mem_append_left _ hx)
        have hp2_not_er : sp.2 ∉ R.paths.erase (sp.1 ++ sp.2) := fun h => by
          have hne : sp.2 ≠ sp.1 ++ sp.2 := (Finset.mem_erase.1 h).1
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil sp.2 hsp.2.1.1
          exact R.disjoint (Finset.mem_of_mem_erase h) hq_eq hne hx (List.mem_append_right _ hx)
        have hp2_not_ins : sp.2 ∉ insert sp.1 (R.paths.erase (sp.1 ++ sp.2)) := fun h => by
          rcases Finset.mem_insert.1 h with h1 | h2
          · exact hp1_ne_p2 h1.symm
          · exact hp2_not_er h2
        obtain ⟨j, hj, i, hi, hslot_j, hslot_i, hrem_ij⟩ :=
          splitSlot_plist_recovery Q R R' q hq.1 sp.1 sp.2 hhapp hsp.2.2 hsp.1 hsp.2.1
            hR'_paths plist' hperm' hslots'
        have hR_paths : R'.paths = insert sp.2 (insert sp.1 (R.paths.erase (sp.1 ++ sp.2))) := by
          rw [hhapp]; exact hR'_paths
        refine ⟨sp.1, sp.2, hsp.1.1, hsp.2.1.1, hq_eq, splitBefore_snd_head z q hq.2,
          hp1_ne_p2, hp1_not_er, hp2_not_ins, hR_paths, j, hj, i, hi, fun h4 h3 => ?_⟩
        have hy_props := tokOfPath_props Q sp.2 hsp.2.1 hhead2
        have hx_props := tokOfPath_props Q sp.1 hsp.1 hhead1
        have hy_lt : slotAt (rawCodeOfRecordQ Q R') j.1 < 255 := by rw [hslot_j]; exact hy_props.1
        have hx_lt : slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1 < 255 := by rw [hslot_i]; exact hx_props.1
        have hy_head : sp.2.head hsp.2.1.1 = z := by
          have := splitBefore_snd_head z q hq.2
          rw [List.head?_eq_some_head hsp.2.1.1, Option.some.injEq] at this
          exact this
        have hpm_y : ((pm >>> tokA (slotAt (rawCodeOfRecordQ Q R') j.1)) &&& 1 == 1) = true := by
          rw [hslot_j, hy_props.2.1, hy_head]; exact hzM'.2.2
        have hmerge : mkTok (tokA (slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1))
            (tokB (slotAt (rawCodeOfRecordQ Q R') j.1)) false = tokOfPath Q q := by
          rw [hslot_i, hslot_j]
          exact mkTok_merge_eq Q q sp.1 sp.2 (R.valid q hq.1).1 (R.valid q hq.1).2
            hsp.1 hhead1 hsp.2.1 hhead2 hhapp
        have hpar_eq : insertT (removeSlot (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1)
            (tokOfPath Q q) = par := hrem_ij.trans (hR_raw R hR)
        unfold invStep2
        dsimp only
        rw [hpm_y, hmerge, hsel255, hpar_eq]
        simp [Nat.not_le.2 hy_lt, Nat.not_le.2 hx_lt]
      · left
        have hR'_paths : R'.paths = insert [z] R.paths := by
          rw [← hstep']; unfold markStepQ; rw [dif_neg hex]; rfl
        have hnot : [z] ∉ R.paths := fun h => hex ⟨[z], h, List.mem_cons_self⟩
        obtain ⟨j, hj, hslot_j, hrem_j⟩ :=
          insertSingleton_plist_recovery Q R R' z hR'_paths hnot plist' hperm' hslots'
        refine ⟨j, hj, hnot, hR'_paths, fun h4 => ?_⟩
        have hzp : IsExteriorPath adj Q.core [z] :=
          ⟨List.cons_ne_nil _ _, List.nodup_singleton z, List.isChain_singleton z,
            fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hzM'.2.1⟩
        have hzh : ∃ i : Fin 4, ∃ x, ([z] : List (Fin n)).head? = some x ∧ adj (Q.h i) x := by
          obtain ⟨i, hi⟩ := hz_head_of_pm z hzM'.2.2
          exact ⟨i, z, rfl, hi⟩
        have htp := tokOfPath_props Q [z] hzp hzh
        have hy_lt : slotAt (rawCodeOfRecordQ Q R') j.1 < 255 := by rw [hslot_j]; exact htp.1
        have hsing : tokSing (slotAt (rawCodeOfRecordQ Q R') j.1) = true := by
          rw [hslot_j, htp.2.2.2]; simp
        have hpm_y : ((pm >>> tokA (slotAt (rawCodeOfRecordQ Q R') j.1)) &&& 1 == 1) = true := by
          rw [hslot_j, htp.2.1]; exact hzM'.2.2
        have hrem_par : removeSlot (rawCodeOfRecordQ Q R') j.1 = par := hrem_j.trans (hR_raw R hR)
        unfold invStep1
        dsimp only
        rw [hpm_y, hsing, hrem_par]
        simp [Nat.not_le.2 hy_lt]
  ·
    obtain ⟨hsel_lt, htokB_ne, rfl⟩ := hvalid
    let MSet : Finset (Fin n) := Finset.univ
    let Pairs : LRecQ Q → Fin n → Prop := fun R z =>
      ∃ p ∈ R.paths, tokOfPath Q p = sel ∧ p.getLast? = some z
    let step : LRecQ Q → Fin n → LRecQ Q := fun R z =>
      if h : R ∈ PSet ∧ Pairs R z then
        let p := Classical.choose h.2
        have hp : p ∈ R.paths ∧ tokOfPath Q p = sel ∧ p.getLast? = some z := Classical.choose_spec h.2
        have hp_ext := (R.valid p hp.1).1
        have hp_hh := (R.valid p hp.1).2
        have htp := tokOfPath_props Q p hp_ext hp_hh
        have hlen_ne1 : p.length ≠ 1 := fun h1 => by
          have hsing : tokSing sel = true := by rw [← hp.2.1, htp.2.2.2]; exact decide_eq_true h1
          unfold tokSing at hsing; simp only [decide_eq_true_eq] at hsing; omega
        have hp1_ne : p.dropLast ≠ [] := fun h0 => by
          have hlen1 : p.length = 1 := by
            have := congrArg List.length (List.dropLast_append_getLast hp_ext.1)
            rw [h0, List.nil_append, List.length_singleton] at this; exact this.symm
          exact hlen_ne1 hlen1
        have hhapp : p.dropLast ++ [p.getLast hp_ext.1] = p := List.dropLast_append_getLast hp_ext.1
        have hnd_app := List.nodup_append.1 (by rw [hhapp]; exact hp_ext.2.1 : (p.dropLast ++ [p.getLast hp_ext.1]).Nodup)
        have hch_app : (p.dropLast ++ [p.getLast hp_ext.1]).IsChain adj := by
          rw [hhapp]; exact hp_ext.2.2.1
        have hdisj12 : List.Disjoint p.dropLast [p.getLast hp_ext.1] :=
          fun a ha1 ha2 => hnd_app.2.2 a ha1 a ha2 rfl
        have hp1_ext : IsExteriorPath adj Q.core p.dropLast :=
          ⟨hp1_ne, hnd_app.1, hch_app.left_of_append, fun x hx => hp_ext.2.2.2 x (by rw [← hhapp]; exact List.mem_append_left _ hx)⟩
        have hp2_ext : IsExteriorPath adj Q.core [p.getLast hp_ext.1] :=
          ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _,
            fun x hx => hp_ext.2.2.2 x (by rw [← hhapp]; exact List.mem_append_right _ hx)⟩
        have hp1_hh : ∃ i : Fin 4, ∃ x, p.dropLast.head? = some x ∧ adj (Q.h i) x := by
          obtain ⟨i, x, hxh, hadjx⟩ := hp_hh
          refine ⟨i, x, ?_, hadjx⟩
          obtain ⟨a, as, hd⟩ := List.exists_cons_of_ne_nil hp1_ne
          rw [hd] at hhapp ⊢
          rw [← hhapp] at hxh
          simpa using hxh
        have hp2_hh : ∃ i : Fin 4, ∃ x, ([p.getLast hp_ext.1] : List (Fin n)).head? = some x ∧ adj (Q.h i) x := by
          have hcol_ne : qCol Q (p.getLast hp_ext.1) ≠ 0 := by
            rw [← htp.2.2.1, hp.2.1]; exact htokB_ne
          obtain ⟨i, hi⟩ := (qCol_pos_iff Q (p.getLast hp_ext.1)).1 hcol_ne
          exact ⟨i, p.getLast hp_ext.1, rfl, hi⟩
        splitSlotLRecQ Q R (hR_card3 R h.1) p hp.1 p.dropLast [p.getLast hp_ext.1]
          hhapp hdisj12 hp1_ext hp2_ext hp1_hh hp2_hh
      else R
    refine double_count_parent_child PSet CSet MSet (vecQ Q) Finset.univ Pairs step
      (budgetOp par 1 (1 <<< tokB sel) sel) (fun w => invOp par 1 (1 <<< tokB sel) sel (packV w))
      (fun _ _ _ _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro R hR
      obtain ⟨plist, hp_perm, _, hslots⟩ := rawCode_slot_perm Q R
      have hnd_pl : plist.Nodup := hp_perm.nodup_iff.2 (Finset.nodup_toList _)
      have hlen_pl : plist.length ≤ 4 := hp_perm.length_eq ▸ Finset.length_toList _ ▸ R.card_le
      have hge_255 := slotAt_rawCode_ge_eq_255 Q R plist hp_perm
      let goodSlots := Finset.univ.filter fun j : Fin plist.length => tokOfPath Q plist[j] == sel
      have hcount_eq : countSlot par sel = goodSlots.card := by
        have h4 : countSlot par sel = (Finset.univ.filter fun j : Fin 4 => slotAt par j.1 == sel).card := by
          rw [Finset.card_filter, Fin.sum_univ_four]
          unfold countSlot; rfl
        rw [h4]
        let emb : Fin plist.length → Fin 4 := fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 hlen_pl⟩
        refine (Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_).symm
        · intro j hj
          have hj' := (Finset.mem_filter.1 hj).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          have hslot := hR_raw R hR ▸ hslots j
          simpa [emb, hslot] using hj'
        · intro j₁ _ j₂ _ he
          exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) he)
        · intro k hk
          have hk' := beq_iff_eq.1 (Finset.mem_filter.1 hk).2
          have hk_lt : k.1 < plist.length := by
            by_contra hge
            have h255 := hge_255 k.1 (Nat.le_of_not_lt hge) k.2
            rw [hR_raw R hR] at h255
            omega
          refine ⟨⟨k.1, hk_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hslot := hR_raw R hR ▸ hslots ⟨k.1, hk_lt⟩
          exact beq_iff_eq.2 (hslot.symm.trans hk')
      change countSlot par sel ≤ (MSet.filter fun z => Pairs R z).card
      rw [hcount_eq]
      let fLast : Fin plist.length → Fin n := fun j =>
        let p := plist[j]
        have hpR : p ∈ R.paths := Finset.mem_toList.1 (hp_perm.subset (List.getElem_mem j.2))
        p.getLast (R.valid p hpR).1.1
      refine Finset.card_le_card_of_injOn fLast ?_ ?_
      · intro j hj
        have hjsel := beq_iff_eq.1 (Finset.mem_filter.1 hj).2
        have hpR : plist[j] ∈ R.paths := Finset.mem_toList.1 (hp_perm.subset (List.getElem_mem j.2))
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, plist[j], hpR, hjsel, ?_⟩
        exact List.getLast?_eq_some_getLast (R.valid _ hpR).1.1
      · intro j₁ _ j₂ _ heq
        have hpR1 : plist[j₁] ∈ R.paths := Finset.mem_toList.1 (hp_perm.subset (List.getElem_mem j₁.2))
        have hpR2 : plist[j₂] ∈ R.paths := Finset.mem_toList.1 (hp_perm.subset (List.getElem_mem j₂.2))
        have hmem1 : fLast j₁ ∈ plist[j₁] := List.getLast_mem (R.valid _ hpR1).1.1
        have hmem2 : fLast j₂ ∈ plist[j₂] := List.getLast_mem (R.valid _ hpR2).1.1
        have hpeq : plist[j₁] = plist[j₂] := by
          by_contra hne
          exact R.disjoint hpR1 hpR2 hne hmem1 (heq ▸ hmem2)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_pl).1 hpeq)
    · intro R' _
      change _ ≤ invOp _ _ _ _ (packV (vecQ Q R'))
      rw [packV_vecQ]
      refine fib_card_le_invOp Q par 1 (1 <<< tokB sel) sel PSet MSet Pairs step R'
        fun plist' hperm' hslots' R hR z hzM hP hstep => ?_
      right
      dsimp only [step] at hstep
      rw [dif_pos ⟨hR, hP⟩] at hstep
      set p := Classical.choose hP
      have hp := Classical.choose_spec hP
      have hp_ext := (R.valid p hp.1).1
      have hp_hh := (R.valid p hp.1).2
      have htp := tokOfPath_props Q p hp_ext hp_hh
      have hlen_ne1 : p.length ≠ 1 := fun h1 => by
        have hsing : tokSing sel = true := by rw [← hp.2.1, htp.2.2.2]; exact decide_eq_true h1
        unfold tokSing at hsing; simp only [decide_eq_true_eq] at hsing; omega
      have hp1_ne : p.dropLast ≠ [] := fun h0 => by
        have hlen1 : p.length = 1 := by
          have := congrArg List.length (List.dropLast_append_getLast hp_ext.1)
          rw [h0, List.nil_append, List.length_singleton] at this; exact this.symm
        exact hlen_ne1 hlen1
      have hhapp : p.dropLast ++ [p.getLast hp_ext.1] = p := List.dropLast_append_getLast hp_ext.1
      have hz_last : p.getLast hp_ext.1 = z := by
        have := hp.2.2; rw [List.getLast?_eq_some_getLast hp_ext.1, Option.some.injEq] at this; exact this
      have hp_nd := hp_ext.2.1
      have hp_ch := hp_ext.2.2.1
      rw [← hhapp] at hp_nd hp_ch
      have hnd_app := List.nodup_append.1 hp_nd
      have hdisj12 : List.Disjoint p.dropLast [p.getLast hp_ext.1] :=
        fun a ha1 ha2 => hnd_app.2.2 a ha1 a ha2 rfl
      have hp1_ext : IsExteriorPath adj Q.core p.dropLast :=
        ⟨hp1_ne, hnd_app.1, hp_ch.left_of_append, fun x hx => hp_ext.2.2.2 x (by rw [← hhapp]; exact List.mem_append_left _ hx)⟩
      have hp2_ext : IsExteriorPath adj Q.core [p.getLast hp_ext.1] :=
        ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _,
          fun x hx => hp_ext.2.2.2 x (by rw [← hhapp]; exact List.mem_append_right _ hx)⟩
      have hp1_hh : ∃ i : Fin 4, ∃ x, p.dropLast.head? = some x ∧ adj (Q.h i) x := by
        obtain ⟨i, x, hxh, hadjx⟩ := hp_hh
        refine ⟨i, x, ?_, hadjx⟩
        obtain ⟨a, as, hd⟩ := List.exists_cons_of_ne_nil hp1_ne
        rw [hd] at hhapp ⊢
        rw [← hhapp] at hxh
        simpa using hxh
      have hp2_hh : ∃ i : Fin 4, ∃ x, ([p.getLast hp_ext.1] : List (Fin n)).head? = some x ∧ adj (Q.h i) x := by
        have hcol_ne : qCol Q (p.getLast hp_ext.1) ≠ 0 := by rw [← htp.2.2.1, hp.2.1]; exact htokB_ne
        obtain ⟨i, hi⟩ := (qCol_pos_iff Q (p.getLast hp_ext.1)).1 hcol_ne
        exact ⟨i, p.getLast hp_ext.1, rfl, hi⟩
      have hR'_paths : R'.paths = insert [p.getLast hp_ext.1] (insert p.dropLast (R.paths.erase p)) := by
        rw [← hstep]; rfl
      have hq_eq : p.dropLast ++ [p.getLast hp_ext.1] ∈ R.paths := by rw [hhapp]; exact hp.1
      have hp1_ne_p2 : p.dropLast ≠ [p.getLast hp_ext.1] := fun e => by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p.dropLast hp1_ne
        exact hdisj12 hx (e ▸ hx)
      have hp1_not_er : p.dropLast ∉ R.paths.erase (p.dropLast ++ [p.getLast hp_ext.1]) := fun h => by
        have hne : p.dropLast ≠ p.dropLast ++ [p.getLast hp_ext.1] := (Finset.mem_erase.1 h).1
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p.dropLast hp1_ne
        exact R.disjoint (Finset.mem_of_mem_erase h) hq_eq hne hx (List.mem_append_left _ hx)
      have hp2_not_er : [p.getLast hp_ext.1] ∉ R.paths.erase (p.dropLast ++ [p.getLast hp_ext.1]) := fun h => by
        have hne : [p.getLast hp_ext.1] ≠ p.dropLast ++ [p.getLast hp_ext.1] := (Finset.mem_erase.1 h).1
        exact R.disjoint (Finset.mem_of_mem_erase h) hq_eq hne List.mem_cons_self
          (List.mem_append_right _ List.mem_cons_self)
      have hp2_not_ins : [p.getLast hp_ext.1] ∉ insert p.dropLast (R.paths.erase (p.dropLast ++ [p.getLast hp_ext.1])) := fun h => by
        rcases Finset.mem_insert.1 h with h1 | h2
        · exact hp1_ne_p2 h1.symm
        · exact hp2_not_er h2
      obtain ⟨j, hj, i, hi, hslot_j, hslot_i, hrem_ij⟩ :=
        splitSlot_plist_recovery Q R R' p hp.1 p.dropLast [p.getLast hp_ext.1] hhapp hdisj12 hp1_ext hp2_ext
          hR'_paths plist' hperm' hslots'
      have hR_paths : R'.paths = insert [p.getLast hp_ext.1]
          (insert p.dropLast (R.paths.erase (p.dropLast ++ [p.getLast hp_ext.1]))) := by
        rw [hhapp]; exact hR'_paths
      refine ⟨p.dropLast, [p.getLast hp_ext.1], hp1_ne, List.cons_ne_nil _ _, hq_eq,
        by rw [hz_last]; rfl, hp1_ne_p2, hp1_not_er, hp2_not_ins, hR_paths, j, hj, i, hi, fun h4 h3 => ?_⟩
      have hy_props := tokOfPath_props Q [p.getLast hp_ext.1] hp2_ext hp2_hh
      have hx_props := tokOfPath_props Q p.dropLast hp1_ext hp1_hh
      have hy_lt : slotAt (rawCodeOfRecordQ Q R') j.1 < 255 := by rw [hslot_j]; exact hy_props.1
      have hx_lt : slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1 < 255 := by rw [hslot_i]; exact hx_props.1
      have hy_sing : tokSing (slotAt (rawCodeOfRecordQ Q R') j.1) = true := by
        rw [hslot_j, hy_props.2.2.2]; simp
      have htokB_lt : tokB sel < 16 := by
        unfold tokB; simp only [hsel_lt, ↓reduceIte]; omega
      have hpm_y : (((1 <<< tokB sel) >>> tokA (slotAt (rawCodeOfRecordQ Q R') j.1)) &&& 1 == 1) = true := by
        rw [hslot_j, hy_props.2.1]
        simp only [List.head_cons]
        have hcol_eq : qCol Q (p.getLast hp_ext.1) = tokB sel := by rw [← htp.2.2.1, hp.2.1]
        rw [hcol_eq]
        rcases (by omega : tokB sel = 0 ∨ tokB sel = 1 ∨ tokB sel = 2 ∨ tokB sel = 3 ∨
          tokB sel = 4 ∨ tokB sel = 5 ∨ tokB sel = 6 ∨ tokB sel = 7 ∨
          tokB sel = 8 ∨ tokB sel = 9 ∨ tokB sel = 10 ∨ tokB sel = 11 ∨
          tokB sel = 12 ∨ tokB sel = 13 ∨ tokB sel = 14 ∨ tokB sel = 15) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> decide
      have hmerge : mkTok (tokA (slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1))
          (tokB (slotAt (rawCodeOfRecordQ Q R') j.1)) false = sel := by
        rw [hslot_i, hslot_j, mkTok_merge_eq Q p p.dropLast [p.getLast hp_ext.1] hp_ext hp_hh
          hp1_ext hp1_hh hp2_ext hp2_hh hhapp, hp.2.1]
      have hpar_eq : insertT (removeSlot (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1) sel = par := by
        rw [← hp.2.1]; exact hrem_ij.trans (hR_raw R hR)
      unfold invStep2
      dsimp only
      rw [hpm_y, hy_sing, hmerge, hpar_eq]
      simp [Nat.not_le.2 hy_lt, Nat.not_le.2 hx_lt]
  ·
    obtain ⟨hsel255, hpool0, hisHead⟩ := hvalid
    let P : Fin n → Bool := fun x => ((pm >>> qCol Q x) &&& 1) == 1
    let MSet : Finset (Fin n) := Finset.univ.filter fun z : Fin n => z ∉ Q.core ∧ P z = true
    have hM_card : 4 ≤ MSet.card := isHeadPoolSubset_outlets_le Q hQ pm hisHead
    let Pairs : LRecQ Q → Fin n → Prop := fun R z =>
      ∀ q ∈ R.paths, z ∈ q → ∀ x ∈ (splitBefore z q).1, P x = false
    have hhead_false : ∀ R ∈ PSet, ∀ q ∈ R.paths, (hq : q ≠ []) → P (q.head hq) = false := by
      intro R hR q hqR hq_ne
      obtain ⟨plist, hp_perm, _, hslots⟩ := rawCode_slot_perm Q R
      have hq_pl : q ∈ plist := hp_perm.symm.subset (Finset.mem_toList.2 hqR)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem.1 hq_pl
      have hlen_pl : plist.length ≤ 4 := hp_perm.length_eq ▸ Finset.length_toList _ ▸ R.card_le
      have hj4 : j < 4 := Nat.lt_of_lt_of_le hj.1 hlen_pl
      have hslot : slotAt par j = tokOfPath Q q := by
        rw [← hR_raw R hR, ← hj.2]; exact hslots ⟨j, hj.1⟩
      have htp := tokOfPath_props Q q (R.valid q hqR).1 (R.valid q hqR).2
      have hpool_j : (if slotAt par j < 255 && ((pm >>> tokA (slotAt par j)) &&& 1) == 1 then 1 else 0) = 0 := by
        unfold countPoolA at hpool0
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> omega
      rw [hslot, htp.2.1] at hpool_j
      by_contra hne
      have ht : P (q.head hq_ne) = true := Bool.eq_true_of_not_eq_false hne
      simp only [P] at ht
      rw [ht] at hpool_j
      simp [htp.1] at hpool_j
    let step : LRecQ Q → Fin n → LRecQ Q := fun R z =>
      if h : R ∈ PSet ∧ z ∈ MSet ∧ Pairs R z then
        have hm := Finset.mem_filter.1 h.2.1
        have hnotStart : ∀ q ∈ R.paths, q.head? ≠ some z := fun q hq hh => by
          have hq1 := (R.valid q hq).1.1
          have hh' : q.head hq1 = z := by
            rw [List.head?_eq_some_head hq1, Option.some.injEq] at hh; exact hh
          have hf := hhead_false R h.1 q hq hq1
          rw [hh'] at hf; exact absurd (hm.2.2.symm.trans hf) (by decide)
        markStepQ Q R (hR_card3 R h.1) z hm.2.1 (hz_head_of_pm z hm.2.2) hnotStart
      else R
    refine double_count_parent_child PSet CSet MSet (vecQ Q) Finset.univ Pairs step
      (budgetOp par 2 pm sel) (fun w => invOp par 2 pm sel (packV w))
      (fun _ _ _ _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro R hR
      change 0 < (MSet.filter fun z => Pairs R z).card
      rw [Finset.card_pos]
      have hM_ne : MSet.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨z₀, hz₀⟩ := hM_ne
      by_cases hex : ∃ q ∈ R.paths, z₀ ∈ q
      · obtain ⟨q, hqR, hz₀q⟩ := hex
        have hz₀M := Finset.mem_filter.1 hz₀
        have hq_ext := (R.valid q hqR).1
        have hsp_spec := splitPathAtPred_spec Q q hq_ext P (hhead_false R hR q hqR hq_ext.1)
          ⟨z₀, hz₀q, hz₀M.2.2⟩
        obtain ⟨z₁, hz₁_head, hPz₁⟩ := hsp_spec.2.2.2.2.2.2.2.2.2.2.1
        have hz₁_p2 : z₁ ∈ (splitPathAtPred q P).2 := List.mem_of_head? hz₁_head
        have hz₁_q : z₁ ∈ q := by
          rw [← hsp_spec.1]; exact List.mem_append_right _ hz₁_p2
        have hz₁M : z₁ ∈ MSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq_ext.2.2.2 z₁ hz₁_q, hPz₁⟩
        refine ⟨z₁, Finset.mem_filter.2 ⟨hz₁M, fun q' hq' hz₁q' => ?_⟩⟩
        have hq_eq : q' = q := by
          by_contra hne
          exact R.disjoint hq' hqR hne hz₁q' hz₁_q
        subst hq_eq
        have hsp_eq : splitBefore z₁ q' = splitPathAtPred q' P :=
          splitBefore_eq_of_append hsp_spec.1
            (fun x hx e => by have := hsp_spec.2.2.2.2.2.2.2.2.2.2.2 x hx; rw [e, hPz₁] at this; cases this)
            hz₁_head
        rw [hsp_eq]
        exact hsp_spec.2.2.2.2.2.2.2.2.2.2.2
      · exact ⟨z₀, Finset.mem_filter.2 ⟨hz₀, fun q hq hz => absurd ⟨q, hq, hz⟩ hex⟩⟩
    · intro R' _
      change _ ≤ invOp _ _ _ _ (packV (vecQ Q R'))
      rw [packV_vecQ]
      refine fib_card_le_invOp Q par 2 pm sel PSet MSet Pairs step R' fun plist' hperm' hslots' R hR z hzM hP hstep => ?_
      have hzM' := Finset.mem_filter.1 hzM
      have hnotStart : ∀ q ∈ R.paths, q.head? ≠ some z := fun q hq hh => by
        have hq1 := (R.valid q hq).1.1
        have hh' : q.head hq1 = z := by
          rw [List.head?_eq_some_head hq1, Option.some.injEq] at hh; exact hh
        have hf := hhead_false R hR q hq hq1
        rw [hh'] at hf; exact absurd (hzM'.2.2.symm.trans hf) (by decide)
      have hstep' : markStepQ Q R (hR_card3 R hR) z hzM'.2.1 (hz_head_of_pm z hzM'.2.2) hnotStart = R' := by
        simpa [step, hR, hzM, hP] using hstep
      by_cases hex : ∃ q ∈ R.paths, z ∈ q
      · right
        set q := Classical.choose hex
        have hq := Classical.choose_spec hex
        set sp := splitBefore z q
        have hsp := splitBefore_valid adj Q.core z (R.valid q hq.1).1 hq.2 (hnotStart q hq.1)
        have hhead1 : ∃ i : Fin 4, ∃ x, sp.1.head? = some x ∧ adj (Q.h i) x := by
          obtain ⟨i, x, hxh, hadjx⟩ := (R.valid q hq.1).2
          refine ⟨i, x, ?_, hadjx⟩
          have hne_xz : x ≠ z := fun e => hnotStart q hq.1 (e ▸ hxh)
          obtain ⟨a, as, hq_eq⟩ := List.exists_cons_of_ne_nil (R.valid q hq.1).1.1
          rw [hq_eq] at hxh
          simp only [List.head?_cons, Option.some.injEq] at hxh
          subst hxh
          rw [show sp = splitBefore z q from rfl, hq_eq]
          simp [splitBefore, hne_xz]
        have hhead2 : ∃ i : Fin 4, ∃ x, sp.2.head? = some x ∧ adj (Q.h i) x := by
          obtain ⟨i, hi⟩ := hz_head_of_pm z hzM'.2.2
          exact ⟨i, z, splitBefore_snd_head z q hq.2, hi⟩
        have hR'_paths : R'.paths = insert sp.2 (insert sp.1 (R.paths.erase q)) := by
          rw [← hstep']; unfold markStepQ; rw [dif_pos hex]; rfl
        have hhapp := splitBefore_append z q
        have hq_eq : sp.1 ++ sp.2 ∈ R.paths := hhapp ▸ hq.1
        have hp1_ne_p2 : sp.1 ≠ sp.2 := fun e => by
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil sp.1 hsp.1.1
          exact hsp.2.2 hx (e ▸ hx)
        have hp1_not_er : sp.1 ∉ R.paths.erase (sp.1 ++ sp.2) := fun h => by
          have hne : sp.1 ≠ sp.1 ++ sp.2 := (Finset.mem_erase.1 h).1
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil sp.1 hsp.1.1
          exact R.disjoint (Finset.mem_of_mem_erase h) hq_eq hne hx (List.mem_append_left _ hx)
        have hp2_not_er : sp.2 ∉ R.paths.erase (sp.1 ++ sp.2) := fun h => by
          have hne : sp.2 ≠ sp.1 ++ sp.2 := (Finset.mem_erase.1 h).1
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil sp.2 hsp.2.1.1
          exact R.disjoint (Finset.mem_of_mem_erase h) hq_eq hne hx (List.mem_append_right _ hx)
        have hp2_not_ins : sp.2 ∉ insert sp.1 (R.paths.erase (sp.1 ++ sp.2)) := fun h => by
          rcases Finset.mem_insert.1 h with h1 | h2
          · exact hp1_ne_p2 h1.symm
          · exact hp2_not_er h2
        obtain ⟨j, hj, i, hi, hslot_j, hslot_i, hrem_ij⟩ :=
          splitSlot_plist_recovery Q R R' q hq.1 sp.1 sp.2 hhapp hsp.2.2 hsp.1 hsp.2.1
            hR'_paths plist' hperm' hslots'
        have hR_paths : R'.paths = insert sp.2 (insert sp.1 (R.paths.erase (sp.1 ++ sp.2))) := by
          rw [hhapp]; exact hR'_paths
        refine ⟨sp.1, sp.2, hsp.1.1, hsp.2.1.1, hq_eq, splitBefore_snd_head z q hq.2,
          hp1_ne_p2, hp1_not_er, hp2_not_ins, hR_paths, j, hj, i, hi, fun h4 h3 => ?_⟩
        have hy_props := tokOfPath_props Q sp.2 hsp.2.1 hhead2
        have hx_props := tokOfPath_props Q sp.1 hsp.1 hhead1
        have hy_lt : slotAt (rawCodeOfRecordQ Q R') j.1 < 255 := by rw [hslot_j]; exact hy_props.1
        have hx_lt : slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1 < 255 := by rw [hslot_i]; exact hx_props.1
        have hy_head : sp.2.head hsp.2.1.1 = z := by
          have := splitBefore_snd_head z q hq.2
          rw [List.head?_eq_some_head hsp.2.1.1, Option.some.injEq] at this
          exact this
        have hpm_y : ((pm >>> tokA (slotAt (rawCodeOfRecordQ Q R') j.1)) &&& 1 == 1) = true := by
          rw [hslot_j, hy_props.2.1, hy_head]; exact hzM'.2.2
        have hpm_x : ((pm >>> tokB (slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1)) &&& 1 == 1) = false := by
          rw [hslot_i, hx_props.2.2.1]
          exact hP q hq.1 hq.2 _ (List.getLast_mem hsp.1.1)
        have hmerge : mkTok (tokA (slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1))
            (tokB (slotAt (rawCodeOfRecordQ Q R') j.1)) false = tokOfPath Q q := by
          rw [hslot_i, hslot_j]
          exact mkTok_merge_eq Q q sp.1 sp.2 (R.valid q hq.1).1 (R.valid q hq.1).2
            hsp.1 hhead1 hsp.2.1 hhead2 hhapp
        have hpar_eq : insertT (removeSlot (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1)
            (tokOfPath Q q) = par := hrem_ij.trans (hR_raw R hR)
        unfold invStep2
        dsimp only
        rw [hpm_y, hpm_x, hmerge, hsel255, hpar_eq]
        simp [Nat.not_le.2 hy_lt, Nat.not_le.2 hx_lt]
      · left
        have hR'_paths : R'.paths = insert [z] R.paths := by
          rw [← hstep']; unfold markStepQ; rw [dif_neg hex]; rfl
        have hnot : [z] ∉ R.paths := fun h => hex ⟨[z], h, List.mem_cons_self⟩
        obtain ⟨j, hj, hslot_j, hrem_j⟩ :=
          insertSingleton_plist_recovery Q R R' z hR'_paths hnot plist' hperm' hslots'
        refine ⟨j, hj, hnot, hR'_paths, fun h4 => ?_⟩
        have hzp : IsExteriorPath adj Q.core [z] :=
          ⟨List.cons_ne_nil _ _, List.nodup_singleton z, List.isChain_singleton z,
            fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hzM'.2.1⟩
        have hzh : ∃ i : Fin 4, ∃ x, ([z] : List (Fin n)).head? = some x ∧ adj (Q.h i) x := by
          obtain ⟨i, hi⟩ := hz_head_of_pm z hzM'.2.2
          exact ⟨i, z, rfl, hi⟩
        have htp := tokOfPath_props Q [z] hzp hzh
        have hy_lt : slotAt (rawCodeOfRecordQ Q R') j.1 < 255 := by rw [hslot_j]; exact htp.1
        have hsing : tokSing (slotAt (rawCodeOfRecordQ Q R') j.1) = true := by
          rw [hslot_j, htp.2.2.2]; simp
        have hpm_y : ((pm >>> tokA (slotAt (rawCodeOfRecordQ Q R') j.1)) &&& 1 == 1) = true := by
          rw [hslot_j, htp.2.1]; exact hzM'.2.2
        have hrem_par : removeSlot (rawCodeOfRecordQ Q R') j.1 = par := hrem_j.trans (hR_raw R hR)
        unfold invStep1
        dsimp only
        rw [hpm_y, hsing, hrem_par]
        simp [Nat.not_le.2 hy_lt]
  ·
    obtain ⟨hsel_lt, hpmA0, hpmB1⟩ := hvalid
    let P : Fin n → Bool := fun x => ((pm >>> qCol Q x) &&& 1) == 1
    let MSet : Finset (Fin n) := Finset.univ
    let Pairs : LRecQ Q → Fin n → Prop := fun R z =>
      ∃ p ∈ R.paths, tokOfPath Q p = sel ∧ (splitPathAtPred p P).2.head? = some z
    have hsplit_of_sel : ∀ R ∈ PSet, ∀ p (hpR : p ∈ R.paths), tokOfPath Q p = sel →
        let hp_ext := (R.valid p hpR).1
        P (p.head hp_ext.1) = false ∧ P (p.getLast hp_ext.1) = true := by
      intro R _ p hpR htok
      have htp := tokOfPath_props Q p (R.valid p hpR).1 (R.valid p hpR).2
      refine ⟨?_, ?_⟩
      · have h0 : ((pm >>> tokA sel) &&& 1 == 1) = false := by
          have : (pm >>> tokA sel) &&& 1 = 0 := hpmA0
          simp [this]
        rw [← htok, htp.2.1] at h0; exact h0
      · have h1 : ((pm >>> tokB sel) &&& 1 == 1) = true := beq_iff_eq.2 hpmB1
        rw [← htok, htp.2.2.1] at h1; exact h1
    let step : LRecQ Q → Fin n → LRecQ Q := fun R z =>
      if h : R ∈ PSet ∧ Pairs R z then
        let p := Classical.choose h.2
        have hp : p ∈ R.paths ∧ tokOfPath Q p = sel ∧ (splitPathAtPred p P).2.head? = some z :=
          Classical.choose_spec h.2
        have hp_ext := (R.valid p hp.1).1
        have hp_hh := (R.valid p hp.1).2
        have hfl := hsplit_of_sel R h.1 p hp.1 hp.2.1
        have hsp_spec := splitPathAtPred_spec Q p hp_ext P hfl.1
          ⟨p.getLast hp_ext.1, List.getLast_mem hp_ext.1, hfl.2⟩
        have hhead1 : ∃ i : Fin 4, ∃ x, (splitPathAtPred p P).1.head? = some x ∧ adj (Q.h i) x := by
          obtain ⟨i, x, hxh, hadjx⟩ := hp_hh
          exact ⟨i, x, hsp_spec.2.2.2.2.2.2.2.2.1.trans hxh, hadjx⟩
        have hhead2 : ∃ i : Fin 4, ∃ x, (splitPathAtPred p P).2.head? = some x ∧ adj (Q.h i) x := by
          obtain ⟨z', hz', hPz'⟩ := hsp_spec.2.2.2.2.2.2.2.2.2.2.1
          obtain ⟨i, hi⟩ := hz_head_of_pm z' hPz'
          exact ⟨i, z', hz', hi⟩
        splitSlotLRecQ Q R (hR_card3 R h.1) p hp.1 (splitPathAtPred p P).1 (splitPathAtPred p P).2
          hsp_spec.1 hsp_spec.2.2.2.2.2.1 hsp_spec.2.2.2.2.2.2.1 hsp_spec.2.2.2.2.2.2.2.1
          hhead1 hhead2
      else R
    refine double_count_parent_child PSet CSet MSet (vecQ Q) Finset.univ Pairs step
      (budgetOp par 3 pm sel) (fun w => invOp par 3 pm sel (packV w))
      (fun _ _ _ _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro R hR
      obtain ⟨plist, hp_perm, _, hslots⟩ := rawCode_slot_perm Q R
      have hnd_pl : plist.Nodup := hp_perm.nodup_iff.2 (Finset.nodup_toList _)
      have hlen_pl : plist.length ≤ 4 := hp_perm.length_eq ▸ Finset.length_toList _ ▸ R.card_le
      have hge_255 := slotAt_rawCode_ge_eq_255 Q R plist hp_perm
      let goodSlots := Finset.univ.filter fun j : Fin plist.length => tokOfPath Q plist[j] == sel
      have hcount_eq : countSlot par sel = goodSlots.card := by
        have h4 : countSlot par sel = (Finset.univ.filter fun j : Fin 4 => slotAt par j.1 == sel).card := by
          rw [Finset.card_filter, Fin.sum_univ_four]
          unfold countSlot; rfl
        rw [h4]
        let emb : Fin plist.length → Fin 4 := fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 hlen_pl⟩
        refine (Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_).symm
        · intro j hj
          have hj' := (Finset.mem_filter.1 hj).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          have hslot := hR_raw R hR ▸ hslots j
          simpa [emb, hslot] using hj'
        · intro j₁ _ j₂ _ he
          exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) he)
        · intro k hk
          have hk' := beq_iff_eq.1 (Finset.mem_filter.1 hk).2
          have hk_lt : k.1 < plist.length := by
            by_contra hge
            have h255 := hge_255 k.1 (Nat.le_of_not_lt hge) k.2
            rw [hR_raw R hR] at h255
            omega
          refine ⟨⟨k.1, hk_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hslot := hR_raw R hR ▸ hslots ⟨k.1, hk_lt⟩
          exact beq_iff_eq.2 (hslot.symm.trans hk')
      change countSlot par sel ≤ (MSet.filter fun z => Pairs R z).card
      rw [hcount_eq]
      let fSplit' : Fin plist.length → Fin n := fun j =>
        let p := plist[j]
        have hpR : p ∈ R.paths := Finset.mem_toList.1 (hp_perm.subset (List.getElem_mem j.2))
        if htok : tokOfPath Q p = sel then
          have hfl := hsplit_of_sel R hR p hpR htok
          (splitPathAtPred p P).2.head (splitPathAtPred_snd_ne_nil p P
            ⟨p.getLast (R.valid p hpR).1.1, List.getLast_mem (R.valid p hpR).1.1, hfl.2⟩)
        else p.head (R.valid p hpR).1.1
      refine Finset.card_le_card_of_injOn fSplit' ?_ ?_
      · intro j hj
        have hjsel : tokOfPath Q plist[j.1] = sel := beq_iff_eq.1 (Finset.mem_filter.1 hj).2
        have hpR : plist[j] ∈ R.paths := Finset.mem_toList.1 (hp_perm.subset (List.getElem_mem j.2))
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, plist[j], hpR, hjsel, ?_⟩
        dsimp [fSplit']
        rw [dif_pos hjsel]
        exact List.head?_eq_some_head _
      · intro j₁ hj₁ j₂ hj₂ heq
        have hj1sel : tokOfPath Q plist[j₁.1] = sel := beq_iff_eq.1 (Finset.mem_filter.1 hj₁).2
        have hj2sel : tokOfPath Q plist[j₂.1] = sel := beq_iff_eq.1 (Finset.mem_filter.1 hj₂).2
        have hpR1 : plist[j₁] ∈ R.paths := Finset.mem_toList.1 (hp_perm.subset (List.getElem_mem j₁.2))
        have hpR2 : plist[j₂] ∈ R.paths := Finset.mem_toList.1 (hp_perm.subset (List.getElem_mem j₂.2))
        have hmem_split : ∀ (q : List (Fin n)) (hne : (splitPathAtPred q P).2 ≠ []),
            (splitPathAtPred q P).2.head hne ∈ q := fun q hne => by
          have happ : (splitPathAtPred q P).1 ++ (splitPathAtPred q P).2 = q := List.takeWhile_append_dropWhile
          have hmem : (splitPathAtPred q P).2.head hne ∈ (splitPathAtPred q P).1 ++ (splitPathAtPred q P).2 :=
            List.mem_append_right _ (List.head_mem hne)
          rwa [happ] at hmem
        have hmem1 : fSplit' j₁ ∈ plist[j₁] := by
          dsimp [fSplit']; rw [dif_pos hj1sel]; exact hmem_split _ _
        have hmem2 : fSplit' j₂ ∈ plist[j₂] := by
          dsimp [fSplit']; rw [dif_pos hj2sel]; exact hmem_split _ _
        have hmem1' : fSplit' j₁ ∈ plist[j₂] :=
          Eq.subst (motive := fun x => x ∈ plist[j₂]) heq.symm hmem2
        have hpeq : plist[j₁] = plist[j₂] := by
          by_contra hne
          exact R.disjoint hpR1 hpR2 hne hmem1 hmem1'
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_pl).1 hpeq)
    · intro R' _
      change _ ≤ invOp _ _ _ _ (packV (vecQ Q R'))
      rw [packV_vecQ]
      refine fib_card_le_invOp Q par 3 pm sel PSet MSet Pairs step R' fun plist' hperm' hslots' R hR z hzM hP hstep => ?_
      right
      dsimp only [step] at hstep
      rw [dif_pos ⟨hR, hP⟩] at hstep
      set p := Classical.choose hP
      have hp := Classical.choose_spec hP
      have hp_ext := (R.valid p hp.1).1
      have hp_hh := (R.valid p hp.1).2
      have hfl := hsplit_of_sel R hR p hp.1 hp.2.1
      have hsp_spec := splitPathAtPred_spec Q p hp_ext P hfl.1
        ⟨p.getLast hp_ext.1, List.getLast_mem hp_ext.1, hfl.2⟩
      have hhead1 : ∃ i : Fin 4, ∃ x, (splitPathAtPred p P).1.head? = some x ∧ adj (Q.h i) x := by
        obtain ⟨i, x, hxh, hadjx⟩ := hp_hh
        exact ⟨i, x, hsp_spec.2.2.2.2.2.2.2.2.1.trans hxh, hadjx⟩
      have hhead2 : ∃ i : Fin 4, ∃ x, (splitPathAtPred p P).2.head? = some x ∧ adj (Q.h i) x := by
        obtain ⟨z', hz', hPz'⟩ := hsp_spec.2.2.2.2.2.2.2.2.2.2.1
        obtain ⟨i, hi⟩ := hz_head_of_pm z' hPz'
        exact ⟨i, z', hz', hi⟩
      have hR'_paths : R'.paths = insert (splitPathAtPred p P).2
          (insert (splitPathAtPred p P).1 (R.paths.erase p)) := by
        rw [← hstep]; rfl
      have hhapp : (splitPathAtPred p P).1 ++ (splitPathAtPred p P).2 = p := hsp_spec.1
      have hq_eq : (splitPathAtPred p P).1 ++ (splitPathAtPred p P).2 ∈ R.paths := by rw [hhapp]; exact hp.1
      have hp1_ne_p2 : (splitPathAtPred p P).1 ≠ (splitPathAtPred p P).2 := fun e => by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (splitPathAtPred p P).1 hsp_spec.2.1
        exact hsp_spec.2.2.2.2.2.1 hx (show x ∈ (splitPathAtPred p P).2 by rw [← e]; exact hx)
      have hp1_not_er : (splitPathAtPred p P).1 ∉
          R.paths.erase ((splitPathAtPred p P).1 ++ (splitPathAtPred p P).2) := fun h => by
        have hne : (splitPathAtPred p P).1 ≠ (splitPathAtPred p P).1 ++ (splitPathAtPred p P).2 :=
          (Finset.mem_erase.1 h).1
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (splitPathAtPred p P).1 hsp_spec.2.1
        exact R.disjoint (Finset.mem_of_mem_erase h) hq_eq hne hx (List.mem_append_left _ hx)
      have hp2_not_er : (splitPathAtPred p P).2 ∉
          R.paths.erase ((splitPathAtPred p P).1 ++ (splitPathAtPred p P).2) := fun h => by
        have hne : (splitPathAtPred p P).2 ≠ (splitPathAtPred p P).1 ++ (splitPathAtPred p P).2 :=
          (Finset.mem_erase.1 h).1
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (splitPathAtPred p P).2 hsp_spec.2.2.1
        exact R.disjoint (Finset.mem_of_mem_erase h) hq_eq hne hx (List.mem_append_right _ hx)
      have hp2_not_ins : (splitPathAtPred p P).2 ∉
          insert (splitPathAtPred p P).1 (R.paths.erase ((splitPathAtPred p P).1 ++ (splitPathAtPred p P).2)) := fun h => by
        rcases Finset.mem_insert.1 h with h1 | h2
        · exact hp1_ne_p2 h1.symm
        · exact hp2_not_er h2
      obtain ⟨j, hj, i, hi, hslot_j, hslot_i, hrem_ij⟩ :=
        splitSlot_plist_recovery Q R R' p hp.1 (splitPathAtPred p P).1 (splitPathAtPred p P).2
          hhapp hsp_spec.2.2.2.2.2.1 hsp_spec.2.2.2.2.2.2.1 hsp_spec.2.2.2.2.2.2.2.1
          hR'_paths plist' hperm' hslots'
      have hR_paths : R'.paths = insert (splitPathAtPred p P).2
          (insert (splitPathAtPred p P).1 (R.paths.erase ((splitPathAtPred p P).1 ++ (splitPathAtPred p P).2))) := by
        rw [hhapp]; exact hR'_paths
      refine ⟨(splitPathAtPred p P).1, (splitPathAtPred p P).2, hsp_spec.2.1, hsp_spec.2.2.1, hq_eq,
        hp.2.2, hp1_ne_p2, hp1_not_er, hp2_not_ins, hR_paths, j, hj, i, hi, fun h4 h3 => ?_⟩
      have hy_props := tokOfPath_props Q (splitPathAtPred p P).2 hsp_spec.2.2.2.2.2.2.2.1 hhead2
      have hx_props := tokOfPath_props Q (splitPathAtPred p P).1 hsp_spec.2.2.2.2.2.2.1 hhead1
      have hy_lt : slotAt (rawCodeOfRecordQ Q R') j.1 < 255 := by rw [hslot_j]; exact hy_props.1
      have hx_lt : slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1 < 255 := by rw [hslot_i]; exact hx_props.1
      have hpm_y : ((pm >>> tokA (slotAt (rawCodeOfRecordQ Q R') j.1)) &&& 1 == 1) = true := by
        rw [hslot_j, hy_props.2.1]
        obtain ⟨z', hz', hPz'⟩ := hsp_spec.2.2.2.2.2.2.2.2.2.2.1
        have hz_eq : (splitPathAtPred p P).2.head hsp_spec.2.2.1 = z' := by
          rw [List.head?_eq_some_head hsp_spec.2.2.1, Option.some.injEq] at hz'; exact hz'
        rw [hz_eq]; exact hPz'
      have hpm_x : ((pm >>> tokB (slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1)) &&& 1 == 1) = false := by
        rw [hslot_i, hx_props.2.2.1]
        exact hsp_spec.2.2.2.2.2.2.2.2.2.2.2 _ (List.getLast_mem hsp_spec.2.1)
      have hmerge : mkTok (tokA (slotAt (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1))
          (tokB (slotAt (rawCodeOfRecordQ Q R') j.1)) false = sel := by
        rw [hslot_i, hslot_j, mkTok_merge_eq Q p (splitPathAtPred p P).1 (splitPathAtPred p P).2
          hp_ext hp_hh hsp_spec.2.2.2.2.2.2.1 hhead1 hsp_spec.2.2.2.2.2.2.2.1 hhead2 hhapp, hp.2.1]
      have hpar_eq : insertT (removeSlot (removeSlot (rawCodeOfRecordQ Q R') j.1) i.1) sel = par := by
        rw [← hp.2.1]; exact hrem_ij.trans (hR_raw R hR)
      unfold invStep2
      dsimp only
      rw [hpm_y, hpm_x, hmerge, hpar_eq]
      simp [Nat.not_le.2 hy_lt, Nat.not_le.2 hx_lt]

end LRecQTransfers

end OMA.Reid.Four.DenseQ

namespace OMA.Reid.Four.DenseQ

section VectorBridge

open Classical Finset Function
open OMA.Reid.M2 OMA.Reid.Four.DenseQKernel

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

theorem vecQ_monotone (Q : Heads.TypeQ adj) (R : LRecQ Q) : Monotone (vecQ Q R) := by
  have h := (rawCodeOfRecordQ_lt_and_sorted Q R).2
  simp only [sortedT, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2

theorem vecQ_empty (Q : Heads.TypeQ adj) : vecQ Q (emptyLRecQ Q) = fun _ => 255 := by
  have h : rawCodeOfRecordQ Q (emptyLRecQ Q) = pack4 255 255 255 255 := by
    unfold rawCodeOfRecordQ emptyLRecQ sort4 swap2
    simp
  funext i
  apply Fin.ext
  change slotAt (rawCodeOfRecordQ Q (emptyLRecQ Q)) i.1 = 255
  rw [h]
  fin_cases i <;> decide

theorem shr_bit (q t : ℕ) : ((q >>> t) &&& 1 == 1) = q.testBit t := by
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (q >>> t) with h | h <;> rw [h] <;> rfl

noncomputable def c4 (p : Fin 4 → Prop) : ℕ := (univ.filter p).card

theorem c4_inj {s : Finset (Fin 3)} {p : Fin 4 → Prop} (j : Fin 4)
    (h : ∀ i ∈ s, p (j.succAbove i)) : s.card ≤ c4 p := by
  refine Finset.card_le_card_of_injOn j.succAbove ?_ Fin.succAbove_right_injective.injOn
  exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, h i hi⟩

theorem c4_ne_zero {p : Fin 4 → Prop} (a : Fin 4) (ha : p a) : c4 p ≠ 0 :=
  Nat.ne_of_gt (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩)

theorem c4_eq (p : Fin 4 → Prop) : c4 p =
    (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) + (if p 3 then 1 else 0) := by
  unfold c4
  rw [Finset.card_filter, Fin.sum_univ_four]

theorem countPoolA_packV (u : Fin 4 → Fin 256) (q : ℕ) :
    countPoolA (packV u) q = c4 fun j => (u j).1 < 255 ∧ q.testBit (tokA (u j).1) = true := by
  have h0 : slotAt (packV u) 0 = (u 0).1 := slotAt_packV u 0
  have h1 : slotAt (packV u) 1 = (u 1).1 := slotAt_packV u 1
  have h2 : slotAt (packV u) 2 = (u 2).1 := slotAt_packV u 2
  have h3 : slotAt (packV u) 3 = (u 3).1 := slotAt_packV u 3
  rw [c4_eq]
  unfold countPoolA
  rw [h0, h1, h2, h3]
  simp only [shr_bit, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> rfl

theorem countSlot_packV (u : Fin 4 → Fin 256) (s : Fin 256) :
    countSlot (packV u) s.1 = c4 fun j => u j = s := by
  have h0 : slotAt (packV u) 0 = (u 0).1 := slotAt_packV u 0
  have h1 : slotAt (packV u) 1 = (u 1).1 := slotAt_packV u 1
  have h2 : slotAt (packV u) 2 = (u 2).1 := slotAt_packV u 2
  have h3 : slotAt (packV u) 3 = (u 3).1 := slotAt_packV u 3
  rw [c4_eq]
  unfold countSlot
  rw [h0, h1, h2, h3]
  simp only [beq_iff_eq, Fin.ext_iff]

theorem lenT_packV_lt (u : Fin 4 → Fin 256) (h : (u 3).1 = 255) : lenT (packV u) < 4 := by
  have h3 : slotAt (packV u) 3 = (u 3).1 := slotAt_packV u 3
  unfold lenT
  rw [h3, h]
  split_ifs <;> omega

theorem packV_inj {u w : Fin 4 → Fin 256} (h : packV u = packV w) : u = w := by
  funext i
  apply Fin.ext
  rw [← slotAt_packV u i, ← slotAt_packV w i, h]

def remV (w : Fin 4 → Fin 256) (j : Fin 4) : Fin 4 → Fin 256 :=
  fun t => if h : t.1 < 3 then w (j.succAbove ⟨t.1, h⟩) else 255

theorem removeSlot_packV (w : Fin 4 → Fin 256) (j : Fin 4) :
    removeSlot (packV w) j.1 = packV (remV w j) := by
  have h0 : slotAt (packV w) 0 = (w 0).1 := slotAt_packV w 0
  have h1 : slotAt (packV w) 1 = (w 1).1 := slotAt_packV w 1
  have h2 : slotAt (packV w) 2 = (w 2).1 := slotAt_packV w 2
  have h3 : slotAt (packV w) 3 = (w 3).1 := slotAt_packV w 3
  fin_cases j
  · change pack4 (slotAt (packV w) 1) (slotAt (packV w) 2) (slotAt (packV w) 3) 255 = _
    rw [h1, h2, h3]; rfl
  · change pack4 (slotAt (packV w) 0) (slotAt (packV w) 2) (slotAt (packV w) 3) 255 = _
    rw [h0, h2, h3]; rfl
  · change pack4 (slotAt (packV w) 0) (slotAt (packV w) 1) (slotAt (packV w) 3) 255 = _
    rw [h0, h1, h3]; rfl
  · change pack4 (slotAt (packV w) 0) (slotAt (packV w) 1) (slotAt (packV w) 2) 255 = _
    rw [h0, h1, h2]; rfl

theorem ofFn4 {α : Type*} (f : Fin 4 → α) : List.ofFn f = [f 0, f 1, f 2, f 3] := by
  simp [List.ofFn_succ]

theorem perm_rem (w : Fin 4 → Fin 256) (j : Fin 4) :
    (List.ofFn (update w j 255)).Perm (List.ofFn (remV w j)) := by
  rw [ofFn4, ofFn4]
  fin_cases j
  · change List.Perm [255, w 1, w 2, w 3] [w 1, w 2, w 3, 255]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [w 0, 255, w 2, w 3] [w 0, w 2, w 3, 255]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [w 0, w 1, 255, w 3] [w 0, w 1, w 3, 255]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · exact List.Perm.refl _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem perm_rem2 (w : Fin 4 → Fin 256) (j : Fin 4) (i : Fin 3) (g : Fin 256) :
    (List.ofFn (update (update w j 255) (j.succAbove i) g)).Perm
      [remV (remV w j) i.castSucc 0, remV (remV w j) i.castSucc 1, remV (remV w j) i.castSucc 2, g] := by
  rw [ofFn4]
  fin_cases j <;> fin_cases i
  · change List.Perm [255, g, w 2, w 3] [w 2, w 3, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [255, w 1, g, w 3] [w 1, w 3, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [255, w 1, w 2, g] [w 1, w 2, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [g, 255, w 2, w 3] [w 2, w 3, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [w 0, 255, g, w 3] [w 0, w 3, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [w 0, 255, w 2, g] [w 0, w 2, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [g, w 1, 255, w 3] [w 1, w 3, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [w 0, g, 255, w 3] [w 0, w 3, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · exact List.Perm.refl _
  · change List.Perm [g, w 1, w 2, 255] [w 1, w 2, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [w 0, g, w 2, 255] [w 0, w 2, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
  · change List.Perm [w 0, w 1, g, 255] [w 0, w 1, 255, g]
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring

theorem perm_insertT (z u : Fin 4 → Fin 256) (g : Fin 256) (h : insertT (packV z) g.1 = packV u) :
    List.Perm [z 0, z 1, z 2, g] (List.ofFn u) := by
  have h0 : slotAt (packV z) 0 = (z 0).1 := slotAt_packV z 0
  have h1 : slotAt (packV z) 1 = (z 1).1 := slotAt_packV z 1
  have h2 : slotAt (packV z) 2 = (z 2).1 := slotAt_packV z 2
  unfold insertT at h
  rw [h0, h1, h2] at h
  obtain ⟨a, b, c, d, hs, _, _, _, hp⟩ :=
    DenseQReplay.sort4_eq_swap_perm (z 0).1 (z 1).1 (z 2).1 g.1
  have hlt : ∀ x ∈ [a, b, c, d], x < 256 := by
    intro x hx
    have hx' := hp.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl <;> exact Fin.isLt _
  have hv : packV ![⟨a, hlt a (by simp)⟩, ⟨b, hlt b (by simp)⟩, ⟨c, hlt c (by simp)⟩,
      ⟨d, hlt d (by simp)⟩] = packV u := hs.symm.trans h
  have hu := packV_inj hv
  rw [← hu, ofFn4]
  apply (List.map_perm_map_iff Fin.val_injective).1
  exact hp.symm

theorem mergeTok_lt (x y : ℕ) (hx : x < 255) (hy : y < 255) : 16 * (tokA x - 1) + tokB y < 256 := by
  unfold tokA tokB
  split_ifs <;> omega

theorem invStep1_spec {u w : Fin 4 → Fin 256} {k q : ℕ} {j : Fin 4}
    (h : invStep1 (packV u) k q (packV w) j = true) :
    ((w j).1 < 255 ∧ q.testBit (tokA (w j).1) = true) ∧ 240 ≤ (w j).1 ∧ k % 2 = 0 ∧
      (List.ofFn (update w j 255)).Perm (List.ofFn u) := by
  unfold invStep1 at h
  dsimp only at h
  rw [slotAt_packV w j, removeSlot_packV w j, shr_bit] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq,
    tokSing, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨by omega, h2⟩, h3, by omega, ?_⟩
  rw [← packV_inj h5]
  exact perm_rem w j

theorem invStep2_spec {u w : Fin 4 → Fin 256} {k q : ℕ} {s : Fin 256} {j : Fin 4} {i : Fin 3} (hk : k < 4)
    (h : invStep2 (packV u) k q s.1 (packV w) j i = true) :
    ((w j).1 < 255 ∧ q.testBit (tokA (w j).1) = true) ∧ ¬ (k = 1 ∧ (w j).1 < 240) ∧
      (w (j.succAbove i)).1 < 255 ∧ (k < 2 ∨ ¬ q.testBit (tokB (w (j.succAbove i)).1) = true) ∧
      (s = 255 ∨ Fin.ofNat 256 (16 * (tokA (w (j.succAbove i)).1 - 1) + tokB (w j).1) = s) ∧
      (List.ofFn (update (update w j 255) (j.succAbove i)
        (Fin.ofNat 256 (16 * (tokA (w (j.succAbove i)).1 - 1) + tokB (w j).1)))).Perm (List.ofFn u) := by
  have hx : slotAt (packV (remV w j)) i.1 = (w (j.succAbove i)).1 := by
    have := slotAt_packV (remV w j) i.castSucc
    rw [show remV w j i.castSucc = w (j.succAbove i) from dif_pos i.2] at this
    exact this
  have hr : removeSlot (packV (remV w j)) i.1 = packV (remV (remV w j) i.castSucc) :=
    removeSlot_packV (remV w j) i.castSucc
  unfold invStep2 at h
  dsimp only at h
  rw [slotAt_packV w j, removeSlot_packV w j, hx, hr, shr_bit, shr_bit] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hj : (w j).1 < 255 := by omega
  have hi : (w (j.succAbove i)).1 < 255 := by omega
  have hm := mergeTok_lt _ _ hi hj
  have hg : (Fin.ofNat 256 (16 * (tokA (w (j.succAbove i)).1 - 1) + tokB (w j).1)).1 =
      mkTok (tokA (w (j.succAbove i)).1) (tokB (w j).1) false := Nat.mod_eq_of_lt hm
  refine ⟨⟨hj, h2⟩, ?_, hi, ?_, ?_, ?_⟩
  · rintro ⟨rfl, hlt⟩
    have hs : tokSing (w j).1 = false := decide_eq_false (by omega)
    rw [hs] at h3
    exact absurd h3 (by decide)
  · by_cases hk2 : k < 2
    · exact Or.inl hk2
    · right
      intro hb
      rw [hb] at h5
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> exact absurd h5 (by decide)
  · by_cases hs : s = 255
    · exact Or.inl hs
    · right
      have hs' : (s.1 != 255) = true := bne_iff_ne.2 fun e => hs (Fin.ext e)
      rw [hs', Bool.true_and] at h6
      apply Fin.ext
      rw [hg]
      by_contra hne
      rw [bne_iff_ne.2 hne] at h6
      exact absurd h6 (by decide)
  · rw [← hg] at h7
    exact (perm_rem2 w j i _).trans (perm_insertT _ u _ h7)

noncomputable def coefH (u : Fin 4 → Fin 256) (k : Fin 4) (q : ℕ) (s : Fin 256)
    (w : Fin 4 → Fin 256) : ℕ :=
  ∑ j : Fin 4,
    let y := (w j).1
    if y < 255 ∧ Nat.testBit q (tokA y) then
      (if 240 ≤ y ∧ k.1 % 2 = 0 ∧ (List.ofFn (update w j 255)).Perm (List.ofFn u) then 1 else 0) +
      if k = 1 ∧ y < 240 then 0 else c4 fun i => i ≠ j ∧ (w i).1 < 255 ∧
        (k.1 < 2 ∨ ¬Nat.testBit q (tokB (w i).1)) ∧
        let g := Fin.ofNat 256 (16 * (tokA (w i).1 - 1) + tokB y)
        (s = 255 ∨ g = s) ∧ (List.ofFn (update (update w j 255) i g)).Perm (List.ofFn u)
    else 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem invOp_le_coefH (u w : Fin 4 → Fin 256) (k : Fin 4) (q : ℕ) (s : Fin 256) :
    invOp (packV u) k.1 q s.1 (packV w) ≤ coefH u k q s w := by
  rw [invOp_eq_card_sum]
  have h1 : (univ.filter fun j : Fin 4 => invStep1 (packV u) k.1 q (packV w) j = true).card =
      ∑ j : Fin 4, if invStep1 (packV u) k.1 q (packV w) j = true then 1 else 0 := Finset.card_filter _ _
  have h2 : (univ.filter fun ji : Fin 4 × Fin 3 =>
      invStep2 (packV u) k.1 q s.1 (packV w) ji.1 ji.2 = true).card =
      ∑ j : Fin 4, (univ.filter fun i : Fin 3 => invStep2 (packV u) k.1 q s.1 (packV w) j i = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm
  rw [h1, h2, ← Finset.sum_add_distrib]
  unfold coefH
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp only
  by_cases hc : (w j).1 < 255 ∧ Nat.testBit q (tokA (w j).1) = true
  · rw [if_pos hc]
    refine Nat.add_le_add ?_ ?_
    · by_cases hs : invStep1 (packV u) k.1 q (packV w) j = true
      · rw [if_pos hs, if_pos (invStep1_spec hs).2]
      · rw [if_neg hs]
        exact Nat.zero_le _
    · by_cases hk : k = 1 ∧ (w j).1 < 240
      · rw [if_pos hk, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        exact (invStep2_spec k.2 hi).2.1 ⟨congrArg Fin.val hk.1, hk.2⟩
      · rw [if_neg hk]
        apply c4_inj j
        intro i hi
        have hsp := invStep2_spec k.2 (Finset.mem_filter.1 hi).2
        exact ⟨Fin.succAbove_ne j i, hsp.2.2⟩
  · rw [if_neg hc, if_neg fun hs => hc (invStep1_spec hs).1, Nat.zero_add, Nat.le_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    exact hc (invStep2_spec k.2 hi).1

noncomputable def countQ (Q : Heads.TypeQ adj) (u : Fin 4 → Fin 256) : ℕ :=
  (univ.filter fun R : LRecQ Q => vecQ Q R = u).card

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem transferQ (Q : Heads.TypeQ adj) (hQ : ∀ i : Fin 4, 4 ≤ Q.outletCount i)
    (u : Fin 4 → Fin 256) (k : Fin 4) (q : ℕ) (s : Fin 256) (h3 : (u 3).1 = 255)
    (hq0 : ¬ Nat.testBit q 0 = true)
    (hv : s = 255 ∧ (∃ r : Fin 4, ∀ d < 16, Nat.testBit d r.1 → Nat.testBit q d) ∧
        (k = 0 ∧ (c4 fun j => (u j).1 < 255 ∧ Nat.testBit q (tokA (u j).1)) < 4 ∨
          k = 2 ∧ (c4 fun j => (u j).1 < 255 ∧ Nat.testBit q (tokA (u j).1)) = 0) ∨
      s.1 < 240 ∧ 0 < c4 (u · = s) ∧ (k = 1 ∧ tokB s.1 ≠ 0 ∧ q = 2 ^ tokB s.1 ∨
        k = 3 ∧ ¬Nat.testBit q (tokA s.1) ∧ Nat.testBit q (tokB s.1))) :
    (match k with
      | 0 => 4 - c4 fun j => (u j).1 < 255 ∧ Nat.testBit q (tokA (u j).1)
      | 2 => 1
      | _ => c4 (u · = s)) * countQ Q u ≤ ∑ w, coefH u k q s w * countQ Q w := by
  have hpm0 : (q &&& 1 == 0) = true := by
    rw [beq_iff_eq, Nat.and_one_is_mod]
    rw [Nat.testBit_zero, decide_eq_true_eq] at hq0
    omega
  have hsub : (∃ r : Fin 4, ∀ d < 16, Nat.testBit d r.1 → Nat.testBit q d) → isHeadPoolSubset q = true := by
    rintro ⟨r, hr⟩
    unfold isHeadPoolSubset
    rw [List.any_eq_true]
    refine ⟨r.1, by fin_cases r <;> simp, ?_⟩
    rw [List.all_eq_true]
    intro d hd
    rw [shr_bit, shr_bit]
    have := hr d (List.mem_range.1 hd)
    cases hb : Nat.testBit d r.1
    · rfl
    · rw [this hb]; rfl
  have hvalid : ValidQ (packV u) k.1 q s.1 := by
    rcases hv with ⟨rfl, hr, ⟨rfl, _⟩ | ⟨rfl, ha⟩⟩ | ⟨hs, _, ⟨rfl, hb, hq⟩ | ⟨rfl, ha, hb⟩⟩
    · exact ⟨rfl, hsub hr⟩
    · exact ⟨rfl, (countPoolA_packV u q).trans ha, hsub hr⟩
    · exact ⟨hs, hb, by rw [Nat.one_shiftLeft]; exact hq⟩
    · refine ⟨hs, ?_, ?_⟩
      · have h := shr_bit q (tokA s.1)
        rw [Bool.eq_false_iff.2 ha, beq_eq_false_iff_ne, Nat.and_one_is_mod] at h
        rw [Nat.and_one_is_mod]
        omega
      · exact beq_iff_eq.1 ((shr_bit q (tokB s.1)).trans hb)
  have hmain := (denseQ_h6 Q hQ u (packV u) rfl k.1 q s.1 (lenT_packV_lt u h3) k.2 hpm0 hvalid).trans
    (Finset.sum_le_sum fun w _ => Nat.mul_le_mul_right _ (invOp_le_coefH u w k q s))
  refine le_trans (le_of_eq ?_) hmain
  apply congrArg (· * countQ Q u)
  fin_cases k
  · exact congrArg (4 - ·) (countPoolA_packV u q).symm
  · exact (countSlot_packV u s).symm
  · rfl
  · exact (countSlot_packV u s).symm

def eH (i j : Fin 4) : Prop := (i.1 + 1) % 4 = j.1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3

theorem eH_iff (i j : Fin 4) : eH i j ↔ Heads.edgeQ i j = true := by
  unfold eH
  revert i j
  decide

theorem slotEquiv (Q : Heads.TypeQ adj) (R : LRecQ Q) :
    ∃ e : R.paths ≃ {i : Fin 4 // (vecQ Q R i).1 < 255},
      ∀ p, (vecQ Q R (e p).1).1 = tokOfPath Q p.1 := by
  obtain ⟨plist, hp, hlen, hsl⟩ := rawCode_slot_perm Q R
  have hnd : plist.Nodup := hp.nodup_iff.2 (Finset.nodup_toList _)
  have hl4 : plist.length ≤ 4 := hlen ▸ R.card_le
  have hge := slotAt_rawCode_ge_eq_255 Q R plist hp
  have hmem : ∀ i : Fin plist.length, plist[i] ∈ R.paths := fun i =>
    Finset.mem_toList.1 (hp.subset (List.getElem_mem i.2))
  have hlt : ∀ i : Fin plist.length, tokOfPath Q plist[i] < 255 := fun i =>
    (tokOfPath_props Q _ (R.valid _ (hmem i)).1 (R.valid _ (hmem i)).2).1
  let f : Fin plist.length → R.paths := fun i => ⟨plist[i], hmem i⟩
  have hf : Bijective f := by
    refine ⟨fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 (congrArg Subtype.val h)), fun p => ?_⟩
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 (hp.symm.subset (Finset.mem_toList.2 p.2))
    exact ⟨⟨j, hj⟩, Subtype.ext he⟩
  let g : Fin plist.length → {i : Fin 4 // (vecQ Q R i).1 < 255} := fun i =>
    ⟨⟨i.1, i.2.trans_le hl4⟩, (hsl i).trans_lt (hlt i)⟩
  have hg : Bijective g := by
    refine ⟨fun i j h => Fin.ext (congrArg (fun x => x.1.1) h), fun p => ?_⟩
    have hp1 : p.1.1 < plist.length := by
      by_contra hh
      have h1 := hge p.1.1 (Nat.le_of_not_lt hh) p.1.2
      have h2 : slotAt (rawCodeOfRecordQ Q R) p.1.1 < 255 := p.2
      omega
    exact ⟨⟨p.1.1, hp1⟩, rfl⟩
  refine ⟨(Equiv.ofBijective f hf).symm.trans (Equiv.ofBijective g hg), fun p => ?_⟩
  obtain ⟨i, rfl⟩ := hf.2 p
  have hi : (Equiv.ofBijective f hf).symm (f i) = i := (Equiv.ofBijective f hf).symm_apply_apply i
  rw [Equiv.trans_apply, hi]
  exact hsl i

noncomputable def sigmaOf {α : Type} {P : Fin 4 → Prop} (e : α ≃ {i : Fin 4 // P i}) (τ : α → Fin 4)
    (a : Fin 4) : Option (Fin 4) :=
  if h : ∃ p, τ p = a then some (e (Classical.choose h)).1 else none

theorem sigmaOf_apply {α : Type} {P : Fin 4 → Prop} (e : α ≃ {i : Fin 4 // P i}) {τ : α → Fin 4}
    (hτ : Injective τ) (p : α) : sigmaOf e τ (τ p) = some (e p).1 := by
  have h : ∃ p', τ p' = τ p := ⟨p, rfl⟩
  unfold sigmaOf
  rw [dif_pos h, hτ (Classical.choose_spec h)]

theorem sigmaOf_none {α : Type} {P : Fin 4 → Prop} (e : α ≃ {i : Fin 4 // P i}) {τ : α → Fin 4}
    {a : Fin 4} (h : ¬ ∃ p, τ p = a) : sigmaOf e τ a = none := dif_neg h

theorem sigmaOf_some {α : Type} {P : Fin 4 → Prop} (e : α ≃ {i : Fin 4 // P i}) {τ : α → Fin 4}
    (hτ : Injective τ) {a i : Fin 4} (h : sigmaOf e τ a = some i) : ∃ p, τ p = a ∧ (e p).1 = i := by
  by_cases hp : ∃ p, τ p = a
  · obtain ⟨p, rfl⟩ := hp
    rw [sigmaOf_apply e hτ] at h
    exact ⟨p, rfl, Option.some.inj h⟩
  · rw [sigmaOf_none e hp] at h
    cases h

theorem sigmaOf_isSome {α : Type} {P : Fin 4 → Prop} (e : α ≃ {i : Fin 4 // P i}) {τ : α → Fin 4}
    (hτ : Injective τ) (a : Fin 4) : (sigmaOf e τ a).isSome = true ↔ ∃ p, τ p = a := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨p, hp, _⟩ := sigmaOf_some e hτ hi
    exact ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    rw [sigmaOf_apply e hτ]
    rfl

abbrev CondH (u : Fin 4 → Fin 256) (σ : Fin 4 → Option (Fin 4)) : Prop :=
  (∀ i, c4 (σ · = some i) = if (u i).1 < 255 then 1 else 0) ∧
    (∀ a i, σ a = some i → Nat.testBit (tokA (u i).1) a.1)

def relH (u : Fin 4 → Fin 256) (σ : Fin 4 → Option (Fin 4)) (a d : Fin 4) : Prop :=
  match σ a with
  | some i => ¬Nat.testBit (tokB (u i).1) d.1
  | none => eH a d

def wordsH (u : Fin 4 → Fin 256) (σ : Fin 4 → Option (Fin 4)) : Set (List (Fin 4)) :=
  {l | l.Nodup ∧ l ≠ [] ∧ (∀ a, (σ a).isSome → a ∈ l) ∧ l.IsChain (relH u σ)}

noncomputable def walkH (u : Fin 4 → Fin 256) (σ : Fin 4 → Option (Fin 4)) : ℤ :=
  ({l ∈ wordsH u σ | (l.getLast?.bind σ).isSome}.ncard : ℤ) -
    {l ∈ wordsH u σ | 2 ≤ l.length ∧ l.getLast?.bind σ = none}.ncard

def posWords (Q : Heads.TypeQ adj) (R : LRecQ Q) (τ : ValidAssignQ Q R) : Set (List (Fin 4)) :=
  {l | l ∈ allHeadSeqs ∧ stepChainQ Q R τ.1 l ∧ (∀ p : R.paths, τ.1 p ∈ l) ∧
    ∃ p : R.paths, l.getLast? = some (τ.1 p)}

def negWords (Q : Heads.TypeQ adj) (R : LRecQ Q) (τ : ValidAssignQ Q R) : Set (List (Fin 4)) :=
  {l | l ∈ allHeadSeqs ∧ stepChainQ Q R τ.1 l ∧ (∀ p : R.paths, τ.1 p ∈ l) ∧
    (∀ p : R.paths, l.getLast? ≠ some (τ.1 p)) ∧ 2 ≤ l.length}

theorem allHeadWords_finite : {l : List (Fin 4) | l ∈ allHeadSeqs}.Finite :=
  List.finite_toSet allHeadSeqs

theorem card_posTripleQ (Q : Heads.TypeQ adj) (R : LRecQ Q) :
    Fintype.card (PosTripleQ Q R) = ∑ τ : ValidAssignQ Q R, (posWords Q R τ).ncard := by
  let _ : ∀ τ, Finite (posWords Q R τ) := fun τ =>
    (allHeadWords_finite.subset fun _ hl => hl.1).to_subtype
  let eqv : PosTripleQ Q R ≃ Σ τ : ValidAssignQ Q R, posWords Q R τ :=
    { toFun := fun x => ⟨x.1.2, ⟨x.1.1, x.2⟩⟩
      invFun := fun y => ⟨(y.2.1, y.1), y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [← Nat.card_eq_fintype_card, Nat.card_congr eqv, Nat.card_sigma, Nat.card_coe_set_eq]

theorem card_negTripleQ (Q : Heads.TypeQ adj) (R : LRecQ Q) :
    Fintype.card (NegTripleQ Q R) = ∑ τ : ValidAssignQ Q R, (negWords Q R τ).ncard := by
  let _ : ∀ τ, Finite (negWords Q R τ) := fun τ =>
    (allHeadWords_finite.subset fun _ hl => hl.1).to_subtype
  let eqv : NegTripleQ Q R ≃ Σ τ : ValidAssignQ Q R, negWords Q R τ :=
    { toFun := fun x => ⟨x.1.2, ⟨x.1.1, x.2⟩⟩
      invFun := fun y => ⟨(y.2.1, y.1), y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [← Nat.card_eq_fintype_card, Nat.card_congr eqv, Nat.card_sigma, Nat.card_coe_set_eq]

theorem stepChain_iff (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (e : R.paths ≃ {i : Fin 4 // (vecQ Q R i).1 < 255})
    (he : ∀ p, (vecQ Q R (e p).1).1 = tokOfPath Q p.1) (τ : ValidAssignQ Q R) :
    ∀ l : List (Fin 4), stepChainQ Q R τ.1 l ↔ l.IsChain (relH (vecQ Q R) (sigmaOf e τ.1))
  | [] => by simp [stepChainQ]
  | [_] => by simp [stepChainQ]
  | a :: b :: rest => by
    rw [List.isChain_cons_cons, ← stepChain_iff htour Q R e he τ (b :: rest)]
    rw [stepChainQ]
    refine and_congr ?_ Iff.rfl
    unfold relH
    by_cases hp : ∃ p : R.paths, τ.1 p = a
    · rw [dif_pos hp]
      obtain ⟨p, rfl⟩ := hp
      rw [sigmaOf_apply e τ.2.1]
      dsimp only
      have hv := R.valid p.1 p.2
      have htok := tokOfPath_props Q p.1 hv.1 hv.2
      have hnk : p.1.getLast hv.1.1 ∉ Q.core := hv.1.2.2.2 _ (List.getLast_mem hv.1.1)
      have hne : p.1.getLast hv.1.1 ≠ Q.h b := fun h => hnk (h ▸ Q.head_mem_core b)
      have hbit : Nat.testBit (tokB (vecQ Q R (e p).1).1) b.1 = true ↔ adj (Q.h b) (p.1.getLast hv.1.1) := by
        rw [he p, htok.2.2.1, ← shr_bit]
        exact qCol_bit_iff Q _ b
      rw [hbit, ← htour _ _ hne]
      constructor
      · rintro ⟨p', hp', had⟩
        obtain rfl := τ.2.1 hp'
        exact had
      · intro had
        exact ⟨p, rfl, had⟩
    · rw [dif_neg hp, sigmaOf_none e hp]
      exact (Q.induced a b).trans (eH_iff a b).symm

theorem walkH_sigmaOf (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (Q : Heads.TypeQ adj) (R : LRecQ Q)
    (e : R.paths ≃ {i : Fin 4 // (vecQ Q R i).1 < 255})
    (he : ∀ p, (vecQ Q R (e p).1).1 = tokOfPath Q p.1) (τ : ValidAssignQ Q R) :
    walkH (vecQ Q R) (sigmaOf e τ.1) = ((posWords Q R τ).ncard : ℤ) - (negWords Q R τ).ncard := by
  have hW : ∀ l, l ∈ wordsH (vecQ Q R) (sigmaOf e τ.1) ↔
      l ∈ allHeadSeqs ∧ stepChainQ Q R τ.1 l ∧ ∀ p : R.paths, τ.1 p ∈ l := by
    intro l
    have hall : (∀ a, (sigmaOf e τ.1 a).isSome = true → a ∈ l) ↔ ∀ p : R.paths, τ.1 p ∈ l :=
      ⟨fun h p => h _ ((sigmaOf_isSome e τ.2.1 _).2 ⟨p, rfl⟩), fun h a ha => by
        obtain ⟨p, rfl⟩ := (sigmaOf_isSome e τ.2.1 a).1 ha
        exact h p⟩
    rw [allHeadSeqs_mem_iff, stepChain_iff htour Q R e he τ l, ← hall]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h2, h1⟩, h4, h3⟩
    · rintro ⟨⟨h2, h1⟩, h4, h3⟩
      exact ⟨h1, h2, h3, h4⟩
  have hpos : {l ∈ wordsH (vecQ Q R) (sigmaOf e τ.1) | (l.getLast?.bind (sigmaOf e τ.1)).isSome} =
      posWords Q R τ := by
    ext l
    constructor
    · rintro ⟨hl, hs⟩
      obtain ⟨h1, h2, h3⟩ := (hW l).1 hl
      refine ⟨h1, h2, h3, ?_⟩
      cases hg : l.getLast? with
      | none => rw [hg] at hs; cases hs
      | some a =>
        rw [hg] at hs
        obtain ⟨p, rfl⟩ := (sigmaOf_isSome e τ.2.1 a).1 hs
        exact ⟨p, rfl⟩
    · rintro ⟨h1, h2, h3, p, hp⟩
      refine ⟨(hW l).2 ⟨h1, h2, h3⟩, ?_⟩
      rw [hp]
      exact (sigmaOf_isSome e τ.2.1 _).2 ⟨p, rfl⟩
  have hneg : {l ∈ wordsH (vecQ Q R) (sigmaOf e τ.1) | 2 ≤ l.length ∧
      l.getLast?.bind (sigmaOf e τ.1) = none} = negWords Q R τ := by
    ext l
    constructor
    · rintro ⟨hl, hlen, hs⟩
      obtain ⟨h1, h2, h3⟩ := (hW l).1 hl
      refine ⟨h1, h2, h3, fun p hp => ?_, hlen⟩
      rw [hp] at hs
      have hs' : sigmaOf e τ.1 (τ.1 p) = none := hs
      rw [sigmaOf_apply e τ.2.1] at hs'
      cases hs'
    · rintro ⟨h1, h2, h3, h4, hlen⟩
      refine ⟨(hW l).2 ⟨h1, h2, h3⟩, hlen, ?_⟩
      cases hg : l.getLast? with
      | none => rfl
      | some a =>
        exact sigmaOf_none e (by rintro ⟨p, rfl⟩; exact h4 p hg)
  unfold walkH
  rw [hpos, hneg]

noncomputable def gainH (u : Fin 4 → Fin 256) : ℤ :=
  ∑ σ : Fin 4 → Option (Fin 4), if CondH u σ then walkH u σ else 0

theorem c4_eq_one {p : Fin 4 → Prop} (h : c4 p = 1) : ∃ a, p a ∧ ∀ b, p b → b = a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have hm : ∀ b, p b ↔ b = a := fun b => by
    have h1 : b ∈ univ.filter p ↔ b ∈ ({a} : Finset (Fin 4)) := by rw [ha]
    rw [Finset.mem_filter, Finset.mem_singleton] at h1
    exact ⟨fun hb => h1.1 ⟨Finset.mem_univ _, hb⟩, fun hb => (h1.2 hb).2⟩
  exact ⟨a, (hm a).2 rfl, fun b hb => (hm b).1 hb⟩

theorem c4_one_of {p : Fin 4 → Prop} {a : Fin 4} (h : ∀ b, p b ↔ b = a) : c4 p = 1 := by
  apply Finset.card_eq_one.2
  refine ⟨a, ?_⟩
  ext b
  rw [Finset.mem_filter, Finset.mem_singleton, ← h b]
  exact ⟨fun hb => hb.2, fun hb => ⟨Finset.mem_univ _, hb⟩⟩

theorem c4_zero_of {p : Fin 4 → Prop} (h : ∀ b, ¬ p b) : c4 p = 0 := by
  apply Finset.card_eq_zero.2
  rw [Finset.filter_eq_empty_iff]
  exact fun b _ => h b

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem gainH_vecQ (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (Q : Heads.TypeQ adj) (R : LRecQ Q) :
    gainH (vecQ Q R) = (Fintype.card (PosTripleQ Q R) : ℤ) - (Fintype.card (NegTripleQ Q R) : ℤ) := by
  obtain ⟨e, he⟩ := slotEquiv Q R
  have hhead : ∀ (p : R.paths) (a : Fin 4), Nat.testBit (tokA (vecQ Q R (e p).1).1) a.1 = true ↔
      adj (Q.h a) (p.1.head (R.valid p.1 p.2).1.1) := by
    intro p a
    have hv := R.valid p.1 p.2
    rw [he p, (tokOfPath_props Q p.1 hv.1 hv.2).2.1, ← shr_bit]
    exact qCol_bit_iff Q _ a
  have hsum : gainH (vecQ Q R) = ∑ τ : ValidAssignQ Q R, walkH (vecQ Q R) (sigmaOf e τ.1) := by
    unfold gainH
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun τ _ => sigmaOf e τ.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro τ _
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_, fun a i h => ?_⟩
      · by_cases hi : (vecQ Q R i).1 < 255
        · rw [if_pos hi]
          refine c4_one_of (a := τ.1 (e.symm ⟨i, hi⟩)) fun b => ⟨fun hb => ?_, ?_⟩
          · obtain ⟨p, rfl, hp⟩ := sigmaOf_some e τ.2.1 hb
            exact congrArg τ.1 (e.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext hp))
          · rintro rfl
            change sigmaOf e τ.1 (τ.1 (e.symm ⟨i, hi⟩)) = some i
            rw [sigmaOf_apply e τ.2.1, Equiv.apply_symm_apply]
        · rw [if_neg hi]
          refine c4_zero_of fun b hb => ?_
          obtain ⟨p, _, hp⟩ := sigmaOf_some e τ.2.1 hb
          exact hi (hp ▸ (e p).2)
      · obtain ⟨p, rfl, rfl⟩ := sigmaOf_some e τ.2.1 h
        exact (hhead p _).2 (τ.2.2 p)
    · intro τ₁ _ τ₂ _ h
      apply Subtype.ext
      funext p
      have h1 : sigmaOf e τ₂.1 (τ₁.1 p) = some (e p).1 := by
        rw [← sigmaOf_apply e τ₁.2.1 p]
        exact (congrFun h _).symm
      obtain ⟨p', hp', hep⟩ := sigmaOf_some e τ₂.2.1 h1
      obtain rfl := e.injective (Subtype.ext hep)
      exact hp'.symm
    · intro σ hσ
      obtain ⟨hcard, hbits⟩ := (Finset.mem_filter.1 hσ).2
      have hex : ∀ p : R.paths, ∃ a, σ a = some (e p).1 ∧ ∀ b, σ b = some (e p).1 → b = a := fun p =>
        c4_eq_one ((hcard (e p).1).trans (if_pos (e p).2))
      choose t ht htu using hex
      have htinj : Injective t := fun p p' h => e.injective (Subtype.ext (Option.some.inj
        ((ht p).symm.trans ((congrArg σ h).trans (ht p')))))
      refine ⟨⟨t, htinj, fun p => (hhead p _).1 (hbits _ _ (ht p))⟩, Finset.mem_univ _, ?_⟩
      funext a
      cases ha : σ a with
      | none =>
        refine sigmaOf_none e ?_
        rintro ⟨p, hp⟩
        have h2 := ht p
        rw [show t p = a from hp, ha] at h2
        cases h2
      | some i =>
        have hi : (vecQ Q R i).1 < 255 := by
          by_contra hi
          have h0 := hcard i
          rw [if_neg hi] at h0
          exact c4_ne_zero (p := fun b => σ b = some i) a ha h0
        have hta : a = t (e.symm ⟨i, hi⟩) := htu _ a (by rw [Equiv.apply_symm_apply]; exact ha)
        rw [hta]
        change sigmaOf e t (t (e.symm ⟨i, hi⟩)) = some i
        rw [sigmaOf_apply e htinj, Equiv.apply_symm_apply]
  rw [hsum, Finset.sum_congr rfl fun τ _ => walkH_sigmaOf htour Q R e he τ, Finset.sum_sub_distrib,
    card_posTripleQ, card_negTripleQ]
  push_cast <;> rfl

theorem gain_sumQ (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (Q : Heads.TypeQ adj) :
    ∑ u, (countQ Q u : ℤ) * gainH u = ∑ i : Fin 4, starGainInt adj Q.v (Q.h i) := by
  have hfib : ∑ u, (countQ Q u : ℤ) * gainH u = ∑ R : LRecQ Q, gainH (vecQ Q R) := by
    rw [← Finset.sum_fiberwise Finset.univ (vecQ Q) (fun R => gainH (vecQ Q R))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_congr rfl fun R hR => congrArg gainH (Finset.mem_filter.1 hR).2,
      Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hfib, Finset.sum_congr rfl fun R _ => gainH_vecQ htour Q R, Finset.sum_sub_distrib,
    Fin.sum_univ_four, starGain_sum_eq_ncard_diff hirr htour Q, ← denseQ_pos_bij Q, ← denseQ_neg_bij Q,
    Fintype.card_sigma, Fintype.card_sigma]
  push_cast <;> rfl

end VectorBridge

end OMA.Reid.Four.DenseQ

section Solution

open Classical Finset Function
open OMA.Reid.Four OMA.Reid.M2 OMA.Reid.Four.DenseQKernel OMA.Reid.Four.DenseQ

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H2_R1.H1 := by
  unfold OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H2_R1.H1
  intro b A B e c n R hirr htour v h hv hout hind hd
  let Q : Heads.TypeQ R := {
    irr := hirr
    tour := htour
    v := v
    h := h
    hv := hv
    out := hout
    induced := fun i j => (hind i j).trans (eH_iff i j) }
  have hQ : ∀ i, 4 ≤ Q.outletCount i := by
    intro i
    have he : Q.outlets i = Finset.univ.filter fun x => x ∉ insert v (univ.image h) ∧ R (h i) x := by
      ext x
      rw [mem_outlets_iff_qCol, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      rfl
    unfold Heads.Star4.outletCount
    rw [he]
    exact hd i
  refine ⟨countQ Q, ?_, ?_, ?_, ?_⟩
  · intro u hu
    apply Finset.card_eq_zero.2
    rw [Finset.filter_eq_empty_iff]
    rintro S _ rfl
    exact hu (vecQ_monotone Q S)
  · exact Finset.card_pos.2 ⟨emptyLRecQ Q, Finset.mem_filter.2 ⟨Finset.mem_univ _, vecQ_empty Q⟩⟩
  · intro u k q s _ h3 hq0 a z P hc
    have htr := transferQ Q hQ u k q s h3 hq0 hc
    fin_cases k <;> exact htr
  · exact le_of_eq (gain_sumQ hirr htour Q)

end Solution
