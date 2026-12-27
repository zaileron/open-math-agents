import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H2_R1
import Mathlib

/-!
# Named-outlet transfer and support leaf `Q2.H1`

Type Q, special head 0 or 1, two names, floors (2, 2, 3, 3). A record of type `u` with a marked admissible vertex for the empty slot `j` is turned
into a record of a type `w` by adding the marked vertex as a new path, or by splitting the path
through it; `undo` recovers the record and the mark, so the marked records of type `u` are at most
the records counted on the right-hand side. Dropping the last vertex gives the truncation bound.
-/

namespace OMA.NamedTransfer

open Classical Finset Function Fin.NatCast

section Records

variable {n N M : ℕ} [NeZero M]

/-- A legal exterior path with admissible start for slot `j` and end code `e`. -/
def Good (R : Fin n → Fin n → Prop) (K : Finset (Fin n)) (S : Fin N → Fin n → Prop)
    (enc : Fin n → ℕ) (j : Fin N) (l : List (Fin n)) (e : Fin M) : Prop :=
  l.Nodup ∧ (∀ x ∈ l, x ∉ K) ∧ l.IsChain R ∧ (∃ x ∈ l.head?, S j x) ∧ ∃ z ∈ l.getLast?, enc z = e.1

/-- Labelled records of type `u`. -/
def Rec (R : Fin n → Fin n → Prop) (K : Finset (Fin n)) (S : Fin N → Fin n → Prop)
    (enc : Fin n → ℕ) (u : Fin N → Fin M) : Set (Fin N → List (Fin n)) :=
  {r | #{j | r j ≠ []} ≤ 4 ∧ (∀ i j, i ≠ j → (r i).Disjoint (r j)) ∧
    ∀ j, if u j = 0 then r j = [] else Good R K S enc j (r j) (u j)}

variable {R : Fin n → Fin n → Prop} {K : Finset (Fin n)} {S : Fin N → Fin n → Prop}
  {enc : Fin n → ℕ}

theorem Good.ne_nil {j : Fin N} {l : List (Fin n)} {e : Fin M} (h : Good R K S enc j l e) :
    l ≠ [] := by
  rintro rfl
  obtain ⟨x, hx, -⟩ := h.2.2.2.1
  simp at hx

theorem rec_iff {u : Fin N → Fin M} {r : Fin N → List (Fin n)} :
    r ∈ Rec R K S enc u ↔ #{j | u j ≠ 0} ≤ 4 ∧
      (∀ a b x, x ∈ r a → x ∈ r b → a = b) ∧
      ∀ j, (u j = 0 → r j = []) ∧ (u j ≠ 0 → Good R K S enc j (r j) (u j)) := by
  have key : (∀ j, if u j = 0 then r j = [] else Good R K S enc j (r j) (u j)) ↔
      ∀ j, (u j = 0 → r j = []) ∧ (u j ≠ 0 → Good R K S enc j (r j) (u j)) := by
    refine forall_congr' fun j => ?_
    by_cases h : u j = 0 <;> simp [h]
  have hdis : (∀ i j, i ≠ j → (r i).Disjoint (r j)) ↔ ∀ a b x, x ∈ r a → x ∈ r b → a = b := by
    constructor
    · intro h a b x ha hb
      by_contra hab
      exact h a b hab ha hb
    · intro h i j hij x hx hy
      exact hij (h i j x hx hy)
  unfold Rec
  rw [Set.mem_setOf_eq, key, hdis]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨le_trans (card_le_card ?_) h1, h2, h3⟩
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ((h3 j).2 hj).ne_nil
  · rintro ⟨h1, h2, h3⟩
    refine ⟨le_trans (card_le_card ?_) h1, h2, h3⟩
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact fun h0 => hj ((h3 j).1 h0)

theorem rec_finite (u : Fin N → Fin M) : (Rec R K S enc u).Finite := by
  have h1 : ({l : List (Fin n) | l.Nodup}).Finite :=
    Set.finite_coe_iff.1 (inferInstanceAs (Finite {l : List (Fin n) // l.Nodup}))
  refine (Set.Finite.pi' (fun _ : Fin N => h1)).subset ?_
  intro r hr j
  have h := (rec_iff.1 hr).2.2 j
  by_cases h0 : u j = 0
  · simp [h.1 h0]
  · exact (h.2 h0).1

/-- Records of type `u` as a finset. -/
noncomputable def RecF (R : Fin n → Fin n → Prop) (K : Finset (Fin n)) (S : Fin N → Fin n → Prop)
    (enc : Fin n → ℕ) (u : Fin N → Fin M) : Finset (Fin N → List (Fin n)) :=
  (rec_finite (R := R) (K := K) (S := S) (enc := enc) u).toFinset

theorem mem_recF {u : Fin N → Fin M} {r : Fin N → List (Fin n)} :
    r ∈ RecF R K S enc u ↔ r ∈ Rec R K S enc u := by
  simp [RecF]

theorem ncard_rec (u : Fin N → Fin M) : (Rec R K S enc u).ncard = #(RecF R K S enc u) :=
  Set.ncard_eq_toFinset_card _ _

theorem card_insert_occ {u w : Fin N → Fin M} {j : Fin N} (hc : #{i | u i ≠ 0} < 4)
    (h : ∀ i, i ≠ j → w i ≠ 0 → u i ≠ 0) : #{i | w i ≠ 0} ≤ 4 := by
  have h1 : (univ.filter fun i => w i ≠ 0) ⊆ insert j (univ.filter fun i => u i ≠ 0) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, mem_insert] at hi ⊢
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (h i hij hi)
  have h2 := card_le_card h1
  have h3 := card_insert_le j (univ.filter fun i => u i ≠ 0)
  omega

/-- Which inverse operations lead from `w` back to `u`: delete slot `j` (`none`), or append slot
`j` to slot `p` (`some p`). -/
def Tag (C : Fin M → Prop) (u : Fin N → Fin M) (j : Fin N) (w : Fin N → Fin M) :
    Option (Fin N) → Prop
  | none => update w j 0 = u ∧ C (w j)
  | some p => p ≠ j ∧ w p ≠ 0 ∧ w j ≠ 0 ∧ update (update w j 0) p (w j) = u

/-- Inverse operation on records. -/
def undo (j : Fin N) (r : Fin N → List (Fin n)) : Option (Fin N) → Fin N → List (Fin n)
  | none => update r j []
  | some p => update (update r j []) p (r p ++ r j)

theorem transfer_card (enc0 : ∀ z, enc z ≠ 0) (encM : ∀ z, enc z < M) (v : Fin n)
    (u : Fin N → Fin M) (j : Fin N) (hu : u j = 0) (hc : #{i | u i ≠ 0} < 4)
    (C : Fin M → Prop) (hC : ∀ z, z ∉ K → S j z → ∀ e : Fin M, e.1 = enc z → C e) (d : ℕ)
    (hd : ∀ r ∈ Rec R K S enc u, d ≤ #{z | z ∉ K ∧ S j z ∧ ∀ i, z ∉ (r i).head?}) :
    d * (Rec R K S enc u).ncard ≤
      ∑ w : Fin N → Fin M, #{t | Tag C u j w t} * (Rec R K S enc w).ncard := by
  let marks : (Fin N → List (Fin n)) → Finset (Fin n) :=
    fun r => univ.filter fun z => z ∉ K ∧ S j z ∧ ∀ i, z ∉ (r i).head?
  let D := (RecF R K S enc u).sigma marks
  let B := (univ : Finset (Fin N → Fin M)).sigma
    fun w => (univ.filter fun t => Tag C u j w t) ×ˢ RecF R K S enc w
  have hB : #B = ∑ w : Fin N → Fin M, #{t | Tag C u j w t} * (Rec R K S enc w).ncard := by
    simp only [B, card_sigma, card_product, ncard_rec]
  have hD : d * (Rec R K S enc u).ncard ≤ #D := by
    rw [ncard_rec, card_sigma, mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun r hr => hd r (mem_recF.1 hr)
  refine hD.trans (le_trans ?_ hB.le)
  let g : (Σ _ : Fin N → Fin M, Option (Fin N) × (Fin N → List (Fin n))) →
      (Σ _ : Fin N → List (Fin n), Fin n) :=
    fun q => ⟨undo j q.2.2 q.2.1, (q.2.2 j).head?.getD v⟩
  refine card_le_card_of_surjOn g ?_
  rintro ⟨r, z⟩ hrz
  have hrz' := mem_sigma.1 (mem_coe.1 hrz)
  have hr := mem_recF.1 hrz'.1
  have hz := (mem_filter.1 hrz'.2).2
  obtain ⟨hzK, hzS, hzh⟩ := hz
  dsimp only at hr hzK hzS hzh
  obtain ⟨-, hdis, hgood⟩ := rec_iff.1 hr
  have hrj : r j = [] := (hgood j).1 hu
  by_cases hex : ∃ p, z ∈ r p
  · obtain ⟨p, hp⟩ := hex
    have hpj : p ≠ j := by
      rintro rfl
      simp [hrj] at hp
    have hup : u p ≠ 0 := by
      intro h0
      simp [(hgood p).1 h0] at hp
    obtain ⟨l1, l2, hl⟩ := List.append_of_mem hp
    have hl1 : l1 ≠ [] := by
      rintro rfl
      exact hzh p (by simp [hl])
    obtain ⟨gnd, gK, gch, ⟨x, hx, hSx⟩, ⟨y, hy, hey⟩⟩ := (hgood p).2 hup
    rw [hl] at gnd gK gch hx hy
    have hend : (⟨enc (l1.getLast hl1), encM _⟩ : Fin M) ≠ 0 := by
      intro h0
      exact enc0 (l1.getLast hl1) (by simpa using congrArg Fin.val h0)
    let w : Fin N → Fin M := update (update u j (u p)) p ⟨enc (l1.getLast hl1), encM _⟩
    let r' : Fin N → List (Fin n) := update (update r j (z :: l2)) p l1
    have hwp : w p = ⟨enc (l1.getLast hl1), encM _⟩ := by simp [w]
    have hwj : w j = u p := by simp [w, hpj.symm]
    have hwo : ∀ i, i ≠ j → i ≠ p → w i = u i := by
      intro i h1 h2; simp [w, h1, h2]
    have hrp' : r' p = l1 := by simp [r']
    have hrj' : r' j = z :: l2 := by simp [r', hpj.symm]
    have hro' : ∀ i, i ≠ j → i ≠ p → r' i = r i := by
      intro i h1 h2; simp [r', h1, h2]
    have htag : Tag C u j w (some p) := by
      refine ⟨hpj, by rw [hwp]; exact hend, by rw [hwj]; exact hup, ?_⟩
      funext i
      by_cases hip : i = p
      · subst hip; simp [hwj]
      · by_cases hij : i = j
        · subst hij; simp [hip, hu]
        · simp [hip, hij, hwo i hij hip]
    have hrec : r' ∈ Rec R K S enc w := by
      refine rec_iff.2 ⟨card_insert_occ (j := j) hc ?_, ?_, ?_⟩
      · intro i hij hwi
        by_cases hip : i = p
        · subst hip; exact hup
        · rwa [hwo i hij hip] at hwi
      · have hmem : ∀ a x, x ∈ r' a → (a = j ∧ x ∈ z :: l2) ∨ (a = p ∧ x ∈ l1) ∨
            (a ≠ p ∧ x ∈ r a) := by
          intro a x hxa
          by_cases hap : a = p
          · subst hap; rw [hrp'] at hxa; exact Or.inr (Or.inl ⟨rfl, hxa⟩)
          · by_cases haj : a = j
            · subst haj; rw [hrj'] at hxa; exact Or.inl ⟨rfl, hxa⟩
            · rw [hro' a haj hap] at hxa; exact Or.inr (Or.inr ⟨hap, hxa⟩)
        have hsub1 : ∀ x, x ∈ l1 → x ∈ r p := by
          intro x hx; rw [hl]; exact List.mem_append_left _ hx
        have hsub2 : ∀ x, x ∈ z :: l2 → x ∈ r p := by
          intro x hx; rw [hl]; exact List.mem_append_right _ hx
        have hd12 : ∀ x, x ∈ l1 → x ∈ z :: l2 → False := by
          intro x h1 h2
          exact (List.nodup_append.1 gnd).2.2 x h1 x h2 rfl
        intro a b x ha hb
        rcases hmem a x ha with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨h1', h1⟩ <;>
          rcases hmem b x hb with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨h2', h2⟩
        · rfl
        · exact (hd12 x h2 h1).elim
        · exact (h2' (hdis _ _ x h2 (hsub2 x h1))).elim
        · exact (hd12 x h1 h2).elim
        · rfl
        · exact (h2' (hdis _ _ x h2 (hsub1 x h1))).elim
        · exact (h1' (hdis _ _ x h1 (hsub2 x h2))).elim
        · exact (h1' (hdis _ _ x h1 (hsub1 x h2))).elim
        · exact hdis _ _ x h1 h2
      · intro i
        by_cases hip : i = p
        · subst hip
          rw [hwp, hrp']
          refine ⟨fun h => (hend h).elim, fun _ => ⟨(List.nodup_append.1 gnd).1,
            fun x hx => gK x (List.mem_append_left _ hx), (List.isChain_append.1 gch).1,
            ⟨x, ?_, hSx⟩, ⟨l1.getLast hl1, by simp [List.getLast?_eq_some_getLast hl1], rfl⟩⟩⟩
          cases l1 with
          | nil => exact (hl1 rfl).elim
          | cons a t => simpa using hx
        · by_cases hij : i = j
          · subst hij
            rw [hwj, hrj']
            refine ⟨fun h => (hup h).elim, fun _ => ⟨(List.nodup_append.1 gnd).2.1,
              fun x hx => gK x (List.mem_append_right _ hx), (List.isChain_append.1 gch).2.1,
              ⟨z, by simp, hzS⟩, ⟨y, ?_, hey⟩⟩⟩
            simpa [List.getLast?_append] using hy
          · rw [hwo i hij hip, hro' i hij hip]
            exact hgood i
    refine ⟨⟨w, some p, r'⟩, ?_, ?_⟩
    · refine mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_product.2 ⟨?_, mem_recF.2 hrec⟩⟩)
      exact mem_filter.2 ⟨mem_univ _, htag⟩
    · have h1 : undo j r' (some p) = r := by
        funext i
        by_cases hip : i = p
        · subst hip; simp [undo, hrp', hrj', hl]
        · by_cases hij : i = j
          · subst hij; simp [undo, hip, hrj]
          · simp [undo, hip, hij, hro' i hij hip]
      have h2 : (r' j).head?.getD v = z := by simp [hrj']
      simp only [g, h1, h2]
  · have hnot : ∀ p, z ∉ r p := fun p hp => hex ⟨p, hp⟩
    have hend : (⟨enc z, encM _⟩ : Fin M) ≠ 0 := by
      intro h0
      exact enc0 z (by simpa using congrArg Fin.val h0)
    let w : Fin N → Fin M := update u j ⟨enc z, encM _⟩
    let r' : Fin N → List (Fin n) := update r j [z]
    have hwj : w j = ⟨enc z, encM _⟩ := by simp [w]
    have hwo : ∀ i, i ≠ j → w i = u i := by intro i h1; simp [w, h1]
    have hrj' : r' j = [z] := by simp [r']
    have hro' : ∀ i, i ≠ j → r' i = r i := by intro i h1; simp [r', h1]
    have htag : Tag C u j w none := by
      refine ⟨?_, hC z hzK hzS _ (by rw [hwj])⟩
      funext i
      by_cases hij : i = j
      · subst hij; simp [hu]
      · simp [hij, hwo i hij]
    have hrec : r' ∈ Rec R K S enc w := by
      refine rec_iff.2 ⟨card_insert_occ (j := j) hc ?_, ?_, ?_⟩
      · intro i hij hwi
        rwa [hwo i hij] at hwi
      · intro a b x ha hb
        by_cases haj : a = j
        · by_cases hbj : b = j
          · rw [haj, hbj]
          · subst haj
            rw [hrj', List.mem_singleton] at ha
            rw [hro' b hbj, ha] at hb
            exact (hnot b hb).elim
        · by_cases hbj : b = j
          · subst hbj
            rw [hrj', List.mem_singleton] at hb
            rw [hro' a haj, hb] at ha
            exact (hnot a ha).elim
          · rw [hro' a haj] at ha
            rw [hro' b hbj] at hb
            exact hdis a b x ha hb
      · intro i
        by_cases hij : i = j
        · subst hij
          rw [hwj, hrj']
          exact ⟨fun h => (hend h).elim, fun _ => ⟨by simp, by simpa using hzK, by simp,
            ⟨z, by simp, hzS⟩, ⟨z, by simp, rfl⟩⟩⟩
        · rw [hwo i hij, hro' i hij]
          exact hgood i
    refine ⟨⟨w, none, r'⟩, ?_, ?_⟩
    · refine mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_product.2 ⟨?_, mem_recF.2 hrec⟩⟩)
      exact mem_filter.2 ⟨mem_univ _, htag⟩
    · have h1 : undo j r' none = r := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [undo, hrj]
        · simp [undo, hij, hro' i hij]
      have h2 : (r' j).head?.getD v = z := by simp [hrj']
      simp only [g, h1, h2]

theorem truncate_card (enc0 : ∀ z, enc z ≠ 0) (encM : ∀ z, enc z < M)
    (u : Fin N → Fin M) (j : Fin N) (hu : u j ≠ 0) (z0 : Fin n)
    (hz0 : ∀ z, enc z = (u j).1 → z = z0) (hS : ¬ S j z0) :
    (Rec R K S enc u).ncard ≤
      ∑ w : Fin N → Fin M, (if w j ≠ 0 ∧ w j ≠ u j ∧ update w j (u j) = u then 1 else 0) *
        (Rec R K S enc w).ncard := by
  let B := (univ.filter fun w : Fin N → Fin M =>
    w j ≠ 0 ∧ w j ≠ u j ∧ update w j (u j) = u).sigma fun w => RecF R K S enc w
  have hB : #B = ∑ w : Fin N → Fin M,
      (if w j ≠ 0 ∧ w j ≠ u j ∧ update w j (u j) = u then 1 else 0) *
        (Rec R K S enc w).ncard := by
    simp only [B, card_sigma, sum_filter, ncard_rec, ite_mul, one_mul, zero_mul]
  rw [ncard_rec, ← hB]
  let g : (Σ _ : Fin N → Fin M, (Fin N → List (Fin n))) → (Fin N → List (Fin n)) :=
    fun q => update q.2 j (q.2 j ++ [z0])
  refine card_le_card_of_surjOn g ?_
  intro r hr0
  have hr := mem_recF.1 (mem_coe.1 hr0)
  obtain ⟨h4, hdis, hgood⟩ := rec_iff.1 hr
  have hg := (hgood j).2 hu
  have hne := hg.ne_nil
  obtain ⟨gnd, gK, gch, ⟨x, hx, hSx⟩, ⟨y, hy, hey⟩⟩ := hg
  have hyz : y = z0 := hz0 y hey
  obtain ⟨l, hl⟩ : ∃ l, r j = l ++ [z0] := by
    refine ⟨(r j).dropLast, ?_⟩
    have h1 := List.dropLast_append_getLast hne
    have h2 : (r j).getLast hne = z0 := by
      rw [List.getLast?_eq_some_getLast hne] at hy
      rw [← hyz]
      simpa using hy
    rw [h2] at h1
    exact h1.symm
  rw [hl] at gnd gK gch hx
  have hlne : l ≠ [] := by
    rintro rfl
    have : z0 = x := by simpa using hx
    exact hS (this ▸ hSx)
  have hz0l : z0 ∉ l := by
    intro h
    exact (List.nodup_append.1 gnd).2.2 z0 h z0 (by simp) rfl
  have hend : (⟨enc (l.getLast hlne), encM _⟩ : Fin M) ≠ 0 := by
    intro h0
    exact enc0 (l.getLast hlne) (by simpa using congrArg Fin.val h0)
  let w : Fin N → Fin M := update u j ⟨enc (l.getLast hlne), encM _⟩
  let r' : Fin N → List (Fin n) := update r j l
  have hwj : w j = ⟨enc (l.getLast hlne), encM _⟩ := by simp [w]
  have hwo : ∀ i, i ≠ j → w i = u i := by intro i h1; simp [w, h1]
  have hrj' : r' j = l := by simp [r']
  have hro' : ∀ i, i ≠ j → r' i = r i := by intro i h1; simp [r', h1]
  have hrec : r' ∈ Rec R K S enc w := by
    refine rec_iff.2 ⟨le_trans (card_le_card ?_) h4, ?_, ?_⟩
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_cases hij : i = j
      · subst hij; exact hu
      · rwa [hwo i hij] at hi
    · have hsub : ∀ a x, x ∈ r' a → x ∈ r a := by
        intro a x hxa
        by_cases haj : a = j
        · subst haj; rw [hrj'] at hxa; rw [hl]; exact List.mem_append_left _ hxa
        · rwa [hro' a haj] at hxa
      intro a b x ha hb
      exact hdis a b x (hsub a x ha) (hsub b x hb)
    · intro i
      by_cases hij : i = j
      · subst hij
        rw [hwj, hrj']
        refine ⟨fun h => (hend h).elim, fun _ => ⟨(List.nodup_append.1 gnd).1,
          fun x hx => gK x (List.mem_append_left _ hx), (List.isChain_append.1 gch).1,
          ⟨x, ?_, hSx⟩, ⟨l.getLast hlne, by simp [List.getLast?_eq_some_getLast hlne], rfl⟩⟩⟩
        cases l with
        | nil => exact (hlne rfl).elim
        | cons a t => simpa using hx
      · rw [hwo i hij, hro' i hij]
        exact hgood i
  refine ⟨⟨w, r'⟩, ?_, ?_⟩
  · refine mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩, mem_recF.2 hrec⟩)
    · change w j ≠ 0
      rw [hwj]; exact hend
    · intro h
      change w j = u j at h
      rw [hwj] at h
      exact hz0l (hz0 _ (congrArg Fin.val h) ▸ List.getLast_mem hlne)
    · simp [w]
  · funext i
    by_cases hij : i = j
    · subst hij; simp [g, hrj', hl]
    · simp [g, hij, hro' i hij]

end Records

theorem col_lt_16 {n : ℕ} (R : Fin n → Fin n → Prop) (h : Fin 4 ↪ Fin n) (x : Fin n) :
    (∑ i : Fin 4, if R (h i) x then 2 ^ i.1 else 0) < 16 := by
  rw [Fin.sum_univ_four]
  by_cases h0 : R (h 0) x <;> by_cases h1 : R (h 1) x <;>
    by_cases h2 : R (h 2) x <;> by_cases h3 : R (h 3) x <;> simp [h0, h1, h2, h3]

theorem col_testBit_iff {n : ℕ} (R : Fin n → Fin n → Prop) (h : Fin 4 ↪ Fin n) (x : Fin n)
    (i : Fin 4) :
    Nat.testBit (∑ m : Fin 4, if R (h m) x then 2 ^ m.1 else 0) i.1 = true ↔ R (h i) x := by
  rw [Fin.sum_univ_four]
  fin_cases i <;> by_cases h0 : R (h 0) x <;> by_cases h1 : R (h 1) x <;>
    by_cases h2 : R (h 2) x <;> by_cases h3 : R (h 3) x <;> simp [h0, h1, h2, h3] <;> decide

theorem cast_val {m a : ℕ} [NeZero m] (h : a < m) : ((a : ℕ) : Fin m).1 = a := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt h]

section Named

variable {n k N M : ℕ} [NeZero k] [NeZero N] [NeZero M]

theorem named_core (hN : N = k + 4) (hM : M = 17 + k)
    (R : Fin n → Fin n → Prop) (K : Finset (Fin n)) (h : Fin 4 ↪ Fin n) (nm : Fin k ↪ Fin n)
    (s : Fin 4) (fl : ℕ → ℕ) (col : Fin n → ℕ) (hcol : ∀ x (i : Fin 4), (col x).testBit i.1 = true ↔ R (h i) x)
    (hc16 : ∀ x, col x < 16) (enc : Fin n → ℕ) (hen : ∀ a, enc (nm a) = 17 + a.1)
    (heo : ∀ z, (∀ a, z ≠ nm a) → enc z = 1 + col z)
    (hnm : ∀ x, (x ∉ K ∧ R (h s) x) ↔ ∃ a, x = nm a)
    (hfl : ∀ i : Fin 4, fl i.1 ≤ #{x | x ∉ K ∧ R (h i) x}) (v : Fin n) :
    let b := Nat.testBit
    let S := fun (j : Fin N) (x : Fin n) =>
      if j.1 < k then x = nm ↑j.1 else R (h ↑(j.1 - k)) x ∧ ∀ a, x ≠ nm a
    let X (u : Fin N → Fin M) : ℕ := (Rec R K S enc u).ncard
    (∀ u, (u ↑(k + s.1) ≠ 0 ∨ 4 < #{j | u j ≠ 0} ∨ ∃ i, let x := (u i).1; x ≠ 0 ∧ (x ≤ 16 ∧ b (x - 1) s.1 ∨
      17 ≤ x ∧ ((∃ j, j ≠ i ∧ u i = u j) ∨ x ≠ 17 + i.1 ∧ u ↑(x - 17) ≠ 0))) → X u = 0) ∧ 0 < X 0 ∧
    (∀ u j, j.1 ≠ k + s.1 → u j = 0 → #{i | u i ≠ 0} < 4 →
      let d := if j.1 < k then 1 else fl (j.1 - k) - #{a | b (col (nm a)) (j.1 - k)} - #{m | k ≤ m.1 ∧ u m ≠ 0}
      0 < d → d * X u ≤ ∑ w, ((if update w j 0 = u ∧ let x := (w j).1
        (if j.1 < k then x = 17 + j.1 else x ≤ 16 ∧ b (x - 1) (j.1 - k)) then 1 else 0) +
        #{p | p ≠ j ∧ w p ≠ 0 ∧ w j ≠ 0 ∧ update (update w j 0) p (w j) = u}) * X w) ∧
    (∀ u j, 17 ≤ (u j).1 → (u j).1 ≠ 17 + j.1 →
      X u ≤ ∑ w, (if w j ≠ 0 ∧ w j ≠ u j ∧ update w j (u j) = u then 1 else 0) * X w) := by
  intro b S X
  have hSn : ∀ (j : Fin N) x, j.1 < k → (S j x ↔ x = nm ↑j.1) := by
    intro j x hj; simp only [S, if_pos hj]
  have hSo : ∀ (j : Fin N) x, ¬ j.1 < k → (S j x ↔ R (h ↑(j.1 - k)) x ∧ ∀ a, x ≠ nm a) := by
    intro j x hj; simp only [S, if_neg hj]
  clear_value S
  have hh : ∀ j : Fin N, ¬ j.1 < k → ((j.1 - k : ℕ) : Fin 4).1 = j.1 - k := by
    intro j hj; exact cast_val (by have := j.2; omega)
  have hnK : ∀ a, nm a ∉ K := fun a => ((hnm _).2 ⟨a, rfl⟩).1
  have enc0 : ∀ z, enc z ≠ 0 := by
    intro z
    by_cases hz : ∃ a, z = nm a
    · obtain ⟨a, rfl⟩ := hz; rw [hen]; omega
    · rw [heo z fun a ha => hz ⟨a, ha⟩]; omega
  have encM : ∀ z, enc z < M := by
    intro z
    by_cases hz : ∃ a, z = nm a
    · obtain ⟨a, rfl⟩ := hz; rw [hen]; have := a.2; omega
    · rw [heo z fun a ha => hz ⟨a, ha⟩]; have := hc16 z; omega
  have hname : ∀ z, 17 ≤ enc z → ∃ a, z = nm a ∧ a.1 = enc z - 17 := by
    intro z hz17
    by_cases hz : ∃ a, z = nm a
    · obtain ⟨a, rfl⟩ := hz; exact ⟨a, rfl, by rw [hen]; omega⟩
    · rw [heo z fun a ha => hz ⟨a, ha⟩] at hz17; have := hc16 z; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hbad
    have hem : Rec R K S enc u = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun r hr => ?_
      obtain ⟨h4, hdis, hgood⟩ := rec_iff.1 hr
      rcases hbad with h1 | h1 | ⟨i, hx0, h1⟩
      · have hv : ((k + s.1 : ℕ) : Fin N).1 = k + s.1 := cast_val (by have := s.2; omega)
        obtain ⟨_, gK, _, ⟨x, hx, hSx⟩, _⟩ := (hgood _).2 h1
        rw [hSo _ _ (by rw [hv]; omega), hv, Nat.add_sub_cancel_left, Fin.cast_val_eq_self] at hSx
        obtain ⟨a, ha⟩ := (hnm x).1 ⟨gK x (List.mem_of_mem_head? hx), hSx.1⟩
        exact hSx.2 a ha
      · omega
      · have hui : u i ≠ 0 := fun h0 => hx0 (by rw [h0]; rfl)
        obtain ⟨gnd, gK, _, _, ⟨z, hz, hez⟩⟩ := (hgood i).2 hui
        have hzm : z ∈ r i := List.mem_of_getLast? hz
        rcases h1 with ⟨hle, hbit⟩ | ⟨hge, h1⟩
        · have hnn : ∀ a, z ≠ nm a := by
            rintro a rfl
            rw [hen] at hez; omega
          rw [← hez, heo z hnn, Nat.add_sub_cancel_left] at hbit
          obtain ⟨a, ha⟩ := (hnm z).1 ⟨gK z hzm, (hcol z s).1 hbit⟩
          exact hnn a ha
        · obtain ⟨a, rfl, ha⟩ := hname z (by omega)
          rcases h1 with ⟨j, hji, huj⟩ | ⟨hne, hua⟩
          · have huj0 : u j ≠ 0 := huj ▸ hui
            obtain ⟨_, _, _, _, ⟨z', hz', hez'⟩⟩ := (hgood j).2 huj0
            obtain ⟨a', rfl, ha'⟩ := hname z' (by rw [hez', ← huj]; exact hge)
            have haa : a' = a := Fin.ext (by rw [ha, ha', hez, hez', huj])
            subst haa
            exact hji (hdis _ _ _ (List.mem_of_getLast? hz') hzm)
          · have hv : (((u i).1 - 17 : ℕ) : Fin N).1 = (u i).1 - 17 :=
              cast_val (by have := (u i).2; omega)
            have hlt : (((u i).1 - 17 : ℕ) : Fin N).1 < k := by
              rw [hv]; have := (u i).2; omega
            obtain ⟨_, _, _, ⟨x, hx, hSx⟩, _⟩ := (hgood _).2 hua
            rw [hSn _ _ hlt] at hSx
            have hxa : x = nm a := by
              rw [hSx]; congr 1; apply Fin.ext; rw [cast_val hlt, hv, ha, hez]
            subst hxa
            have := hdis _ _ _ (List.mem_of_mem_head? hx) hzm
            have h3 := congrArg Fin.val this
            rw [hv] at h3
            omega
    simp only [X, hem, Set.ncard_empty]
  · have hmem : (fun _ => []) ∈ Rec R K S enc (0 : Fin N → Fin M) := by
      refine rec_iff.2 ⟨by simp, by simp, fun j => ⟨fun _ => rfl, fun h0 => (h0 rfl).elim⟩⟩
    exact (Set.ncard_pos (rec_finite _)).2 ⟨_, hmem⟩
  · intro u j hjs huj hc d hd0
    have hmain := transfer_card (R := R) (K := K) (S := S) enc0 encM v u j huj hc
      (fun e => if j.1 < k then e.1 = 17 + j.1 else e.1 ≤ 16 ∧ b (e.1 - 1) (j.1 - k)) ?_ d ?_
    · refine hmain.trans (le_of_eq (sum_congr rfl fun w _ => ?_))
      refine congrArg₂ (· * ·) ?_ rfl
      rw [card_filter, Fintype.sum_option, card_filter]
      congr 1
      · by_cases hq : Tag (fun e : Fin M => if j.1 < k then e.1 = 17 + j.1 else e.1 ≤ 16 ∧ b (e.1 - 1) (j.1 - k)) u j w none
        · rw [if_pos hq]; exact (if_pos hq).symm
        · rw [if_neg hq]; exact (if_neg hq).symm
      · refine sum_congr rfl fun p _ => ?_
        by_cases hq : Tag (fun e : Fin M => if j.1 < k then e.1 = 17 + j.1 else e.1 ≤ 16 ∧ b (e.1 - 1) (j.1 - k)) u j w (some p)
        · rw [if_pos hq]; exact (if_pos hq).symm
        · rw [if_neg hq]; exact (if_neg hq).symm
    · intro z hzK hzS e he
      by_cases hj : j.1 < k
      · simp only [if_pos hj]
        rw [hSn _ _ hj] at hzS
        rw [he, hzS, hen, cast_val hj]
      · simp only [if_neg hj]
        rw [hSo _ _ hj] at hzS
        rw [he, heo z hzS.2, Nat.add_sub_cancel_left]
        refine ⟨by have := hc16 z; omega, ?_⟩
        have := (hcol z ↑(j.1 - k)).2 hzS.1
        rwa [hh j hj] at this
    · intro r hr
      obtain ⟨-, hdis, hgood⟩ := rec_iff.1 hr
      have hhead : ∀ i z, z ∈ (r i).head? → u i ≠ 0 ∧ S i z := by
        intro i z hz
        have hui : u i ≠ 0 := by
          intro h0
          rw [(hgood i).1 h0] at hz
          simp at hz
        obtain ⟨_, _, _, ⟨x, hx, hSx⟩, _⟩ := (hgood i).2 hui
        have : x = z := Option.mem_unique hx hz
        exact ⟨hui, this ▸ hSx⟩
      by_cases hj : j.1 < k
      · simp only [d, if_pos hj]
        refine card_pos.2 ⟨nm ↑j.1, mem_filter.2 ⟨mem_univ _, hnK _, (hSn _ _ hj).2 rfl, ?_⟩⟩
        intro i hi
        obtain ⟨hui, hSi⟩ := hhead i _ hi
        by_cases hik : i.1 < k
        · rw [hSn _ _ hik] at hSi
          have h3 := congrArg Fin.val (nm.injective hSi)
          rw [cast_val hj, cast_val hik] at h3
          exact hui (Fin.ext h3 ▸ huj)
        · rw [hSo _ _ hik] at hSi
          exact hSi.2 _ rfl
      · simp only [d, if_neg hj]
        have hf := hfl ↑(j.1 - k)
        rw [hh j hj] at hf
        have hsub : (univ.filter fun x => x ∉ K ∧ R (h ↑(j.1 - k)) x) ⊆
            ((univ.filter fun z => z ∉ K ∧ S j z ∧ ∀ i, z ∉ (r i).head?) ∪
              (univ.filter fun a => b (col (nm a)) (j.1 - k)).image nm) ∪
              (univ.filter fun m : Fin N => k ≤ m.1 ∧ u m ≠ 0).image fun m => (r m).head?.getD v := by
          intro x hx
          obtain ⟨hxK, hxR⟩ := (mem_filter.1 hx).2
          by_cases hxn : ∃ a, x = nm a
          · obtain ⟨a, rfl⟩ := hxn
            refine mem_union_left _ (mem_union_right _ (mem_image_of_mem _
              (mem_filter.2 ⟨mem_univ _, ?_⟩)))
            have := (hcol (nm a) ↑(j.1 - k)).2 hxR
            rwa [hh j hj] at this
          · have hxn' : ∀ a, x ≠ nm a := fun a ha => hxn ⟨a, ha⟩
            by_cases hex : ∃ i, x ∈ (r i).head?
            · obtain ⟨i, hi⟩ := hex
              obtain ⟨hui, hSi⟩ := hhead i _ hi
              refine mem_union_right _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_, hui⟩, ?_⟩)
              · by_contra hik
                rw [hSn _ _ (by omega)] at hSi
                exact hxn' _ hSi
              · rw [Option.mem_def.1 hi]; rfl
            · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hxK,
                (hSo _ _ hj).2 ⟨hxR, hxn'⟩, fun i hi => hex ⟨i, hi⟩⟩))
        have h1 := card_le_card hsub
        have h2 := card_union_le ((univ.filter fun z => z ∉ K ∧ S j z ∧ ∀ i, z ∉ (r i).head?) ∪
              (univ.filter fun a => b (col (nm a)) (j.1 - k)).image nm)
              ((univ.filter fun m : Fin N => k ≤ m.1 ∧ u m ≠ 0).image fun m => (r m).head?.getD v)
        have h3 := card_union_le (univ.filter fun z => z ∉ K ∧ S j z ∧ ∀ i, z ∉ (r i).head?)
              ((univ.filter fun a => b (col (nm a)) (j.1 - k)).image nm)
        have h4 : #((univ.filter fun a => b (col (nm a)) (j.1 - k)).image nm) ≤ _ := card_image_le
        have h5 : #((univ.filter fun m : Fin N => k ≤ m.1 ∧ u m ≠ 0).image
          fun m => (r m).head?.getD v) ≤ _ := card_image_le
        omega
  · intro u j h17 hne
    have huj : u j ≠ 0 := by
      intro h0
      rw [h0] at h17
      simp at h17
    have hlt : (u j).1 - 17 < k := by have := (u j).2; omega
    refine truncate_card (R := R) (K := K) (S := S) enc0 encM u j huj (nm ⟨(u j).1 - 17, hlt⟩) ?_ ?_
    · intro z hz
      obtain ⟨a, rfl, ha⟩ := hname z (by omega)
      congr 1
      exact Fin.ext (by rw [ha, hz])
    · intro hS
      by_cases hj : j.1 < k
      · rw [hSn _ _ hj] at hS
        have h3 := congrArg Fin.val (nm.injective hS)
        rw [cast_val hj] at h3
        dsimp only at h3
        omega
      · rw [hSo _ _ hj] at hS
        exact hS.2 _ rfl

end Named

end OMA.NamedTransfer

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro n R hirr htour v h hhv hRv s nm hs hcore K col cs hnm hmono hfl enc X
  have hch : ∀ a : Fin 2, enc (nm a) = 17 + a.1 := by
    intro a
    have hx : ∃ a', nm a = nm a' := ⟨a, rfl⟩
    have h1 : enc (nm a) = 17 + (Classical.choose hx).1 := dif_pos hx
    rw [h1, ← nm.injective (Classical.choose_spec hx)]
  have hor : ∀ z, (∀ a, z ≠ nm a) → enc z = 1 + col z := by
    intro z hz
    exact dif_neg fun hx => hx.elim hz
  obtain ⟨h1, h2, h3, h4⟩ := OMA.NamedTransfer.named_core (k := 2) (N := 6) (M := 19) rfl rfl
    R K h nm s (fun m => if m < 2 then 2 else 3) col (OMA.NamedTransfer.col_testBit_iff R h)
    (OMA.NamedTransfer.col_lt_16 R h) enc hch hor hnm
    (by intro i; have hi := hfl i; fin_cases i <;> exact hi) v
  exact ⟨h1, h2, h3⟩
