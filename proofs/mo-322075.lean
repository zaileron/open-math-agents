import OMAStatements.S_mo_322075

namespace OMA.S_mo_322075.Aux

open Classical SimpleGraph Finset

lemma exists_adj_of_reachable {W : Type} {K : SimpleGraph W} :
    ∀ {x y : W}, x ≠ y → K.Reachable x y → ∃ z, K.Adj x z := by
  intro x y hne hr
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact absurd rfl hne
  | cons h _ => exact ⟨_, h⟩

/-- In a 2-connected graph every vertex has two distinct neighbours. -/
lemma two_nbrs {V : Type} [Fintype V] {H : SimpleGraph V} (hH : IsKConnected 2 H) (v : V) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ H.Adj v w₁ ∧ H.Adj v w₂ := by
  obtain ⟨hcard, hconn⟩ := hH
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({v} : Finset V)) (t := univ) (by rw [card_singleton, card_univ]; omega)
  have h0 := hconn ∅ (by simp)
  have hv0 : v ∈ ((↑(∅ : Finset V) : Set V)ᶜ) := by simp
  have hu0 : u ∈ ((↑(∅ : Finset V) : Set V)ᶜ) := by simp
  have hne0 : (⟨v, hv0⟩ : ↥((↑(∅ : Finset V) : Set V)ᶜ)) ≠ ⟨u, hu0⟩ := by
    intro h
    apply hu
    rw [mem_singleton]
    exact (congrArg Subtype.val h).symm
  obtain ⟨⟨w₁, hw₁m⟩, hw₁⟩ := exists_adj_of_reachable hne0 (h0.preconnected _ _)
  have hw₁' : H.Adj v w₁ := hw₁
  have h1 := hconn {w₁} (by simp)
  obtain ⟨u', -, hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({v, w₁} : Finset V)) (t := univ)
    (by
      have := Finset.card_insert_le v ({w₁} : Finset V)
      rw [card_singleton] at this
      rw [card_univ]; omega)
  have hv1 : v ∈ ((↑({w₁} : Finset V) : Set V)ᶜ) := by
    simp only [coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact hw₁'.ne
  have hu1 : u' ∈ ((↑({w₁} : Finset V) : Set V)ᶜ) := by
    simp only [coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    apply hu'
    simp [h]
  have hne1 : (⟨v, hv1⟩ : ↥((↑({w₁} : Finset V) : Set V)ᶜ)) ≠ ⟨u', hu1⟩ := by
    intro h
    apply hu'
    have : v = u' := congrArg Subtype.val h
    simp [this]
  obtain ⟨⟨w₂, hw₂m⟩, hw₂⟩ := exists_adj_of_reachable hne1 (h1.preconnected _ _)
  have hw₂' : H.Adj v w₂ := hw₂
  have hw₂ne : w₂ ≠ w₁ := by
    simpa only [coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] using hw₂m
  exact ⟨w₁, w₂, fun h => hw₂ne h.symm, hw₁', hw₂'⟩

abbrev VV := Fin 3 ⊕ Fin 7

abbrev K37 : SimpleGraph VV := completeBipartiteGraph (Fin 3) (Fin 7)

lemma k37_conn : IsKConnected 3 K37 := by
  refine ⟨by simp, fun X hX => ?_⟩
  have hA : ∃ a : Fin 3, Sum.inl a ∉ X := by
    by_contra h
    push_neg at h
    have hsub : (univ.map Function.Embedding.inl : Finset VV) ⊆ X := by
      intro x hx
      rw [mem_map] at hx
      obtain ⟨a, -, rfl⟩ := hx
      exact h a
    have := card_le_card hsub
    rw [card_map, card_univ, Fintype.card_fin] at this
    omega
  have hB : ∃ b : Fin 7, Sum.inr b ∉ X := by
    by_contra h
    push_neg at h
    have hsub : (univ.map Function.Embedding.inr : Finset VV) ⊆ X := by
      intro x hx
      rw [mem_map] at hx
      obtain ⟨b, -, rfl⟩ := hx
      exact h b
    have := card_le_card hsub
    rw [card_map, card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨a0, ha0⟩ := hA
  obtain ⟨b0, hb0⟩ := hB
  rw [connected_iff_exists_forall_reachable]
  have ma0 : (Sum.inl a0 : VV) ∈ ((X : Set VV)ᶜ) := by simpa using ha0
  have mb0 : (Sum.inr b0 : VV) ∈ ((X : Set VV)ᶜ) := by simpa using hb0
  refine ⟨⟨Sum.inl a0, ma0⟩, ?_⟩
  rintro ⟨w, hw⟩
  cases w with
  | inl a =>
    have h1 : (K37.induce ((X : Set VV)ᶜ)).Adj ⟨Sum.inl a0, ma0⟩ ⟨Sum.inr b0, mb0⟩ := by
      simp [completeBipartiteGraph]
    have h2 : (K37.induce ((X : Set VV)ᶜ)).Adj ⟨Sum.inr b0, mb0⟩ ⟨Sum.inl a, hw⟩ := by
      simp [completeBipartiteGraph]
    exact h1.reachable.trans h2.reachable
  | inr b =>
    have h1 : (K37.induce ((X : Set VV)ᶜ)).Adj ⟨Sum.inl a0, ma0⟩ ⟨Sum.inr b, hw⟩ := by
      simp [completeBipartiteGraph]
    exact h1.reachable

section counting

variable {H : SimpleGraph VV} (ρ : RotationSystem H)

lemma not_adj_ll (hH : H ≤ K37) (a a' : Fin 3) : ¬ H.Adj (Sum.inl a) (Sum.inl a') := by
  intro h
  have := hH h
  simp [completeBipartiteGraph] at this

lemma not_adj_rr (hH : H ≤ K37) (b b' : Fin 7) : ¬ H.Adj (Sum.inr b) (Sum.inr b') := by
  intro h
  have := hH h
  simp [completeBipartiteGraph] at this

lemma snd_of_fst_inl (hH : H ≤ K37) (d : H.Dart) (a : Fin 3) (h : d.fst = Sum.inl a) :
    ∃ b, d.snd = Sum.inr b := by
  rcases hs : d.snd with a' | b
  · exfalso
    have := d.adj
    rw [h, hs] at this
    exact not_adj_ll hH a a' this
  · exact ⟨b, rfl⟩

lemma snd_of_fst_inr (hH : H ≤ K37) (d : H.Dart) (b : Fin 7) (h : d.fst = Sum.inr b) :
    ∃ a, d.snd = Sum.inl a := by
  rcases hs : d.snd with a | b'
  · exact ⟨a, rfl⟩
  · exfalso
    have := d.adj
    rw [h, hs] at this
    exact not_adj_rr hH b b' this

lemma facePerm_apply (d : H.Dart) : ρ.facePerm d = ρ.rot d.symm := rfl

lemma facePerm_fst (d : H.Dart) : (ρ.facePerm d).fst = d.snd := by
  rw [facePerm_apply, ρ.fst_rot]
  rfl

lemma rot_ne {x w₁ w₂ : VV} (hne : w₁ ≠ w₂) (h₁ : H.Adj x w₁) (h₂ : H.Adj x w₂)
    (d : H.Dart) (hd : d.fst = x) : ρ.rot d ≠ d := by
  intro hfix
  obtain ⟨i, hi⟩ := ρ.sameCycle d ⟨(x, w₁), h₁⟩ hd
  obtain ⟨j, hj⟩ := ρ.sameCycle d ⟨(x, w₂), h₂⟩ hd
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hi hj
  have := congrArg (fun e : H.Dart => e.snd) (hi.symm.trans hj)
  exact hne this

/-- The face containing a dart. -/
noncomputable def faceOf (d : H.Dart) : Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm) :=
  Quotient.mk _ d

/-- The darts of a face. -/
noncomputable def O (ω : Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)) : Finset H.Dart :=
  univ.filter fun d => faceOf ρ d = ω

/-- The vertices of the side `Fin 3` on a face. -/
noncomputable def A (ω : Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)) : Finset (Fin 3) :=
  univ.filter fun a => ∃ d ∈ O ρ ω, d.fst = Sum.inl a

/-- The vertices of the side `Fin 7` on a face. -/
noncomputable def B (ω : Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)) : Finset (Fin 7) :=
  univ.filter fun b => ∃ d ∈ O ρ ω, d.fst = Sum.inr b

/-- The non-edges of `H` between the two sides covered by a face. -/
noncomputable def N (ω : Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)) :
    Finset (Σ _ : Fin 7, Fin 3) :=
  (B ρ ω).sigma fun b => (A ρ ω).filter fun a => ¬ H.Adj (Sum.inl a) (Sum.inr b)

lemma faceOf_facePerm (d : H.Dart) : faceOf ρ (ρ.facePerm d) = faceOf ρ d := by
  apply Quotient.sound
  show ρ.facePerm.SameCycle (ρ.facePerm d) d
  exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)

lemma faceOf_facePerm_symm (d : H.Dart) : faceOf ρ (ρ.facePerm.symm d) = faceOf ρ d := by
  have := faceOf_facePerm ρ (ρ.facePerm.symm d)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

lemma mem_O {ω} {d : H.Dart} : d ∈ O ρ ω ↔ faceOf ρ d = ω := by
  simp [O]

lemma key (hH : H ≤ K37) (hdeg : ∀ v, ∃ w₁ w₂, w₁ ≠ w₂ ∧ H.Adj v w₁ ∧ H.Adj v w₂)
    (ω : Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)) (b : Fin 7) (hb : b ∈ B ρ ω) :
    2 ≤ #((A ρ ω).filter fun a => H.Adj (Sum.inl a) (Sum.inr b)) := by
  simp only [B, mem_filter, mem_univ, true_and] at hb
  obtain ⟨d, hdO, hdf⟩ := hb
  set d0 := ρ.facePerm.symm d with hd0
  have hd0O : d0 ∈ O ρ ω := by
    rw [mem_O] at hdO ⊢
    rw [hd0, faceOf_facePerm_symm]
    exact hdO
  have hφd0 : ρ.facePerm d0 = d := by rw [hd0, Equiv.apply_symm_apply]
  have hd0snd : d0.snd = Sum.inr b := by
    rw [← facePerm_fst ρ d0, hφd0, hdf]
  rcases hs0 : d0.fst with a0 | b'
  swap
  · exfalso
    have := d0.adj
    rw [hs0, hd0snd] at this
    exact not_adj_rr hH _ _ this
  obtain ⟨a1, ha1⟩ := snd_of_fst_inr hH d b hdf
  have hd1O : ρ.facePerm d ∈ O ρ ω := by
    rw [mem_O] at hdO ⊢
    rw [faceOf_facePerm]
    exact hdO
  have hd1f : (ρ.facePerm d).fst = Sum.inl a1 := by rw [facePerm_fst, ha1]
  have hadj0 : H.Adj (Sum.inl a0) (Sum.inr b) := by
    have := d0.adj
    rw [hs0, hd0snd] at this
    exact this
  have hadj1 : H.Adj (Sum.inl a1) (Sum.inr b) := by
    have := d.adj
    rw [hdf, ha1] at this
    exact this.symm
  have hne : a0 ≠ a1 := by
    intro h
    subst h
    have heq : d0.symm = d := by
      ext
      · show d0.snd = d.fst
        rw [hd0snd, hdf]
      · show d0.fst = d.snd
        rw [hs0, ha1]
    have hrot : ρ.rot d = d := by
      have := hφd0
      rw [facePerm_apply, heq] at this
      exact this
    obtain ⟨w₁, w₂, hw, h₁, h₂⟩ := hdeg (Sum.inr b)
    exact rot_ne ρ hw h₁ h₂ d hdf hrot
  have hsub : ({a0, a1} : Finset (Fin 3)) ⊆
      (A ρ ω).filter fun a => H.Adj (Sum.inl a) (Sum.inr b) := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rw [mem_filter]
    rcases hx with rfl | rfl
    · refine ⟨?_, hadj0⟩
      simp only [A, mem_filter, mem_univ, true_and]
      exact ⟨d0, hd0O, hs0⟩
    · refine ⟨?_, hadj1⟩
      simp only [A, mem_filter, mem_univ, true_and]
      exact ⟨ρ.facePerm d, hd1O, hd1f⟩
  have := card_le_card hsub
  rwa [card_pair hne] at this

lemma face_bound (hH : H ≤ K37) (hdeg : ∀ v, ∃ w₁ w₂, w₁ ≠ w₂ ∧ H.Adj v w₁ ∧ H.Adj v w₂)
    (ω : Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)) :
    2 * #(N ρ ω) + 12 ≤ 3 * #(O ρ ω) := by
  set P := (O ρ ω).filter fun d => (d.fst).isLeft = true with hP
  set R := (O ρ ω).filter fun d => ¬ (d.fst).isLeft = true with hR
  have hPR : #P + #R = #(O ρ ω) := card_filter_add_card_filter_not _
  have hPleR : #P ≤ #R := by
    refine card_le_card_of_injOn ρ.facePerm ?_ (ρ.facePerm.injective.injOn)
    intro d hd
    simp only [hP, hR, coe_filter, Set.mem_setOf_eq, mem_O] at hd ⊢
    obtain ⟨hdO, hl⟩ := hd
    refine ⟨by rw [faceOf_facePerm]; exact hdO, ?_⟩
    rcases hf : d.fst with a | b
    · obtain ⟨b, hb⟩ := snd_of_fst_inl hH d a hf
      rw [facePerm_fst, hb]
      simp
    · rw [hf] at hl
      simp at hl
  have hRleP : #R ≤ #P := by
    refine card_le_card_of_injOn ρ.facePerm ?_ (ρ.facePerm.injective.injOn)
    intro d hd
    simp only [hP, hR, coe_filter, Set.mem_setOf_eq, mem_O] at hd ⊢
    obtain ⟨hdO, hl⟩ := hd
    refine ⟨by rw [faceOf_facePerm]; exact hdO, ?_⟩
    rcases hf : d.fst with a | b
    · rw [hf] at hl
      simp at hl
    · obtain ⟨a, ha⟩ := snd_of_fst_inr hH d b hf
      rw [facePerm_fst, ha]
      simp
  have hAle : #(A ρ ω) ≤ #P := by
    have hsub : A ρ ω ⊆ P.image (fun d => Sum.elim id (fun _ => (0 : Fin 3)) d.fst) := by
      intro a ha
      simp only [A, mem_filter, mem_univ, true_and] at ha
      obtain ⟨d, hdO, hdf⟩ := ha
      rw [mem_image]
      refine ⟨d, ?_, ?_⟩
      · rw [hP, mem_filter, hdf]
        exact ⟨hdO, rfl⟩
      · rw [hdf]
        rfl
    exact (card_le_card hsub).trans card_image_le
  have hBle : #(B ρ ω) ≤ #R := by
    have hsub : B ρ ω ⊆ R.image (fun d => Sum.elim (fun _ => (0 : Fin 7)) id d.fst) := by
      intro b hb
      simp only [B, mem_filter, mem_univ, true_and] at hb
      obtain ⟨d, hdO, hdf⟩ := hb
      rw [mem_image]
      refine ⟨d, ?_, ?_⟩
      · rw [hR, mem_filter, hdf]
        exact ⟨hdO, by simp⟩
      · rw [hdf]
        rfl
    exact (card_le_card hsub).trans card_image_le
  have hA3 : #(A ρ ω) ≤ 3 := by
    have := card_le_univ (A ρ ω)
    rwa [Fintype.card_fin] at this
  have hBne : ∃ b, b ∈ B ρ ω := by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep ω
    have hdO : d ∈ O ρ (Quotient.mk _ d) := by rw [mem_O]; rfl
    rcases hf : d.fst with a | b
    · obtain ⟨b, hb⟩ := snd_of_fst_inl hH d a hf
      refine ⟨b, ?_⟩
      simp only [B, mem_filter, mem_univ, true_and]
      refine ⟨ρ.facePerm d, ?_, by rw [facePerm_fst, hb]⟩
      rw [mem_O, faceOf_facePerm]
      rfl
    · exact ⟨b, by simp only [B, mem_filter, mem_univ, true_and]; exact ⟨d, hdO, hf⟩⟩
  obtain ⟨b1, hb1⟩ := hBne
  have hA2 : 2 ≤ #(A ρ ω) := (key ρ hH hdeg ω b1 hb1).trans (card_filter_le _ _)
  have hB1 : 1 ≤ #(B ρ ω) := card_pos.mpr ⟨b1, hb1⟩
  have hN : #(N ρ ω) + #(B ρ ω) * 2 ≤ #(B ρ ω) * #(A ρ ω) := by
    have hsum : ∑ b ∈ B ρ ω, (#((A ρ ω).filter fun a => ¬ H.Adj (Sum.inl a) (Sum.inr b)) + 2)
        ≤ ∑ b ∈ B ρ ω, #(A ρ ω) := by
      apply sum_le_sum
      intro b hb
      have h1 := key ρ hH hdeg ω b hb
      have h2 := card_filter_add_card_filter_not (s := A ρ ω)
        (fun a => H.Adj (Sum.inl a) (Sum.inr b))
      omega
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hsum
    rw [N, card_sigma]
    exact hsum
  have hO : #(O ρ ω) = #P + #R := hPR.symm
  rw [hO]
  obtain h | h : #(A ρ ω) = 2 ∨ #(A ρ ω) = 3 := by omega
  · rw [h] at hN
    omega
  · rw [h] at hN
    omega

lemma degree_inr (hH : H ≤ K37) (b : Fin 7) :
    H.degree (Sum.inr b) = #(univ.filter fun a : Fin 3 => H.Adj (Sum.inl a) (Sum.inr b)) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have : (univ.filter (H.Adj (Sum.inr b)) : Finset VV) =
      (univ.filter fun a : Fin 3 => H.Adj (Sum.inl a) (Sum.inr b)).map Function.Embedding.inl := by
    ext w
    rcases w with a | b'
    · simp [H.adj_comm]
    · simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.inl_apply,
        reduceCtorEq, and_false, exists_false, iff_false]
      exact not_adj_rr hH b b'
  rw [this, card_map]

lemma degree_inl (hH : H ≤ K37) (a : Fin 3) :
    H.degree (Sum.inl a) = #(univ.filter fun b : Fin 7 => H.Adj (Sum.inl a) (Sum.inr b)) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have : (univ.filter (H.Adj (Sum.inl a)) : Finset VV) =
      (univ.filter fun b : Fin 7 => H.Adj (Sum.inl a) (Sum.inr b)).map Function.Embedding.inr := by
    ext w
    rcases w with a' | b
    · simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.inr_apply,
        reduceCtorEq, and_false, exists_false, iff_false]
      exact not_adj_ll hH a a'
    · simp
  rw [this, card_map]

lemma main_count (hH : H ≤ K37) (hdeg : ∀ v, ∃ w₁ w₂, w₁ ≠ w₂ ∧ H.Adj v w₁ ∧ H.Adj v w₂)
    (hpl : ρ.IsPlanar)
    (hcof : ∀ a b, ¬ H.Adj (Sum.inl a) (Sum.inr b) → ρ.Cofacial (Sum.inl a) (Sum.inr b)) :
    False := by
  -- the number of edges of `H`
  set t := ∑ b : Fin 7, #(univ.filter fun a : Fin 3 => H.Adj (Sum.inl a) (Sum.inr b)) with ht
  have hsumA : ∑ a : Fin 3, #(univ.filter fun b : Fin 7 => H.Adj (Sum.inl a) (Sum.inr b)) = t := by
    rw [ht]
    simp only [card_filter]
    exact sum_comm
  have hdeg_sum : ∑ v, H.degree v = 2 * t := by
    rw [Fintype.sum_sum_type]
    simp only [degree_inl hH, degree_inr hH]
    rw [hsumA]
    ring
  have hdart : Fintype.card H.Dart = 2 * t := by
    rw [dart_card_eq_sum_degrees, hdeg_sum]
  have hedge : Nat.card H.edgeSet = t := by
    have := sum_degrees_eq_twice_card_edges H
    rw [hdeg_sum, edgeFinset_card] at this
    rw [Nat.card_eq_fintype_card]
    omega
  have ht14 : 14 ≤ t := by
    have : ∑ b : Fin 7, 2 ≤ t := by
      rw [ht]
      apply sum_le_sum
      intro b _
      rw [← degree_inr hH]
      obtain ⟨w₁, w₂, hw, h₁, h₂⟩ := hdeg (Sum.inr b)
      rw [← card_neighborFinset_eq_degree]
      have hsub : ({w₁, w₂} : Finset VV) ⊆ H.neighborFinset (Sum.inr b) := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact h₁
        · exact h₂
      have := card_le_card hsub
      rwa [card_pair hw] at this
    simpa using this
  -- the non-edges of `H` between the two sides
  set S : Finset (Σ _ : Fin 7, Fin 3) :=
    univ.sigma fun b => univ.filter fun a => ¬ H.Adj (Sum.inl a) (Sum.inr b) with hS
  have hSt : #S + t = 21 := by
    rw [hS, card_sigma, ht, ← sum_add_distrib]
    have : ∀ b : Fin 7, #(univ.filter fun a : Fin 3 => ¬ H.Adj (Sum.inl a) (Sum.inr b)) +
        #(univ.filter fun a : Fin 3 => H.Adj (Sum.inl a) (Sum.inr b)) = 3 := by
      intro b
      rw [add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hcover : S ⊆ univ.biUnion (N ρ) := by
    rintro ⟨b, a⟩ hp
    simp only [hS, mem_sigma, mem_univ, mem_filter, true_and] at hp
    obtain ⟨d, d', hdf, hd'f, hsc⟩ := hcof a b hp
    rw [mem_biUnion]
    refine ⟨faceOf ρ d, mem_univ _, ?_⟩
    have hdO : d ∈ O ρ (faceOf ρ d) := by rw [mem_O]
    have hd'O : d' ∈ O ρ (faceOf ρ d) := by
      rw [mem_O]
      exact Quotient.sound hsc.symm
    simp only [N, mem_sigma, mem_filter, A, B, mem_univ, true_and]
    exact ⟨⟨d', hd'O, hd'f⟩, ⟨d, hdO, hdf⟩, hp⟩
  have hScard : #S ≤ ∑ ω, #(N ρ ω) := (card_le_card hcover).trans card_biUnion_le
  have hfib : Fintype.card H.Dart = ∑ ω, #(O ρ ω) := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (fun d _ => mem_univ (faceOf ρ d))
  have hfaces : ∑ ω, (2 * #(N ρ ω) + 12) ≤ ∑ ω, 3 * #(O ρ ω) :=
    sum_le_sum fun ω _ => face_bound ρ hH hdeg ω
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, smul_eq_mul, ← hfib,
    hdart] at hfaces
  have hpl' : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)) + 10 = t + 2 := by
    have := hpl
    unfold RotationSystem.IsPlanar RotationSystem.numFaces at this
    rw [Nat.card_eq_fintype_card, hedge] at this
    simpa using this
  omega

end counting

lemma not_lnp : ¬ LocallyNonplanar K37 := by
  rintro ⟨H, hH, h2, ρ, hpl, hcof⟩
  exact main_count ρ hH (two_nbrs h2) hpl
    (fun a b hn => hcof _ _ (by simp [completeBipartiteGraph]) hn)

end OMA.S_mo_322075.Aux

theorem OMA.solution : type_of% @OMA.S_mo_322075.main :=
  ⟨Fin 3 ⊕ Fin 7, inferInstance, completeBipartiteGraph (Fin 3) (Fin 7),
    OMA.S_mo_322075.Aux.k37_conn, OMA.S_mo_322075.Aux.not_lnp⟩
