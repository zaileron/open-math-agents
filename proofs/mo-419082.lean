import OMAStatements.S_mo_419082

namespace OMA.S_mo_419082.Aux

/-- A polynomial in `M₀` commutes with every power of `M₀`. -/
lemma comm_poly {R : Type*} [CommRing R] {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) R)
    (c : Fin n → R) (k : ℕ) :
    (∑ i : Fin n, c i • M₀ ^ (i : ℕ)) * M₀ ^ k = M₀ ^ k * (∑ i : Fin n, c i • M₀ ^ (i : ℕ)) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_mul_assoc, mul_smul_comm, (Commute.pow_pow_self M₀ (i : ℕ) k).eq]

/-- Cayley-Hamilton: every power of `M₀` is a combination of `M₀ ^ 0, …, M₀ ^ (n - 1)`. -/
lemma exists_coeffs {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n)
    (M₀ : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    ∃ c : Fin n → R, M₀ ^ k = ∑ i : Fin n, c i • M₀ ^ (i : ℕ) := by
  refine ⟨fun i => (Polynomial.X ^ k %ₘ M₀.charpoly).coeff (i : ℕ), ?_⟩
  have hne : M₀.charpoly ≠ 1 := by
    intro h
    have h2 := Matrix.charpoly_natDegree_eq_dim M₀
    rw [h] at h2
    simp at h2
    omega
  have hdeg : (Polynomial.X ^ k %ₘ M₀.charpoly).natDegree < n := by
    have h1 := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) (Matrix.charpoly_monic M₀) hne
    simpa [Matrix.charpoly_natDegree_eq_dim] using h1
  rw [Matrix.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' hdeg,
    ← Fin.sum_univ_eq_sum_range (fun i => (Polynomial.X ^ k %ₘ M₀.charpoly).coeff i • M₀ ^ i) n]

end OMA.S_mo_419082.Aux

open OMA.S_mo_419082.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_419082.main := by
  intro p hp n hn M₀ _ NA NB _ _ XA XB hXA hXB MA MB PA PB SA SB hMA hMB hPA hPB hSA hSB
  have : Fact p.Prime := ⟨hp⟩
  subst hMA hMB hPA hPB hSA hSB
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_coeffs hn M₀ NB
    refine ⟨c, XB⁻¹, ?_, ?_⟩
    · rw [← hc, mul_assoc, Matrix.mul_nonsing_inv _ hXB, mul_one]
    · rw [← hc]
  · intro c Z h1 h2
    have h3 : (∑ i : Fin n, c i • M₀ ^ (i : ℕ)) * M₀ ^ NA = M₀ ^ NB * M₀ ^ NA := by
      rw [← mul_assoc, ← mul_assoc] at h2
      have h4 := congrArg (fun W => W * XA⁻¹) h2
      simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hXA] using h4
    calc M₀ ^ NA * (M₀ ^ NB * XB) * Z = M₀ ^ NA * (M₀ ^ NB * XB * Z) := by rw [mul_assoc]
      _ = M₀ ^ NA * (∑ i : Fin n, c i • M₀ ^ (i : ℕ)) := by rw [h1]
      _ = (∑ i : Fin n, c i • M₀ ^ (i : ℕ)) * M₀ ^ NA := (comm_poly M₀ c NA).symm
      _ = M₀ ^ NB * M₀ ^ NA := h3
      _ = M₀ ^ NA * M₀ ^ NB := (Commute.pow_pow_self M₀ NB NA).eq
