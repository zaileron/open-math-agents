import OMAStatements.S_mo_262555

namespace OMA.S_mo_262555.Aux

/-! Integer data of the realization. `T n` is the homogeneous coordinate vector of the point of
GQ(2,4) whose vector in `𝔽₂⁶` has binary code `n` (bit `i` is coordinate `i`); the codes that are
not points of the quadric get the filler `(0, 0, 1)`. The 27 vectors are `A_i`, `A_i - H` and
`H - A_i - A_j` for six vectors `A_i` with `H = (A_1 + ... + A_6) / 3`, transported from the
double-six labelling to the quadric model. -/

def tab : List (List ℤ) :=
  [[0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [-1, 1, 3], [0, 0, 1], [0, 0, 1], [0, 0, 1],
   [-5, 4, 3], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 2, -1], [-4, 3, 4], [-2, -4, 7],
   [3, -2, -6], [0, 0, 1], [0, 0, 1], [0, 0, 1], [-2, 1, 3], [0, 0, 1], [0, 0, 1], [0, 0, 1],
   [2, -2, 3], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [-3, 0, 7], [1, -1, 2], [-1, 6, -1],
   [3, -1, -2], [0, 0, 1], [0, 0, 1], [0, 0, 1], [-2, 0, -1], [0, 0, 1], [0, 0, 1], [0, 0, 1],
   [2, -3, -1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [-3, -1, 3], [1, -2, -2], [-1, 5, -5],
   [0, 0, 1], [0, -4, 3], [4, -5, -2], [2, 2, -5], [0, 0, 1], [1, 3, -6], [-3, 4, -1], [-1, -3, 2],
   [0, 0, 1], [5, 0, -6], [1, 1, -1], [3, -6, 2], [0, 2, -2], [0, 0, 1], [0, 0, 1], [0, 0, 1]]

def T (n : Fin 64) : Fin 3 → ℤ := fun i => (tab.getD n.val [0, 0, 1]).getD i.val 0

def cr (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def dt (a b : Fin 3 → ℤ) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def nz (v : Fin 3 → ℤ) : Fin 3 → ℤ := if v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 then ![0, 0, 1] else v

def dec (n : Fin 64) : Fin 6 → ZMod 2 := finFunctionFinEquiv.symm n

def code (x : Fin 6 → ZMod 2) : Fin 64 := finFunctionFinEquiv (m := 2) (n := 6) x

/-! Ten of the points (by code), and for each cubic monomial `x^a y^b z^(3-a-b)` (row `4a+b`)
integer weights `w` on them with `∑ w_k m'(pts k) = D δ(m, m')` for every cubic monomial `m'`. -/

def wl : List (List ℤ) :=
  [[38, -261, -65, 351, 12, -9, -27, -45, -234, -102],
   [38, 723, -65, 351, 12, -9, 219, -45, -234, 882],
   [494, 27603, -845, 4563, 156, -117, 6291, -585, -3042, 20814],
   [38, 4167, -65, 351, 12, -9, 711, -45, -234, 2112],
   [-638, 35145, -4735, 29997, 420, -315, 10125, -1575, -8190, 40710],
   [-494, 32175, -10225, 41931, 1320, -6525, 13635, -10485, -58950, 44130],
   [154, 2205, -7255, 23679, 1680, -6795, 12825, -22905, -88110, 30000],
   [],
   [-1082, 4635, -1645, 8883, -1740, -9765, 3915, -4545, -32490, 14790],
   [-1618, 15075, -8885, 30267, -2220, -9405, 4995, -2745, 21150, 7800],
   [],
   [],
   [134, -3717, 703, -4239, 120, -1197, -1377, 657, 4302, -5448],
   [],
   [],
   []]

def dl : List ℤ :=
  [2214, 984, 17712, 5904, 44280, 44280, 88560, 1, 88560, 88560, 1, 1, 17712, 1, 1, 1]

def pts : Fin 10 → Fin 64 := ![4, 13, 24, 30, 32, 36, 49, 55, 58, 60]

def wt (a b : ℕ) (k : Fin 10) : ℤ := (wl.getD (4 * a + b) []).getD k.val 0

def dv (a b : ℕ) : ℤ := dl.getD (4 * a + b) 1

lemma code_dec (n : Fin 64) : code (dec n) = n := Equiv.apply_symm_apply _ _

lemma dec_surj (x : Fin 6 → ZMod 2) : ∃ n, dec n = x := ⟨code x, Equiv.symm_apply_apply _ _⟩

/-! Finite checks, by evaluation in the kernel. -/

lemma T_ne : ∀ n : Fin 64, T n ≠ 0 := by decide +kernel

lemma keyN : ∀ b c : Fin 64, dec b ≠ 0 → dec c ≠ 0 → dec b ≠ dec c → Q (dec b) = 0 →
    Q (dec c) = 0 → Q (dec b + dec c) = 0 → ∀ a : Fin 64, dec a ≠ 0 → Q (dec a) = 0 →
    (dt (T a) (nz (cr (T b) (T c))) = 0 ↔
      (dec a = dec b ∨ dec a = dec c ∨ dec a = dec b + dec c)) := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
lemma injN : ∀ a b : Fin 64, dec a ≠ 0 → Q (dec a) = 0 → dec b ≠ 0 → Q (dec b) = 0 →
    cr (T a) (T b) = 0 → dec a = dec b := by
  decide +kernel

lemma addN : ∀ b c : Fin 64, dec b ≠ dec c → dec b + dec c ≠ 0 := by decide +kernel

lemma affN : ∀ a : Fin 64, dec a ≠ 0 → Q (dec a) = 0 → T a 2 ≠ 0 := by decide +kernel

lemma affLN : ∀ b c : Fin 64, dec b ≠ 0 → dec c ≠ 0 → dec b ≠ dec c → Q (dec b) = 0 →
    Q (dec c) = 0 → Q (dec b + dec c) = 0 →
    ¬ (nz (cr (T b) (T c)) 0 = 0 ∧ nz (cr (T b) (T c)) 1 = 0) := by
  decide +kernel

lemma ptsN : ∀ k : Fin 10, dec (pts k) ≠ 0 ∧ Q (dec (pts k)) = 0 := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
lemma wkey : ∀ a, a < 4 → ∀ b, b < 4 → a + b ≤ 3 → ∀ a', a' < 4 → ∀ b', b' < 4 → a' + b' ≤ 3 →
    ∑ k : Fin 10, wt a b k * (T (pts k) 0 ^ a' * T (pts k) 1 ^ b' * T (pts k) 2 ^ (3 - a' - b')) =
      if a' = a ∧ b' = b then dv a b else 0 := by
  decide +kernel

lemma dv_ne : ∀ a, a < 4 → ∀ b, b < 4 → dv a b ≠ 0 := by decide +kernel

/-! The realization. -/

noncomputable def vR (n : Fin 64) : Fin 3 → ℝ := fun i => (T n i : ℝ)

lemma vR_ne (n : Fin 64) : vR n ≠ 0 := by
  intro h
  apply T_ne n
  funext i
  have := congrFun h i
  simpa [vR] using this

lemma nz_ne (v : Fin 3 → ℤ) : nz v ≠ 0 := by
  unfold nz
  split_ifs with h
  · intro h'
    have := congrFun h' 2
    simp at this
  · intro h'
    apply h
    simp [h']

def lineInt (x y : Fin 6 → ZMod 2) : Fin 3 → ℤ := nz (cr (T (code x)) (T (code y)))

noncomputable def lx (l : GQLine) : Fin 6 → ZMod 2 := Classical.choose l.2

noncomputable def ly (l : GQLine) : Fin 6 → ZMod 2 := Classical.choose (Classical.choose_spec l.2)

lemma lspec (l : GQLine) : lx l ≠ 0 ∧ ly l ≠ 0 ∧ lx l ≠ ly l ∧ Q (lx l) = 0 ∧ Q (ly l) = 0 ∧
    Q (lx l + ly l) = 0 ∧ l.1 = {lx l, ly l, lx l + ly l} :=
  Classical.choose_spec (Classical.choose_spec l.2)

noncomputable def lR (l : GQLine) : Fin 3 → ℝ := fun i => (lineInt (lx l) (ly l) i : ℝ)

lemma lR_ne (l : GQLine) : lR l ≠ 0 := by
  intro h
  apply nz_ne (cr (T (code (lx l))) (T (code (ly l))))
  funext i
  have := congrFun h i
  simpa [lR, lineInt] using this

noncomputable def Pm (p : GQPoint) : RP2 := Projectivization.mk ℝ (vR (code p.1)) (vR_ne _)

noncomputable def Lm (l : GQLine) : RP2 := Projectivization.mk ℝ (lR l) (lR_ne l)

lemma dot_cast (a b : Fin 3 → ℤ) :
    (fun i => (a i : ℝ)) ⬝ᵥ (fun i => (b i : ℝ)) = (dt a b : ℝ) := by
  simp [dotProduct, Fin.sum_univ_three, dt]

lemma inc_gen (p x y : Fin 6 → ZMod 2) (hp : p ≠ 0) (hQp : Q p = 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) (hQx : Q x = 0) (hQy : Q y = 0) (hQxy : Q (x + y) = 0) :
    dt (T (code p)) (lineInt x y) = 0 ↔ (p = x ∨ p = y ∨ p = x + y) := by
  obtain ⟨a, rfl⟩ := dec_surj p
  obtain ⟨b, rfl⟩ := dec_surj x
  obtain ⟨c, rfl⟩ := dec_surj y
  rw [lineInt, code_dec, code_dec, code_dec]
  exact keyN b c hx hy hxy hQx hQy hQxy a hp hQp

lemma inc (p : GQPoint) (l : GQLine) : (Pm p).orthogonal (Lm l) ↔ p.1 ∈ l.1 := by
  obtain ⟨hx, hy, hxy, hQx, hQy, hQxy, hs⟩ := lspec l
  rw [Pm, Lm, Projectivization.orthogonal_mk]
  change (fun i => (T (code p.1) i : ℝ)) ⬝ᵥ (fun i => (lineInt (lx l) (ly l) i : ℝ)) = 0 ↔ _
  rw [dot_cast, Int.cast_eq_zero, hs, inc_gen p.1 _ _ p.2.1 p.2.2 hx hy hxy hQx hQy hQxy]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

lemma cr_zero (n m : Fin 64) (t : ℝ) (ht : t • vR m = vR n) : cr (T n) (T m) = 0 := by
  have key : ∀ i j, T n i * T m j = T n j * T m i := by
    intro i j
    have hi := congrFun ht i
    have hj := congrFun ht j
    simp only [vR, Pi.smul_apply, smul_eq_mul] at hi hj
    have : ((T n i * T m j : ℤ) : ℝ) = ((T n j * T m i : ℤ) : ℝ) := by
      push_cast
      rw [← hi, ← hj]
      ring
    exact_mod_cast this
  funext i
  fin_cases i <;> simp [cr] <;> linarith [key 1 2, key 2 0, key 0 1]

lemma inj_gen (x y : Fin 6 → ZMod 2) (hx : x ≠ 0) (hQx : Q x = 0) (hy : y ≠ 0) (hQy : Q y = 0)
    (h : cr (T (code x)) (T (code y)) = 0) : x = y := by
  obtain ⟨a, rfl⟩ := dec_surj x
  obtain ⟨b, rfl⟩ := dec_surj y
  rw [code_dec, code_dec] at h
  exact injN a b hx hQx hy hQy h

lemma Pm_inj : Function.Injective Pm := by
  intro p q h
  rw [Pm, Pm, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨t, ht⟩ := h
  exact Subtype.ext (inj_gen p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2 (cr_zero _ _ t ht))

lemma mem_pt (l : GQLine) (v : Fin 6 → ZMod 2) (hv : v ∈ l.1) : v ≠ 0 ∧ Q v = 0 := by
  obtain ⟨x, y, hx, hy, hxy, hQx, hQy, hQxy, hs⟩ := l.2
  rw [hs] at hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨hx, hQx⟩
  · exact ⟨hy, hQy⟩
  · refine ⟨?_, hQxy⟩
    obtain ⟨b, rfl⟩ := dec_surj x
    obtain ⟨c, rfl⟩ := dec_surj y
    exact addN b c hxy

lemma Lm_inj : Function.Injective Lm := by
  intro l1 l2 h
  apply Subtype.ext
  ext v
  constructor
  · intro hv
    have h1 := (inc ⟨v, mem_pt l1 v hv⟩ l1).2 hv
    rw [h] at h1
    exact (inc ⟨v, mem_pt l1 v hv⟩ l2).1 h1
  · intro hv
    have h1 := (inc ⟨v, mem_pt l2 v hv⟩ l2).2 hv
    rw [← h] at h1
    exact (inc ⟨v, mem_pt l2 v hv⟩ l1).1 h1

lemma Pm_aff (p : GQPoint) : ¬ (Pm p).orthogonal lineAtInfinity := by
  rw [Pm, lineAtInfinity, Projectivization.orthogonal_mk]
  obtain ⟨a, ha⟩ := dec_surj p.1
  have hp0 : dec a ≠ 0 := by rw [ha]; exact p.2.1
  have hpQ : Q (dec a) = 0 := by rw [ha]; exact p.2.2
  have h := affN a hp0 hpQ
  rw [← ha, code_dec]
  simpa [dotProduct, Fin.sum_univ_three, vR] using h

lemma affL_gen (x y : Fin 6 → ZMod 2) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) (hQx : Q x = 0) (hQy : Q y = 0) (hQxy : Q (x + y) = 0) :
    ¬ (lineInt x y 0 = 0 ∧ lineInt x y 1 = 0) := by
  obtain ⟨b, rfl⟩ := dec_surj x
  obtain ⟨c, rfl⟩ := dec_surj y
  rw [lineInt, code_dec, code_dec]
  exact affLN b c hx hy hxy hQx hQy hQxy

lemma Lm_aff (l : GQLine) : Lm l ≠ lineAtInfinity := by
  rw [Lm, lineAtInfinity, Ne, Projectivization.mk_eq_mk_iff']
  rintro ⟨t, ht⟩
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  simp [lR] at h0 h1
  obtain ⟨hx, hy, hxy, hQx, hQy, hQxy, -⟩ := lspec l
  exact affL_gen _ _ hx hy hxy hQx hQy hQxy ⟨by exact_mod_cast h0.symm, by exact_mod_cast h1.symm⟩

lemma euclid : IsEuclideanRealization Pm Lm :=
  ⟨⟨Pm_inj, Lm_inj, inc⟩, Pm_aff, Lm_aff⟩

/-! No cubic through the 27 points. -/

lemma deg3 (F : MvPolynomial (Fin 3) ℝ) (hF : F.IsHomogeneous 3) (d : Fin 3 →₀ ℕ)
    (hd : MvPolynomial.coeff d F ≠ 0) : d 0 + d 1 + d 2 = 3 := by
  by_contra h
  apply hd
  apply hF.coeff_eq_zero
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  exact h

lemma eval_smul3 (F : MvPolynomial (Fin 3) ℝ) (hF : F.IsHomogeneous 3) (u : ℝ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval (u • v) F = u ^ 3 * MvPolynomial.eval v F := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := deg3 F hF d (MvPolynomial.mem_support_iff.mp hd)
  have hu : u ^ 3 = u ^ d 0 * u ^ d 1 * u ^ d 2 := by rw [← pow_add, ← pow_add, hdeg]
  simp only [Fin.prod_univ_three, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hu]
  ring

lemma wsum (a b : ℕ) (ha : a < 4) (hb : b < 4) (hab : a + b ≤ 3) (e : Fin 3 →₀ ℕ)
    (he : e 0 + e 1 + e 2 = 3) :
    ∑ k : Fin 10, (wt a b k : ℝ) * ∏ i : Fin 3, vR (pts k) i ^ e i =
      if e 0 = a ∧ e 1 = b then (dv a b : ℝ) else 0 := by
  have h2 : e 2 = 3 - e 0 - e 1 := by omega
  have key := wkey a ha b hb hab (e 0) (by omega) (e 1) (by omega) (by omega)
  simp only [Fin.prod_univ_three, vR]
  rw [h2]
  have := congrArg (fun z : ℤ => (z : ℝ)) key
  push_cast at this
  exact this

lemma cubic_zero (F : MvPolynomial (Fin 3) ℝ) (hF : F.IsHomogeneous 3)
    (h : ∀ k : Fin 10, MvPolynomial.eval (vR (pts k)) F = 0) : F = 0 := by
  ext d
  rw [MvPolynomial.coeff_zero]
  by_contra hd
  have hdeg := deg3 F hF d hd
  have ha : d 0 < 4 := by omega
  have hb : d 1 < 4 := by omega
  have hab : d 0 + d 1 ≤ 3 := by omega
  have hsum : ∑ k : Fin 10, (wt (d 0) (d 1) k : ℝ) * MvPolynomial.eval (vR (pts k)) F =
      (dv (d 0) (d 1) : ℝ) * MvPolynomial.coeff d F := by
    simp_rw [MvPolynomial.eval_eq', Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ e ∈ F.support, ∑ k : Fin 10, (wt (d 0) (d 1) k : ℝ) *
        (MvPolynomial.coeff e F * ∏ i : Fin 3, vR (pts k) i ^ e i) =
        if e = d then MvPolynomial.coeff e F * (dv (d 0) (d 1) : ℝ) else 0 := by
      intro e he
      have he3 := deg3 F hF e (MvPolynomial.mem_support_iff.mp he)
      have hw := wsum (d 0) (d 1) ha hb hab e he3
      have hiff : (e 0 = d 0 ∧ e 1 = d 1) ↔ e = d := by
        constructor
        · rintro ⟨h0, h1⟩
          ext i
          fin_cases i
          · exact h0
          · exact h1
          · show e 2 = d 2
            omega
        · rintro rfl
          exact ⟨rfl, rfl⟩
      have hl : ∑ k : Fin 10, (wt (d 0) (d 1) k : ℝ) *
          (MvPolynomial.coeff e F * ∏ i : Fin 3, vR (pts k) i ^ e i) =
          MvPolynomial.coeff e F * ∑ k : Fin 10, (wt (d 0) (d 1) k : ℝ) *
            ∏ i : Fin 3, vR (pts k) i ^ e i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hl, hw]
      by_cases hed : e = d
      · subst hed
        simp
      · rw [if_neg hed, if_neg (fun h' => hed (hiff.mp h'))]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      if_pos (MvPolynomial.mem_support_iff.mpr hd)]
    ring
  have hzero : ∑ k : Fin 10, (wt (d 0) (d 1) k : ℝ) * MvPolynomial.eval (vR (pts k)) F = 0 := by
    simp [h]
  rw [hzero] at hsum
  have hdv : (dv (d 0) (d 1) : ℝ) ≠ 0 := by exact_mod_cast dv_ne (d 0) ha (d 1) hb
  exact hd ((mul_eq_zero.mp hsum.symm).resolve_left hdv)

lemma no_cubic : ¬ LieOnCubic Pm := by
  rintro ⟨F, hF0, hFh, hFv⟩
  apply hF0
  apply cubic_zero F hFh
  intro k
  have hk := ptsN k
  have h := hFv ⟨dec (pts k), hk⟩
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (vR (code (dec (pts k)))) (vR_ne _)
  have hP : (Pm ⟨dec (pts k), hk⟩).rep = (u : ℝ) • vR (code (dec (pts k))) := by
    rw [Pm, ← hu, Units.smul_def]
  rw [hP, eval_smul3 F hFh, code_dec] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 u.ne_zero)

end OMA.S_mo_262555.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262555.main) := fun h =>
  OMA.S_mo_262555.Aux.no_cubic (h.1 _ _ OMA.S_mo_262555.Aux.euclid)
