import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
# Flag-C Finite Discharging Proof (`OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H1_R1.H2`)

Proves the pure finite discharging inequality for `FlagC` (`3,3,3,4`) via the
183-transfer grouped certificate (`den = 2376`), `Packed` `16 × 16 × 16` missing-head
nonnegativity, and sequential kernel replay of all 5,014 touched groups.
-/


/-!
# M2 Packed: universal base-`2^w` lane arithmetic and no-carry sign verification

Provides arbitrary-width packed digit primitives (`digits`), linear packing and interleaving
lemmas, a universal 1D packed lane sign-check theorem (`lanePasses_sound` and
`foldl_deltaAcc_sound`), and the 3D 11-symbol rectangle/delta packed slice verifier
(`Slice11.passesG_sound`).
-/

namespace OMA.Reid.Four.Packed

/-! ## Core arbitrary-width packed digits -/

/-- Pack `n` digits `f 0, ..., f (n - 1)` in base `2^w`, least significant digit first. -/
def digits (n w : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldr (fun i acc => f i + (acc <<< w)) 0

/-- All-ones lane mask of `n` lanes of width `w`. -/
def ones (n w : Nat) : Nat :=
  digits n w (fun _ => 1)

theorem step (n w : Nat) (f : Nat → Nat) :
    digits (n + 1) w f = 2 ^ w * digits n w (fun i => f (i + 1)) + f 0 := by
  simp only [digits, List.range_succ_eq_map, List.foldr_cons, List.foldr_map,
    Nat.shiftLeft_eq, Nat.succ_eq_add_one]
  rw [Nat.add_comm, Nat.mul_comm]

theorem d_ext {n w : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    digits n w f = digits n w g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [step, step n w g,
      ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) (fun i hi => h (i + 1) (by omega)),
      h 0 (by omega)]

theorem d_add (n w : Nat) (f g : Nat → Nat) :
    digits n w (fun i => f i + g i) = digits n w f + digits n w g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [step, step n w f, step n w g, ih (fun i => f (i + 1)) (fun i => g (i + 1)), Nat.mul_add]
    omega

theorem d_mul (n w c : Nat) (f : Nat → Nat) :
    digits n w (fun i => c * f i) = c * digits n w f := by
  induction n generalizing f with
  | zero => exact (Nat.mul_zero c).symm
  | succ n ih =>
    rw [step, step n w f, ih (fun i => f (i + 1)), Nat.mul_add, Nat.mul_left_comm (2 ^ w) c]

theorem d_zero (n w : Nat) : digits n w (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step, ih, Nat.mul_zero]

theorem d_const (n w c : Nat) :
    digits n w (fun _ => c) = c * ones n w := by
  unfold ones
  rw [← d_mul]
  simp only [Nat.mul_one]

theorem ones_eq_div {n w : Nat} (hw : 1 ≤ w) :
    ones n w = ((1 <<< (w * n)) - 1) / ((1 <<< w) - 1) := by
  have hr : 1 < 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
    omega
  have h (k : Nat) : 2 ^ (w * k) = ones k w * (2 ^ w - 1) + 1 := by
    induction k with
    | zero => simp [ones, digits]
    | succ k ih =>
      rw [Nat.mul_succ, Nat.pow_add, ih]
      unfold ones
      rw [step]
      have hpos : 1 ≤ 2 ^ w := by omega
      calc
        (ones k w * (2 ^ w - 1) + 1) * 2 ^ w
            = ones k w * 2 ^ w * (2 ^ w - 1) + (2 ^ w - 1) + 1 := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ w - 1) (2 ^ w),
                ← Nat.mul_assoc]
              omega
        _ = (2 ^ w * ones k w + 1) * (2 ^ w - 1) + 1 := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ w) (ones k w)]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, h n, Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by omega)]

theorem d_lt {n w : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2 ^ w) :
    digits n w f < 2 ^ (w * n) := by
  induction n generalizing f with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    rw [step, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * n))]
    have t := Nat.mul_le_mul_left (2 ^ w)
      (show digits n w (fun i => f (i + 1)) + 1 ≤ 2 ^ (w * n) from ih (fun i => h (i + 1)))
    rw [Nat.mul_succ] at t
    have h0 := h 0
    omega

theorem d_bit {n w : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2 ^ w)
    {i j : Nat} (hi : i < n) (hj : j < w) :
    (digits n w f).testBit (w * i + j) = (f i).testBit j := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [step, Nat.testBit_two_pow_mul_add _ (h 0)]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [Nat.mul_succ, if_neg (by omega), show w * i + w + j - w = w * i + j by omega]
      exact ih (fun k => h (k + 1)) (by omega : i < n)

theorem d_and {n w : Nat} {f g : Nat → Nat}
    (hf : ∀ i, f i < 2 ^ w) (hg : ∀ i, g i < 2 ^ w) :
    digits n w f &&& digits n w g = digits n w (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => exact Nat.zero_and 0
  | succ n ih =>
    rw [step, step n w g, step n w (fun i => f i &&& g i),
      ← ih (fun i => hf (i + 1)) (fun i => hg (i + 1))]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (hf 0),
      Nat.testBit_two_pow_mul_add _ (hg 0),
      Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ (hg 0))]
    split <;> rw [Nat.testBit_and]

theorem d_split (k n w : Nat) (f : Nat → Nat) :
    digits (k + n) w f = 2 ^ (w * k) * digits n w (fun i => f (i + k)) + digits k w f := by
  induction k generalizing f with
  | zero => simp [digits]
  | succ k ih =>
    rw [Nat.succ_add, step, ih, step k w, Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_succ, Nat.add_comm (w * k), Nat.pow_add, Nat.add_assoc]
    simp only [Nat.add_assoc]

theorem d_group (m n w : Nat) (f : Nat → Nat) :
    digits (m * n) w f =
      digits n (w * m) (fun i => digits m w (fun e => f (m * i + e))) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, d_split, ih, step n]
    simp only [Nat.mul_succ, Nat.mul_zero, Nat.zero_add, Nat.add_right_comm _ m]

theorem d_swap (k n w v : Nat) (f : Nat → Nat → Nat) :
    digits k w (fun e => digits n v (f e)) =
      digits n v (fun i => digits k w (fun e => f e i)) := by
  induction k generalizing f with
  | zero => exact (d_zero _ _).symm
  | succ k ih =>
    simp only [step k w, ih (fun e => f (e + 1)), d_add, d_mul]

theorem d_single {n i : Nat} (w c : Nat) (hi : i < n) :
    digits n w (fun j => if j = i then c else 0) = c * 2 ^ (w * i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [step]
    cases i with
    | zero => simp [d_zero]
    | succ i =>
      simp only [Nat.succ.injEq, Nat.zero_ne_add_one, ↓reduceIte, Nat.add_zero]
      rw [ih (by omega : i < n), Nat.mul_succ, Nat.pow_add]
      ac_rfl

/-! ## Universal 1D packed lane sign verification -/

/-- Sign-bit mask for active lanes among `0 .. n - 1` at lane width `w`. -/
def laneMask (n w : Nat) (active : Nat → Bool) : Nat :=
  let bias := 2 ^ (w - 1)
  digits n w (fun i => if active i then bias else 0)

/-- Packed nonnegativity check: verifies `pos i ≥ neg i + deduction` on every active lane `i < n`
in one big-integer subtraction and bitwise mask. -/
def lanePasses (n w : Nat) (active : Nat → Bool) (pPack nPack deduction : Nat) : Bool :=
  let bias := 2 ^ (w - 1)
  let base := bias * ones n w
  let deductPack := deduction * ones n w
  let mask := laneMask n w active
  (((base + pPack) - (deductPack + nPack)) &&& mask) == mask

theorem lanePasses_sound {n w deduction : Nat} (hw : 2 ≤ w) {active : Nat → Bool}
    {pos neg : Nat → Nat}
    (hpos : ∀ i, i < n → pos i < 2 ^ (w - 1))
    (hneg : ∀ i, i < n → deduction + neg i ≤ 2 ^ (w - 1))
    (hpass : lanePasses n w active (digits n w pos) (digits n w neg) deduction = true) :
    ∀ i, i < n → active i = true → deduction + neg i ≤ pos i := by
  intro i hi hact
  let bias := 2 ^ (w - 1)
  have hw_sub : w - 1 + 1 = w := by omega
  have h2w : bias + bias = 2 ^ w := by
    dsimp [bias]
    calc
      2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ (w - 1) * 2 := (Nat.mul_two _).symm
      _ = 2 ^ (w - 1 + 1) := (Nat.pow_succ 2 (w - 1)).symm
      _ = 2 ^ w := by rw [hw_sub]
  have hbias_lt : bias < 2 ^ w := by
    have hbpos : 0 < bias := Nat.two_pow_pos (w - 1)
    omega
  let pos' : Nat → Nat := fun j => if j < n then pos j else 0
  let neg' : Nat → Nat := fun j => if j < n then neg j else 0
  have hp_eq : digits n w pos = digits n w pos' :=
    d_ext (fun j hj => (if_pos hj).symm)
  have hn_eq : digits n w neg = digits n w neg' :=
    d_ext (fun j hj => (if_pos hj).symm)
  let diff : Nat → Nat := fun j => bias + pos' j - (deduction + neg' j)
  have hdiff_lt : ∀ j, diff j < 2 ^ w := by
    intro j
    dsimp [diff, pos', neg']
    by_cases hj : j < n
    · rw [if_pos hj, if_pos hj]
      have hpj := hpos j hj
      have hnj := hneg j hj
      omega
    · rw [if_neg hj, if_neg hj]
      have hbpos : 0 < bias := Nat.two_pow_pos (w - 1)
      omega
  have hsum : digits n w diff + digits n w (fun j => deduction + neg' j) =
      digits n w (fun j => bias + pos' j) := by
    rw [← d_add]
    apply d_ext
    intro j hj
    dsimp [diff, pos', neg']
    rw [if_pos hj, if_pos hj]
    have := hneg j hj
    omega
  have hbase : bias * ones n w + digits n w pos' = digits n w (fun j => bias + pos' j) := by
    rw [← d_const, ← d_add]
  have hded : deduction * ones n w + digits n w neg' =
      digits n w (fun j => deduction + neg' j) := by
    rw [← d_const, ← d_add]
  have hsub :
      (bias * ones n w + digits n w pos) - (deduction * ones n w + digits n w neg) =
        digits n w diff := by
    rw [hp_eq, hn_eq, hbase, hded, ← hsum, Nat.add_sub_cancel]
  have hmask_lt : ∀ j, (if active j then bias else 0) < 2 ^ w := by
    intro j
    split <;> omega
  have hbit_eq :
      ((digits n w diff &&& laneMask n w active).testBit (w * i + (w - 1))) =
        ((laneMask n w active).testBit (w * i + (w - 1))) := by
    have hpass' : ((digits n w diff &&& laneMask n w active) == laneMask n w active) = true := by
      simpa [lanePasses, bias, hsub] using hpass
    exact congrArg (fun x => x.testBit (w * i + (w - 1))) (beq_iff_eq.mp hpass')
  unfold laneMask at hbit_eq
  rw [d_and hdiff_lt hmask_lt, d_bit (fun j => Nat.and_lt_two_pow _ (hmask_lt j)) hi (by omega),
    d_bit hmask_lt hi (by omega)] at hbit_eq
  rw [if_pos hact, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at hbit_eq
  have hle_bias : bias ≤ diff i :=
    Nat.le_of_not_lt fun hlt => by
      have hlt' : diff i < 2 ^ (w - 1) := by omega
      have hb0 : (diff i).testBit (w - 1) = false :=
        Nat.testBit_lt_two_pow hlt'
      rw [hb0] at hbit_eq
      cases hbit_eq
  have hle_pos : deduction + neg' i ≤ pos' i := by
    dsimp [diff] at hle_bias
    have hni : deduction + neg' i ≤ bias := by
      dsimp [neg']
      rw [if_pos hi]
      exact hneg i hi
    omega
  simpa [pos', neg', hi] using hle_pos

/-- Signed integer variant of `lanePasses_sound` for `(pos i : Int) - neg i ≥ deduction`. -/
theorem lanePasses_int_sound {n w deduction : Nat} (hw : 2 ≤ w) {active : Nat → Bool}
    {pos neg : Nat → Nat}
    (hpos : ∀ i, i < n → pos i < 2 ^ (w - 1))
    (hneg : ∀ i, i < n → deduction + neg i ≤ 2 ^ (w - 1))
    (hpass : lanePasses n w active (digits n w pos) (digits n w neg) deduction = true) :
    ∀ i, i < n → active i = true → (deduction : Int) ≤ (pos i : Int) - (neg i : Int) := by
  intro i hi hact
  have h := lanePasses_sound hw hpos hneg hpass i hi hact
  omega

/-! ## Sparse `(index, posDelta, negDelta)` accumulation into packed words -/

/-- Add one `(idx, dp, dn)` entry into a packed `(pPack, nPack)` accumulator at lane width `w`. -/
def deltaAcc (w : Nat) (s : Nat × Nat) (d : Nat × Nat × Nat) : Nat × Nat :=
  (s.1 + (d.2.1 <<< (w * d.1)), s.2 + (d.2.2 <<< (w * d.1)))

/-- Total delta contribution to lane `i` from a list of `(idx, dp, dn)` entries. -/
def deltaSumPos (ds : List (Nat × Nat × Nat)) (i : Nat) : Nat :=
  (ds.map (fun d => if d.1 = i then d.2.1 else 0)).sum

/-- Total negative delta contribution to lane `i` from a list of `(idx, dp, dn)` entries. -/
def deltaSumNeg (ds : List (Nat × Nat × Nat)) (i : Nat) : Nat :=
  (ds.map (fun d => if d.1 = i then d.2.2 else 0)).sum

theorem foldl_deltaAcc_eq_digits {n w : Nat} (ds : List (Nat × Nat × Nat))
    (hmem : ∀ d ∈ ds, d.1 < n) (p0 n0 : Nat → Nat) :
    ds.foldl (deltaAcc w) (digits n w p0, digits n w n0) =
      (digits n w (fun i => p0 i + deltaSumPos ds i),
       digits n w (fun i => n0 i + deltaSumNeg ds i)) := by
  induction ds generalizing p0 n0 with
  | nil =>
    simp [deltaSumPos, deltaSumNeg]
  | cons d ds ih =>
    obtain ⟨idx, dp, dn⟩ := d
    have hidx : idx < n := hmem (idx, dp, dn) (by simp)
    have hp_step :
        digits n w p0 + (dp <<< (w * idx)) =
          digits n w (fun i => p0 i + (if idx = i then dp else 0)) := by
      have hsingle := d_single (n := n) w dp hidx
      have hswap :
          digits n w (fun j => if j = idx then dp else 0) =
            digits n w (fun j => if idx = j then dp else 0) :=
        d_ext (fun j _ => by simp [eq_comm])
      rw [Nat.shiftLeft_eq, ← hsingle, hswap, ← d_add]
    have hn_step :
        digits n w n0 + (dn <<< (w * idx)) =
          digits n w (fun i => n0 i + (if idx = i then dn else 0)) := by
      have hsingle := d_single (n := n) w dn hidx
      have hswap :
          digits n w (fun j => if j = idx then dn else 0) =
            digits n w (fun j => if idx = j then dn else 0) :=
        d_ext (fun j _ => by simp [eq_comm])
      rw [Nat.shiftLeft_eq, ← hsingle, hswap, ← d_add]
    simp only [List.foldl_cons, deltaAcc, hp_step, hn_step]
    rw [ih (fun d' hd' => hmem d' (List.mem_cons_of_mem _ hd'))]
    congr 1 <;> apply d_ext <;> intro i _
    · simp [deltaSumPos, Nat.add_assoc]
    · simp [deltaSumNeg, Nat.add_assoc]

theorem foldl_deltaAcc_sound {n w deduction : Nat} (hw : 2 ≤ w) {active : Nat → Bool}
    {p0 n0 : Nat → Nat} (ds : List (Nat × Nat × Nat)) (hmem : ∀ d ∈ ds, d.1 < n)
    (hpos : ∀ i, i < n → p0 i + deltaSumPos ds i < 2 ^ (w - 1))
    (hneg : ∀ i, i < n → deduction + (n0 i + deltaSumNeg ds i) ≤ 2 ^ (w - 1))
    (hpass :
      let acc := ds.foldl (deltaAcc w) (digits n w p0, digits n w n0)
      lanePasses n w active acc.1 acc.2 deduction = true) :
    ∀ i, i < n → active i = true →
      (deduction : Int) ≤ ((p0 i + deltaSumPos ds i : Nat) : Int) - (n0 i + deltaSumNeg ds i : Nat) := by
  have heq := foldl_deltaAcc_eq_digits (w := w) ds hmem p0 n0
  intro i hi hact
  have hpass' :
      lanePasses n w active
        (digits n w (fun j => p0 j + deltaSumPos ds j))
        (digits n w (fun j => n0 j + deltaSumNeg ds j)) deduction = true := by
    simpa [heq] using hpass
  exact lanePasses_int_sound hw hpos hneg hpass' i hi hact

/-! ## 11-symbol 3D rectangle/delta packed slice verifier -/

namespace Slice11

/-- Axis-aligned 3D incidence rectangle `(mx, my, mz, posWeight, negWeight)`. -/
abbrev Rect := Nat × Nat × Nat × Nat × Nat

/-- Point correction `(flatIndex, posWeight, negWeight)`. -/
abbrev Delta := Nat × Nat × Nat

def ends : List Nat := List.range 11
def bias : Nat := 2 ^ 31
def unitLanes : Nat := ((2 ^ 32) ^ 11 - 1) / (2 ^ 32 - 1)
def tile : Nat := ((2 ^ 32) ^ 121 - 1) / ((2 ^ 32) ^ 11 - 1)

def lanes (f : Nat → Nat) (width : Nat) : Nat :=
  ends.foldr (fun i acc => f i + (acc <<< width)) 0

def indicator (m : Nat) (i : Nat) : Nat := (m >>> i) % 2

def accumulate (z : Nat) (s : Nat × Nat) : Rect → Nat × Nat
  | (mx, my, mz, p, n) =>
    if indicator mz z == 0 then s else
      let x := lanes (indicator mx) 32 * tile
      let y := lanes (indicator my) (32 * 11) * unitLanes
      let hit := x &&& y
      (s.1 + p * hit, s.2 + n * hit)

def adjust (z : Nat) (s : Nat × Nat) : Delta → Nat × Nat
  | (i, p, n) =>
    if i / 121 == z then
      let shift := 32 * (i % 121)
      (s.1 + (p <<< shift), s.2 + (n <<< shift))
    else s

def passesG (compatible : Nat → Nat → Nat → Bool) (rects : List Rect)
    (deltas : List Delta) (deduction : Nat) : Bool :=
  let bound := (rects.map (fun (_, _, _, p, n) => p + n)).sum +
               (deltas.map (fun (_, p, n) => p + n)).sum + deduction
  bound < bias && ends.all fun z =>
    let base := bias * unitLanes * tile
    let (p, n) := rects.foldl (accumulate z) (base, deduction * unitLanes * tile)
    let (p, n) := deltas.foldl (adjust z) (p, n)
    let legal := lanes (fun y => lanes (fun x => if compatible x y z then bias else 0) 32) (32 * 11)
    ((p - n) &&& legal) == legal

abbrev Grid := Nat → Nat → Nat

private def pack (f : Grid) : Nat :=
  digits 11 (32 * 11) (fun y => digits 11 32 (fun x => f x y))

private theorem pack_add (f g : Grid) :
    pack f + pack g = pack (fun x y => f x y + g x y) := by
  simp only [pack, d_add]

private theorem pack_mul (c : Nat) (f : Grid) :
    c * pack f = pack (fun x y => c * f x y) := by
  simp only [pack, d_mul]

private theorem d_const11 (w c : Nat) :
    digits 11 w (fun _ => c) = c * digits 11 w (fun _ => 1) := by
  rw [← d_mul]
  simp only [Nat.mul_one]

private theorem unit_eq : unitLanes = digits 11 32 (fun _ => 1) := by decide
private theorem tile_eq : tile = digits 11 (32 * 11) (fun _ => 1) := by decide

private theorem pack_const (c : Nat) : c * unitLanes * tile = pack (fun _ _ => c) := by
  unfold pack
  rw [unit_eq, tile_eq, ← d_const11, ← d_const11]

private theorem hit_eq (mx my : Nat) :
    (lanes (indicator mx) 32 * tile &&& lanes (indicator my) (32 * 11) * unitLanes) =
    pack (fun x y => indicator mx x &&& indicator my y) := by
  have hx : ∀ i, indicator mx i < 2 ^ 32 := by
    intro i
    unfold indicator
    omega
  have hy : ∀ i, indicator my i < 2 ^ 32 := by
    intro i
    unfold indicator
    omega
  change (digits 11 32 (indicator mx) * tile &&&
    digits 11 (32 * 11) (indicator my) * unitLanes) = _
  rw [tile_eq, ← d_const11, Nat.mul_comm _ unitLanes, ← d_mul]
  have col (y : Nat) : unitLanes * indicator my y =
      digits 11 32 (fun _ => indicator my y) := by
    rw [unit_eq, Nat.mul_comm, ← d_const11]
  simp only [col]
  rw [d_and (fun _ => d_lt hx) (fun i => d_lt (fun _ => hy i))]
  unfold pack
  exact congrArg (digits 11 (32 * 11)) (funext fun y => d_and hx (fun _ => hy y))

private theorem pack_bit {f : Grid} (h : ∀ x y, f x y < 2 ^ 32)
    {x y : Nat} (hx : x < 11) (hy : y < 11) :
    (pack f).testBit (32 * 11 * y + (32 * x + 31)) = (f x y).testBit 31 := by
  unfold pack
  rw [d_bit (fun j => d_lt (fun i => h i j)) hy (by omega : 32 * x + 31 < 32 * 11),
    d_bit (fun i => h i y) hx (by decide : 31 < 32)]

def spike (i x y : Nat) : Nat :=
  if x = i % 11 then (if y = i / 11 then 1 else 0) else 0

private theorem pack_spike {i : Nat} (hi : i < 121) (c : Nat) :
    (c <<< (32 * i)) = c * pack (spike i) := by
  unfold pack spike
  simp only [d_single 32 _ (by omega : i % 11 < 11)]
  have move (y : Nat) :
      (if y = i / 11 then 1 else 0) * 2 ^ (32 * (i % 11)) =
      (if y = i / 11 then 2 ^ (32 * (i % 11)) else 0) := by split <;> simp
  simp only [move]
  rw [d_single _ _ (by omega : i / 11 < 11), ← Nat.pow_add, Nat.shiftLeft_eq,
    show 32 * (i % 11) + 32 * 11 * (i / 11) = 32 * i by omega]

abbrev Term := Nat × Nat × Grid

def rectangle (z : Nat) : Rect → Term
  | (a, b, c, p, n) => (p, n, fun x y =>
      if indicator c z == 0 then 0 else indicator a x &&& indicator b y)

def correction (z : Nat) : Delta → Term
  | (i, p, n) => (p, n, fun x y => if i / 121 == z then spike (i % 121) x y else 0)

theorem correction_address (i p n z : Nat) (x y : Fin 11) :
    (correction z (i, p, n)).2.2 x y =
      if i = x.val + 11 * y.val + 121 * z then 1 else 0 := by
  simp only [correction, spike, beq_iff_eq]
  repeat' first | split | omega

def terms (rs : List Rect) (ds : List Delta) (z : Nat) : List Term :=
  rs.map (rectangle z) ++ ds.map (correction z)

def total (w : Term → Nat) (ts : List Term) (x y : Nat) : Nat :=
  (ts.map (fun t => w t * t.2.2 x y)).sum

def pos (t : Term) : Nat := t.1
def neg (t : Term) : Nat := t.2.1

def scalarScore (rs : List Rect) (ds : List Delta) (x y z : Nat) : Int :=
  let ts := terms rs ds z
  (total pos ts x y : Int) - total neg ts x y

def budget (ts : List Term) : Nat := (ts.map fun t => pos t + neg t).sum

private theorem budget_eq (rs : List Rect) (ds : List Delta) (z : Nat) :
    budget (terms rs ds z) = (rs.map (fun (_, _, _, p, n) => p + n)).sum +
      (ds.map (fun (_, p, n) => p + n)).sum := by
  simp only [budget, terms, List.map_append, List.sum_append, List.map_map]
  rfl

private theorem incidences (rs : List Rect) (ds : List Delta) (z : Nat) :
    ∀ t ∈ terms rs ds z, ∀ x y, t.2.2 x y ≤ 1 := by
  intro t ht x y
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨⟨a, b, c, p, n⟩, _, rfl⟩ := List.mem_map.mp h
    simp only [rectangle]
    split
    · decide
    · exact Nat.le_trans Nat.and_le_left (by unfold indicator; omega)
  · obtain ⟨⟨i, p, n⟩, _, rfl⟩ := List.mem_map.mp h
    simp only [correction, spike]
    repeat' first | split | decide

private theorem totals_le (ts : List Term)
    (h : ∀ t ∈ ts, ∀ x y, t.2.2 x y ≤ 1) (x y : Nat) :
    total pos ts x y + total neg ts x y ≤ budget ts := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons t ts ih =>
    have u := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have v := h t (by simp) x y
    have a := Nat.mul_le_mul_left (pos t) v
    have b := Nat.mul_le_mul_left (neg t) v
    simp only [Nat.mul_one] at a b
    simp only [total, budget, List.map_cons, List.sum_cons] at u ⊢
    omega

private def applyTerm (s : Nat × Nat) (t : Term) : Nat × Nat :=
  (s.1 + pos t * pack t.2.2, s.2 + neg t * pack t.2.2)

private theorem empty_pack : pack (fun _ _ => 0) = 0 := by
  simp only [pack, d_zero]

private theorem rect_step (z : Nat) (s : Nat × Nat) (r : Rect) :
    accumulate z s r = applyTerm s (rectangle z r) := by
  obtain ⟨a, b, c, p, n⟩ := r
  by_cases h : (indicator c z == 0) = true
  · simp only [accumulate, rectangle, applyTerm, h, ↓reduceIte, empty_pack,
      Nat.mul_zero, Nat.add_zero]
  · simp only [accumulate, rectangle, applyTerm, pos, neg, if_neg h, hit_eq]

private theorem delta_step (z : Nat) (s : Nat × Nat) (d : Delta) :
    adjust z s d = applyTerm s (correction z d) := by
  obtain ⟨i, p, n⟩ := d
  by_cases h : (i / 121 == z) = true
  · simp only [adjust, correction, applyTerm, pos, neg, if_pos h,
      pack_spike (by omega : i % 121 < 121)]
  · simp only [adjust, correction, applyTerm, if_neg h, empty_pack, Nat.mul_zero, Nat.add_zero]

private theorem fold_terms (ts : List Term) (a b : Grid) :
    ts.foldl applyTerm (pack a, pack b) =
      (pack (fun x y => a x y + total pos ts x y),
       pack (fun x y => b x y + total neg ts x y)) := by
  induction ts generalizing a b with
  | nil => simp [total]
  | cons t ts ih =>
    simp only [List.foldl_cons, applyTerm, pack_mul, pack_add]
    rw [ih]
    simp only [total, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem folded (rs : List Rect) (ds : List Delta) (z d : Nat) :
    ds.foldl (adjust z)
      (rs.foldl (accumulate z) (bias * unitLanes * tile, d * unitLanes * tile)) =
      (pack (fun x y => bias + total pos (terms rs ds z) x y),
       pack (fun x y => d + total neg (terms rs ds z) x y)) := by
  rw [pack_const, pack_const, ← fold_terms (terms rs ds z) (fun _ _ => bias) (fun _ _ => d)]
  simp only [terms, List.foldl_append, List.foldl_map, ← rect_step, ← delta_step]

private def biased (ts : List Term) (d x y : Nat) : Nat :=
  bias + total pos ts x y - (d + total neg ts x y)

private theorem no_borrow (ts : List Term) (d : Nat)
    (h : budget ts + d < bias) (hi : ∀ t ∈ ts, ∀ x y, t.2.2 x y ≤ 1) :
    pack (fun x y => bias + total pos ts x y) - pack (fun x y => d + total neg ts x y) =
      pack (biased ts d) := by
  have e : pack (biased ts d) + pack (fun x y => d + total neg ts x y) =
      pack (fun x y => bias + total pos ts x y) := by
    rw [pack_add]
    apply congrArg pack
    funext x y
    have := totals_le ts hi x y
    unfold biased
    omega
  rw [← e, Nat.add_sub_cancel]

private theorem biased_lt {ts : List Term} {d : Nat}
    (h : budget ts + d < bias) (hi : ∀ t ∈ ts, ∀ x y, t.2.2 x y ≤ 1)
    (a b : Nat) : biased ts d a b < 2 ^ 32 := by
  have := totals_le ts hi a b
  unfold biased bias at *
  omega

private theorem block_eq (rs : List Rect) (ds : List Delta) (z d : Nat)
    (h : (rs.map (fun (_, _, _, p, n) => p + n)).sum +
      (ds.map (fun (_, p, n) => p + n)).sum + d < bias) :
    let st := ds.foldl (adjust z)
      (rs.foldl (accumulate z) (bias * unitLanes * tile, d * unitLanes * tile))
    st.1 - st.2 = pack (biased (terms rs ds z) d) := by
  rw [folded]
  exact no_borrow _ d (by rw [budget_eq]; exact h) (incidences rs ds z)

theorem passesG_sound (compatible : Nat → Nat → Nat → Bool) (rs : List Rect)
    (ds : List Delta) (d : Nat)
    (h : passesG compatible rs ds d = true) :
    ∀ x y z : Fin 11, compatible x.val y.val z.val = true →
      (d : Int) ≤ scalarScore rs ds x.val y.val z.val := by
  intro x y z hcomp
  unfold passesG at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ends, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨hb, hz⟩ := h
  have hzz := hz z.val z.isLt
  have hbe : (ds.foldl (adjust z.val)
      (rs.foldl (accumulate z.val) (bias * unitLanes * tile, d * unitLanes * tile))).1 -
      (ds.foldl (adjust z.val)
      (rs.foldl (accumulate z.val) (bias * unitLanes * tile, d * unitLanes * tile))).2 =
      pack (biased (terms rs ds z.val) d) :=
    block_eq rs ds z.val d hb
  rw [hbe] at hzz
  change (pack (biased (terms rs ds z.val) d) &&&
    pack (fun a b => if compatible a b z.val then bias else 0)) =
    pack (fun a b => if compatible a b z.val then bias else 0) at hzz
  have hbit := congrArg (fun n => n.testBit (32 * 11 * y.val + (32 * x.val + 31))) hzz
  have hlt1 := biased_lt (by rw [budget_eq]; exact hb) (incidences rs ds z.val)
  have hlt2 : ∀ a b, (if compatible a b z.val then bias else 0) < 2 ^ 32 := by
    intro a b
    unfold bias
    split <;> decide
  rw [Nat.testBit_and, pack_bit hlt1 x.isLt y.isLt, pack_bit hlt2 x.isLt y.isLt, hcomp,
    if_pos rfl] at hbit
  have hb31 : bias.testBit 31 = true := by decide
  rw [hb31, Bool.and_true] at hbit
  have hge : bias ≤ biased (terms rs ds z.val) d x.val y.val :=
    Nat.le_of_not_lt fun hlt => by
      have hlt' : biased (terms rs ds z.val) d x.val y.val < 2 ^ 31 := by
        unfold bias at hlt
        omega
      have hf := Nat.testBit_lt_two_pow hlt'
      rw [hf] at hbit
      cases hbit
  unfold biased at hge
  unfold scalarScore
  dsimp only
  have hle : d + total neg (terms rs ds z.val) x.val y.val ≤
      bias + total pos (terms rs ds z.val) x.val y.val := by
    have := totals_le (terms rs ds z.val) (incidences rs ds z.val) x.val y.val
    rw [budget_eq] at this
    omega
  omega

end Slice11

end OMA.Reid.Four.Packed


/-!
# M2 FlagCKernel: pure-`Packed` Type-C kernel replay (`flag-C-3,3,3,4.json`, `den = 2376`)

Kernel-verified certificate checking for Module 10 (`Init` + `Packed` only, keeping Mathlib
out of the kernel reduction heap):
- Exact `183` integer transfers from `flag-C-3,3,3,4.json` (`validTransfers_true`).
- Analytic `{0,1,2}`-occupied nonnegativity (`starSumSpec_nonneg_of_full012`).
- `Packed` `16 × 16 × 16` verification of all `12,288` missing-`{0,1,2}` 3-token ends maps +
  all `1,601` `≤ 2`-token ends maps (`missing012_nonneg_of_not_negEnds`).
- Complete replay of all `5,014` touched groups (`flagCKernel_all_groups_nonneg`) and
  exact empty group score `2376` (`flagCKernel_empty_eq`).
-/

namespace OMA.Reid.Four.FlagCKernel

open OMA.Reid.Four.Packed

/-! ## Raw certificate witness and touched group buckets -/

/-- Exact `183` integer transfers `(parentRaw, head, splitIdxPlusOne, intPrice)` scaled by `2376`. -/
def transfersRaw : List (Nat × Nat × Nat × Nat) := [
  (0, 3, 0, 648),
  (1, 1, 0, 18),
  (2, 1, 0, 18),
  (9, 1, 0, 18),
  (10, 1, 0, 18),
  (17, 1, 0, 12),
  (21, 1, 0, 90),
  (21, 2, 0, 150),
  (22, 2, 0, 120),
  (23, 1, 0, 120),
  (23, 2, 0, 72),
  (25, 2, 0, 18),
  (75, 2, 0, 18),
  (147, 3, 0, 18),
  (225, 2, 0, 18),
  (275, 2, 0, 18),
  (347, 2, 0, 9),
  (425, 2, 0, 12),
  (525, 0, 0, 150),
  (525, 2, 0, 90),
  (546, 2, 0, 32),
  (550, 0, 0, 72),
  (575, 0, 0, 120),
  (625, 0, 0, 18),
  (1825, 0, 0, 18),
  (3125, 0, 0, 18),
  (5625, 1, 0, 18),
  (6825, 3, 0, 9),
  (8125, 0, 0, 18),
  (10625, 0, 0, 12),
  (13125, 0, 0, 90),
  (13125, 1, 0, 150),
  (13146, 1, 0, 32),
  (13650, 0, 0, 32),
  (13753, 1, 0, 18),
  (13761, 1, 0, 9),
  (14375, 1, 0, 72),
  (15625, 0, 0, 72),
  (15625, 1, 0, 72),
  (15625, 2, 0, 72),
  (15626, 1, 0, 72),
  (15626, 2, 0, 36),
  (15627, 2, 0, 54),
  (15634, 1, 0, 72),
  (15642, 1, 0, 63),
  (15643, 2, 0, 36),
  (15644, 1, 0, 36),
  (15646, 2, 0, 36),
  (15650, 0, 0, 72),
  (15650, 2, 0, 36),
  (15700, 2, 0, 54),
  (15850, 2, 0, 72),
  (16050, 2, 0, 63),
  (16100, 0, 0, 36),
  (16150, 0, 0, 36),
  (16250, 0, 0, 72),
  (16250, 1, 0, 36),
  (18750, 1, 0, 54),
  (21250, 0, 0, 72),
  (26250, 0, 0, 63),
  (28750, 1, 0, 36),
  (31250, 0, 0, 18),
  (31250, 1, 0, 36),
  (31250, 2, 0, 36),
  (31251, 1, 0, 36),
  (31253, 1, 1, 36),
  (31275, 2, 0, 36),
  (31475, 2, 0, 36),
  (31675, 2, 0, 9),
  (36875, 1, 0, 36),
  (46875, 0, 0, 36),
  (46875, 1, 0, 18),
  (46875, 2, 0, 36),
  (46884, 1, 0, 36),
  (46900, 0, 0, 36),
  (47000, 2, 2, 36),
  (47500, 1, 0, 36),
  (52500, 0, 0, 36),
  (57500, 0, 0, 9),
  (62625, 2, 2, 36),
  (62825, 2, 2, 18),
  (78125, 0, 0, 36),
  (78125, 1, 0, 36),
  (78125, 2, 0, 18),
  (78126, 2, 0, 36),
  (78134, 2, 4, 36),
  (78142, 2, 0, 9),
  (78350, 2, 4, 36),
  (78750, 1, 0, 36),
  (79375, 0, 3, 36),
  (93753, 1, 1, 36),
  (93761, 1, 1, 18),
  (110625, 0, 3, 36),
  (115625, 0, 3, 18),
  (140625, 0, 0, 72),
  (140625, 1, 0, 72),
  (140625, 2, 0, 72),
  (140626, 1, 0, 72),
  (140626, 2, 0, 36),
  (140627, 2, 0, 54),
  (140634, 1, 0, 72),
  (140642, 2, 0, 63),
  (140643, 2, 0, 36),
  (140644, 1, 0, 36),
  (140646, 1, 0, 36),
  (140650, 2, 0, 108),
  (140700, 2, 0, 54),
  (140850, 2, 0, 72),
  (141050, 2, 0, 63),
  (141100, 0, 0, 36),
  (141150, 2, 0, 36),
  (141250, 0, 0, 108),
  (143750, 1, 0, 54),
  (146250, 0, 0, 72),
  (151250, 1, 0, 63),
  (153750, 0, 0, 36),
  (156250, 1, 0, 72),
  (156250, 2, 0, 18),
  (156251, 1, 0, 36),
  (156253, 1, 1, 36),
  (156275, 0, 0, 36),
  (156475, 0, 0, 36),
  (156675, 0, 0, 27),
  (156775, 2, 0, 18),
  (161875, 1, 0, 36),
  (171875, 0, 0, 18),
  (171875, 2, 0, 72),
  (171884, 2, 0, 36),
  (171900, 0, 0, 36),
  (172000, 2, 2, 36),
  (172500, 0, 0, 36),
  (177500, 0, 0, 36),
  (182500, 1, 0, 27),
  (185000, 0, 0, 18),
  (187625, 2, 2, 36),
  (187825, 2, 2, 18),
  (203125, 0, 0, 72),
  (203125, 1, 0, 18),
  (203126, 2, 4, 36),
  (203134, 2, 0, 36),
  (203142, 2, 0, 27),
  (203146, 1, 0, 18),
  (203350, 2, 4, 36),
  (203750, 1, 0, 36),
  (204375, 0, 0, 36),
  (218753, 1, 1, 36),
  (218761, 1, 1, 18),
  (235625, 0, 3, 36),
  (240625, 0, 3, 18),
  (265625, 0, 0, 216),
  (265625, 2, 0, 144),
  (265626, 1, 0, 54),
  (265627, 2, 0, 27),
  (265634, 1, 0, 36),
  (265642, 1, 0, 90),
  (265643, 2, 0, 48),
  (265644, 1, 0, 96),
  (265645, 1, 0, 18),
  (265646, 1, 0, 72),
  (265647, 2, 0, 24),
  (265648, 1, 0, 72),
  (265650, 0, 0, 54),
  (265700, 2, 0, 27),
  (265850, 2, 0, 36),
  (266050, 0, 0, 18),
  (266100, 0, 0, 24),
  (266250, 1, 0, 54),
  (268750, 0, 0, 27),
  (271250, 1, 0, 36),
  (276250, 0, 0, 66),
  (278750, 0, 0, 48),
  (281250, 0, 0, 72),
  (281251, 1, 0, 18),
  (281253, 2, 0, 18),
  (281267, 1, 0, 18),
  (296875, 1, 0, 72),
  (296900, 0, 0, 18),
  (297000, 2, 0, 18),
  (297300, 2, 0, 18),
  (328125, 2, 0, 72),
  (328750, 1, 0, 18),
  (329375, 0, 0, 18),
  (338750, 0, 0, 18)
]

/-- Base-17 codes `(e0 + 17*(e1 + 17*(e2 + 17*e3)))` of the `33` `ends` maps with negative `starSum`. -/
def negEndsCodes : List Nat := [0, 4913, 9826, 14739, 24565, 44217, 49130, 54043, 63869, 289, 5202, 44506, 1445, 6358, 45662, 2601, 3757, 17, 4930, 44234, 51, 4964, 44268, 153, 187, 1, 4914, 44218, 2, 4915, 44219, 9, 10]

def tgB0 : List Nat := [0, 1088, 2176, 3264, 5440, 5504, 6656, 7616, 8960, 9856, 19712, 24576, 27200, 29504, 29632, 36992, 44608, 44800, 45952, 49152, 49216, 55488, 61568, 62144, 63872, 68800, 73984, 203456, 314432, 319360, 351424, 388416, 417792, 427584, 437376, 461824, 506048, 545344, 628864, 835584, 836672, 838976, 920448, 943296, 948224, 980288, 987520, 1004864, 1005440, 1017280, 1027072, 1085824, 1090688, 1095616, 1134912, 1169600, 1171904, 1174208, 1257152, 1257728, 10376256, 11948416, 12947200, 13113664, 14463872, 15869568, 15952512, 16036032, 17626688, 17959616, 18625472, 19180352, 19293504, 20128576, 20462656, 20796736, 22324672, 23637888, 224504448, 331411328]
def tgB1 : List Nat := [1, 5505, 9857, 11713, 16193, 29505, 30209, 34561, 34689, 36993, 44801, 49153, 55489, 64449, 69377, 71553, 73729, 73857, 73985, 194497, 231489, 235841, 275137, 319361, 397953, 461825, 501313, 511105, 545345, 545921, 550273, 589569, 628865, 712385, 751809, 752641, 753729, 864705, 919105, 920193, 922497, 943297, 948225, 987521, 1006145, 1026817, 1086657, 1088385, 1088961, 1139969, 1169345, 1174209, 1174785, 1179137, 1253121, 1255425, 1257729, 1304257, 1341249, 7315457, 13363649, 14699713, 16036033, 16119553, 17710209, 18635009, 18708993, 19377025, 20045057, 20128577, 20546177, 20796737, 21464897, 23037057, 23665921, 331494849, 406329665]
def tgB2 : List Nat := [2, 2754, 4930, 5186, 5506, 6018, 7234, 9538, 9858, 10370, 12546, 14978, 20162, 21250, 24578, 29506, 32130, 34562, 36994, 37570, 39746, 41922, 44226, 44802, 45186, 46530, 49154, 54146, 59330, 60418, 62722, 63874, 68802, 69122, 73730, 73858, 73986, 74562, 78914, 81218, 167042, 185538, 204034, 222530, 241026, 275138, 315010, 432514, 471682, 481474, 518466, 555458, 584834, 594626, 628866, 673090, 712386, 754562, 869890, 889474, 909058, 987522, 1002626, 1003714, 1006018, 1110338, 1134914, 1169346, 1171906, 1172482, 1252866, 1257730, 1262658, 1301954, 1336642, 1338946, 1341250, 13114242, 13447170, 14630914, 16203074, 16517506, 17460802, 18626050, 18718530, 18792514, 19347394, 19460546, 20796738, 21548418, 22177282, 23472002, 224671490, 272779586, 331578370]
def tgB3 : List Nat := [323, 579, 4931, 5507, 9859, 10115, 12291, 16771, 29699, 34691, 36995, 44803, 47107, 49155, 49283, 49411, 56067, 65027, 68867, 78659, 195075, 232067, 250563, 287555, 324547, 398531, 442179, 481475, 564995, 668355, 678147, 712387, 712963, 717315, 752131, 754307, 879427, 918851, 987523, 990403, 1086147, 1087235, 1089539, 1110339, 1144899, 1169347, 1193859, 1255427, 1256003, 1267843, 1304835, 1336387, 1341251, 1341827, 1346179, 1385475, 11570115, 13364227, 14866755, 16036035, 16203075, 16286595, 17544323, 19544067, 20796739, 20799619, 21465475, 21631939, 22260803, 22889667, 251481731, 272863107, 331661891, 342352579, 401151363]
def tgB4 : List Nat := [3332, 4932, 5508, 7684, 7812, 9860, 9988, 10116, 25156, 39364, 44228, 44676, 44804, 46852, 47108, 49156, 49284, 56644, 75140, 81220, 81796, 171972, 204612, 241604, 250564, 371076, 408068, 437444, 447236, 476612, 481476, 648516, 685508, 722500, 835652, 837828, 870468, 962948, 987524, 999940, 1105476, 1115268, 1154564, 1169348, 1169668, 1170756, 1173060, 1193860, 1277380, 1338948, 1339524, 1351364, 11653636, 12948356, 13281284, 13447748, 14483524, 14950276, 16036100, 16055684, 16286596, 17313412, 17627844, 17960772, 18626628, 19293572, 19514436, 20796740, 20963780, 21548996, 21715460, 22973188, 23639044, 272946628, 321054724, 331745412, 379853508]
def tgB5 : List Nat := [901, 1157, 4933, 5253, 9861, 9989, 10117, 10693, 12869, 15045, 17349, 19653, 44805, 49157, 49861, 54213, 54341, 56645, 65605, 75141, 195653, 216325, 232645, 250565, 294789, 334085, 417605, 481477, 530757, 564997, 565573, 569925, 609221, 648517, 732037, 751749, 751877, 752709, 754885, 845189, 880005, 884357, 919173, 920261, 921349, 923653, 962949, 987525, 1006213, 1026885, 1046469, 1087813, 1159621, 1169349, 1253189, 1254277, 1256581, 1277381, 1305413, 1360901, 7335109, 11737157, 13031877, 15033797, 16370117, 16453637, 17396933, 18025797, 18044293, 18654661, 19043077, 20379141, 20796741, 20880261, 21466053, 21632517, 21715461, 21798981, 23056709, 23685573, 331828933]
def tgB6 : List Nat := [2822, 3910, 4934, 4998, 6086, 8390, 12614, 14790, 19654, 20230, 22406, 24582, 39814, 40902, 44230, 44806, 45254, 45382, 47686, 49158, 51782, 54214, 56646, 57222, 59398, 61574, 63878, 78982, 80070, 82374, 186694, 205190, 223686, 242182, 260678, 294790, 334086, 339014, 378310, 417606, 432582, 471750, 648518, 835270, 852550, 871046, 889542, 909126, 926534, 987526, 1002694, 1004870, 1007174, 1046470, 1129990, 1154566, 1169350, 1336710, 1337798, 1340102, 1360902, 5846470, 11820678, 13115398, 13448326, 14650566, 16453638, 16537158, 18627206, 19126598, 19367046, 19460614, 20310342, 20796742, 20963782, 21715462, 21882502, 22196934, 23140230, 278459014, 321221766, 369329862]
def tgB7 : List Nat := [391, 583, 1735, 4935, 4999, 5831, 10183, 11271, 13447, 14791, 15623, 17351, 17927, 19655, 24583, 29767, 44807, 49159, 49351, 50439, 54343, 54919, 56647, 57223, 66183, 66759, 68935, 196231, 233223, 270215, 307207, 344199, 383367, 422535, 461831, 501127, 732039, 732615, 752199, 753287, 754375, 755463, 899079, 918791, 918919, 936071, 987527, 1047047, 1051399, 1086215, 1088391, 1090695, 1129991, 1144967, 1169351, 1213511, 1305991, 8759879, 11589767, 11904199, 14734087, 15868999, 16537159, 20079431, 20796743, 21466631, 21715463, 21798983, 21799559, 21882503, 21966023, 22909319, 23223751, 358722695, 406830791]
def tgB8 : List Nat := [3400, 4488, 4936, 5576, 6664, 7752, 8968, 11272, 25160, 27336, 29512, 29640, 29768, 44744, 44808, 45960, 46920, 48264, 49160, 49224, 49352, 56648, 59016, 63880, 66504, 68808, 68936, 76296, 191624, 205768, 242760, 390728, 437512, 457096, 466888, 476680, 506056, 545352, 584648, 835720, 836808, 871624, 982600, 987528, 1002312, 1019592, 1056584, 1085960, 1095752, 1105544, 1129992, 1134920, 1169352, 1169736, 1171912, 1174216, 1213512, 1297032, 7271240, 10415560, 11987720, 12949512, 14503176, 14616328, 14817608, 15869000, 16036168, 16075336, 17647496, 17961928, 18627784, 19293640, 20629704, 20796744, 21735112, 21882504, 22049544, 23307272, 326734152]
def tgB9 : List Nat := [9, 969, 1161, 2313, 4937, 5321, 14025, 15113, 16201, 18505, 19657, 24585, 24905, 29513, 29641, 29769, 30345, 34697, 37001, 39305, 44809, 49161, 51017, 55497, 56649, 57801, 66761, 68809, 69513, 73865, 73993, 76297, 178313, 233801, 270793, 314441, 437257, 550409, 584649, 589577, 628873, 668169, 751689, 751945, 752777, 753865, 756041, 845257, 864841, 899657, 904009, 919241, 920329, 982601, 987529, 1006281, 1026953, 1066121, 1085833, 1088969, 1090697, 1169353, 1169481, 1179273, 1213513, 1214089, 1218441, 1253257, 1255433, 1257737, 1297033, 1306569, 1380553, 7354761, 13365961, 14699849, 14901129, 16036041, 17731017, 18674313, 18711305, 19377161, 20713225, 20796745, 21467209, 21966025, 21966601, 22049545, 22133065, 23705225, 23723721, 24019657, 278709577, 406997833]
def tgB10 : List Nat := [10, 4938, 5066, 6154, 7242, 9546, 12682, 24650, 25738, 34442, 39306, 39882, 42058, 44234, 44810, 45322, 46538, 48842, 49162, 54282, 56650, 59466, 60554, 63882, 68810, 71434, 73866, 76298, 76874, 79050, 81226, 206346, 224842, 243338, 280330, 314442, 417610, 437258, 471818, 557770, 594762, 633930, 668170, 673098, 712394, 751690, 835210, 872202, 909194, 946186, 1002762, 1003850, 1006026, 1169354, 1169482, 1186634, 1223626, 1253002, 1262794, 1297034, 1336778, 1338954, 1341258, 1380554, 7438282, 11525898, 13449482, 17500106, 18628362, 18794826, 19460682, 20796746, 22049546, 22133066, 22216586, 278793098, 326901194, 375009290]
def tgB11 : List Nat := [459, 1739, 2635, 2891, 4939, 5067, 5899, 10251, 12427, 14603, 14859, 16779, 19083, 30923, 37003, 37579, 39307, 44235, 44811, 49163, 49419, 51595, 56075, 56651, 58379, 67339, 69003, 73995, 76299, 234379, 289867, 326859, 363851, 422603, 432395, 442187, 481483, 501131, 678283, 717451, 751691, 752267, 754443, 835211, 918731, 918987, 955723, 1066699, 1086283, 1087371, 1089547, 1110347, 1149643, 1169355, 1169483, 1233163, 1252875, 1336523, 1346315, 1380555, 1381131, 1385483, 8779531, 11609419, 16203083, 17583627, 19460427, 21467787, 21548427, 22133643, 22216587, 22300107, 22928971, 23557835, 353711435]
def tgB12 : List Nat := [4940, 5068, 5644, 6732, 7820, 9996, 10124, 12428, 26316, 30924, 44236, 44812, 46988, 47116, 49164, 49292, 49420, 56652, 64460, 78668, 172108, 211276, 243916, 250572, 410380, 437260, 476748, 486540, 506124, 525708, 565004, 584652, 604300, 724812, 751692, 752268, 835212, 835788, 837964, 840140, 872780, 909772, 918732, 1002252, 1105612, 1115404, 1144780, 1149644, 1154572, 1169356, 1169484, 1169804, 1170892, 1316684, 1336396, 1353676, 1390668, 7290892, 14522828, 14950412, 16036236, 16094988, 17456076, 17667148, 17981580, 18628940, 20295756, 20963788, 21548428, 22133068, 22383628, 23012492, 23469452, 23641356, 278960140, 305686860, 327068236, 332413580, 353794956, 375176332]
def tgB13 : List Nat := [1037, 2317, 3213, 3469, 4941, 5069, 5389, 7565, 9997, 12429, 13005, 15181, 17357, 19661, 34765, 35853, 38157, 39309, 44237, 44557, 49165, 49293, 49421, 49997, 52173, 54349, 56653, 58957, 67917, 179469, 197965, 234957, 250573, 290445, 334093, 437325, 456909, 570061, 589645, 609229, 648525, 668173, 752269, 755021, 835213, 845325, 864909, 884493, 918733, 919309, 920397, 921485, 962957, 1002253, 1027021, 1085773, 1090125, 1110349, 1169357, 1169485, 1233165, 1233741, 1253325, 1254413, 1400205, 11776461, 15033933, 16370125, 18065101, 18693965, 20379277, 21468365, 21715469, 22049549, 22134221, 22300685, 22383629, 22467149, 23096013, 353878477]
def tgB14 : List Nat := [4942, 5070, 5134, 7310, 8398, 10126, 12430, 22542, 24718, 26894, 44238, 44302, 47694, 54094, 56654, 58958, 59534, 61710, 63886, 79118, 80206, 225998, 244494, 262990, 299982, 334094, 339150, 378318, 456910, 471886, 673166, 692750, 732046, 751694, 751758, 752270, 752590, 873358, 891854, 910350, 918734, 928846, 965838, 1002254, 1002830, 1005006, 1006094, 1007182, 1046478, 1085774, 1169294, 1169358, 1169486, 1316686, 1336846, 1337934, 14449422, 14689870, 15785486, 16373006, 17205326, 18629518, 20796814, 22383630, 22550670, 23179534, 23808398, 327235278, 353961998, 375343374, 380688718, 402070094]
def tgB15 : List Nat := [527, 591, 2703, 2895, 4047, 4943, 5071, 5135, 5967, 10319, 12495, 14799, 14927, 17935, 19663, 22287, 24591, 24719, 32079, 44239, 45135, 50575, 52751, 54095, 56655, 57231, 58959, 63887, 68495, 69071, 235535, 309519, 346511, 383503, 422671, 432463, 461839, 752271, 754511, 755599, 835215, 975375, 1002255, 1012367, 1051535, 1085775, 1086351, 1088527, 1090703, 1129999, 1169295, 1169359, 1169487, 1252815, 1400207, 1400783, 8799183, 10371343, 14366479, 14458959, 14532943, 14773391, 16456527, 17288847, 17917711, 19460495, 20118735, 20747599, 20880335, 21468943, 21882511, 22134799, 22467151, 22467727, 22948623, 23263055, 354045519]
def tgB16 : List Nat := [4944, 5072, 7888, 8976, 24592, 25296, 27472, 29648, 29776, 32080, 44240, 44880, 47056, 48272, 49360, 50576, 56656, 64464, 66640, 68816, 68944, 69072, 230928, 245072, 270224, 456912, 476816, 496400, 506192, 545360, 584656, 623952, 752272, 859792, 873936, 910928, 918736, 918800, 938384, 1058896, 1085776, 1105680, 1135056, 1144848, 1169296, 1169360, 1169488, 1169872, 1172048, 1174224, 1213520, 1252816, 1336336, 7310544, 10140432, 14856912, 14950480, 15952528, 16036304, 16114640, 16540048, 17372368, 18630096, 20629840, 21774416, 22403280, 22467152, 22550672, 23135504, 23346576, 247222160, 375510416, 402237136]
def tgB17 : List Nat := [17, 1105, 1169, 3281, 3473, 4625, 4945, 5073, 5457, 7633, 15249, 16337, 18513, 19665, 24593, 27217, 29649, 32081, 32657, 34833, 37009, 39313, 44241, 44625, 49233, 53329, 54417, 55505, 56657, 57809, 58961, 63889, 64209, 68817, 68945, 69073, 69649, 74001, 76305, 78609, 180625, 199121, 217617, 270225, 310097, 437393, 476561, 584657, 589713, 628881, 668177, 752273, 756177, 864977, 884561, 904145, 1002257, 1027089, 1086353, 1130001, 1169297, 1169361, 1169489, 1218577, 1252817, 1253393, 1255569, 1257745, 1297041, 1336337, 7394065, 11796113, 13196369, 14367057, 14533521, 14940433, 15034001, 16036049, 17289425, 17455889, 18713617, 19379473, 20713361, 21469521, 22049553, 22135377, 23744529, 23887057, 354212561, 407666001]
def tgB18 : List Nat := [18, 4946, 5074, 5202, 8466, 9554, 24786, 28050, 29778, 32082, 42194, 44242, 44370, 45458, 48850, 56658, 63954, 65042, 73746, 78610, 79186, 81362, 245650, 282642, 319634, 417618, 437266, 476562, 597074, 668178, 673234, 712402, 751698, 751826, 752274, 752658, 752850, 911506, 920210, 985490, 1006162, 1026834, 1085778, 1105426, 1169490, 1225938, 1252818, 1262930, 1302098, 1336338, 1336914, 1339090, 1341266, 1380562, 7477586, 13279890, 16119570, 17455890, 17539410, 18797138, 19426002, 20128850, 21464914, 22052434, 22884754, 226007826, 354296082]
def tgB19 : List Nat := [19, 1747, 2771, 4051, 4947, 5075, 5203, 6035, 10387, 12563, 14739, 14995, 19091, 20243, 34451, 39315, 41939, 44243, 44371, 45203, 51731, 53907, 54163, 56659, 58387, 70227, 76307, 76883, 78611, 167059, 329171, 366163, 403155, 432531, 442323, 461907, 471699, 481491, 501139, 680595, 752275, 754579, 835219, 995027, 1086931, 1090771, 1110355, 1149651, 1169299, 1169491, 1253395, 1336339, 1346451, 1385619, 8818835, 13363411, 14478611, 14700563, 16050771, 17622931, 17937363, 19460563, 20138387, 20212371, 22135955, 22968275, 23597139, 226091347, 354379603]
def tgB20 : List Nat := [20, 340, 4948, 5076, 5204, 5780, 9044, 10132, 12436, 14740, 28628, 44244, 44372, 44948, 46036, 49300, 49428, 51732, 56660, 65620, 70228, 172244, 211412, 289876, 476564, 525844, 545428, 565012, 584660, 604308, 643604, 751700, 752276, 753428, 754324, 838100, 840276, 879444, 912084, 918740, 918868, 958036, 1144916, 1154708, 1169492, 1174292, 1193876, 1233172, 1252820, 1392980, 7330196, 13446932, 14950548, 16286612, 17455892, 17622932, 17706452, 18649748, 20963924, 22219476, 23680660, 226174868, 252901588, 274282964]
def tgB21 : List Nat := [21, 2325, 3349, 4629, 5077, 5205, 5781, 7701, 9877, 14741, 15317, 17493, 19669, 34901, 35989, 39317, 44245, 44373, 44693, 46869, 49173, 49301, 51733, 52309, 54485, 56661, 58965, 74069, 75157, 77461, 78613, 181781, 200277, 218773, 237269, 255765, 289877, 329749, 334101, 437461, 476629, 496213, 628949, 648533, 668181, 752277, 835221, 837845, 884629, 904213, 918741, 921621, 1002261, 1087509, 1105493, 1149653, 1169493, 1253973, 1257813, 1277397, 1316693, 1336341, 14368213, 14867605, 15034069, 16036117, 17475541, 17789973, 19047701, 20046485, 20713429, 22136533, 22302997, 22383637, 22968853, 23135317, 322474581, 343855957, 402654741]
def tgB22 : List Nat := [22, 918, 5078, 5206, 5270, 6358, 9622, 12438, 13014, 14742, 19670, 24854, 29206, 44246, 44374, 44438, 46614, 49430, 51734, 61846, 64022, 66198, 265302, 302294, 339286, 378454, 417622, 456918, 496214, 712470, 732054, 751702, 751894, 752278, 752726, 754006, 912662, 918742, 920278, 921366, 931158, 1002262, 1005142, 1006230, 1007318, 1026902, 1046486, 1085782, 1125078, 1169494, 1341334, 1360918, 1400214, 14451734, 16119638, 16453654, 17789974, 17873494, 19131222, 21017814, 21798998, 22386518, 23135318, 23847702, 381356886]
def tgB23 : List Nat := [23, 2839, 2903, 5079, 5207, 6359, 12631, 20247, 22423, 24599, 24727, 24855, 39895, 44247, 44375, 45271, 54103, 54231, 58967, 61591, 63895, 64023, 71383, 186711, 256343, 265303, 348823, 385815, 432599, 452183, 461975, 471767, 501143, 752279, 835223, 1002263, 1004887, 1014679, 1088087, 1088663, 1090839, 1130007, 1169303, 1169495, 1254551, 4436439, 7266327, 8838487, 10410647, 14498263, 14535255, 15034647, 16070423, 16203159, 17790551, 17873495, 17957015, 19460631, 20158039, 20786903, 20880471, 21730199, 22137111, 22383639, 22470039, 23616791, 279878871, 370749719]
def tgB24 : List Nat := [24, 408, 5016, 5080, 5208, 5848, 10200, 11288, 13592, 14744, 14808, 19672, 19992, 24600, 24728, 24856, 25432, 29784, 32088, 34392, 44248, 44376, 47192, 63896, 64600, 66776, 68952, 69080, 71384, 173400, 191896, 265880, 309528, 339864, 348824, 432344, 496216, 506328, 545496, 584664, 623960, 663256, 752280, 754392, 754584, 840344, 859928, 899096, 913240, 918744, 918936, 977688, 1085784, 1088408, 1144984, 1169496, 1172184, 1174360, 1213528, 1252824, 7349848, 10179736, 14951704, 16286680, 17288856, 17957016, 18040536, 18669400, 19298264, 21499288, 22442584, 22467160, 22553560, 23135320, 23302360, 279962392, 322725144, 381523928]
def tgB25 : List Nat := [25, 153, 3417, 3481, 5081, 5209, 6937, 7769, 19737, 24857, 29529, 34393, 34969, 37145, 39321, 44249, 44377, 44761, 46937, 49241, 49369, 54553, 55641, 58969, 63897, 66521, 68953, 71385, 71961, 74137, 76313, 78617, 201433, 219929, 238425, 256921, 275417, 309529, 432345, 437529, 476697, 515865, 589849, 629017, 668185, 752281, 835801, 904281, 941273, 1002265, 1088665, 1105561, 1169305, 1169497, 1171929, 1252825, 1255129, 1255705, 1257881, 1297049, 1336345, 7433369, 11835417, 13196505, 14369369, 16036185, 17288857, 18752921, 19209881, 19381785, 20047641, 20713497, 22049561, 22137689, 23154969, 23469401, 23887193, 328154009, 349535385, 408334169]
def tgB26 : List Nat := [26, 154, 986, 5082, 5210, 5338, 7514, 24858, 26010, 32090, 32666, 34394, 39322, 44250, 44378, 44506, 47770, 64090, 67354, 69082, 71386, 81498, 192474, 284954, 321946, 340442, 358938, 437274, 476570, 599386, 636378, 673370, 712538, 751706, 751962, 752282, 752794, 755162, 919322, 920346, 950810, 1026970, 1085786, 1105434, 1144730, 1252826, 1255450, 1265242, 1302234, 1336346, 1339226, 1341402, 1380570, 8774618, 16119706, 17455898, 18836442, 19465306, 20131162, 22133082, 23469402, 23552922, 280129434, 328237530]
def tgB27 : List Nat := [27, 155, 731, 4059, 5083, 5211, 7515, 12699, 24859, 26011, 39899, 42075, 44251, 44379, 44507, 45339, 54043, 54299, 59547, 73755, 78619, 81243, 167195, 202011, 206363, 405467, 432347, 471835, 481627, 520795, 590427, 599387, 682907, 719899, 751707, 752283, 835227, 1002843, 1006043, 1089243, 1110491, 1130075, 1149659, 1169307, 1255707, 1336347, 1338971, 1348763, 4456091, 7285979, 8858139, 12945755, 14517915, 16090075, 20177691, 20214683, 20714075, 23469403, 23469979, 23552923, 23636443, 280212955, 328321051, 376429147]
def tgB28 : List Nat := [28, 156, 476, 2652, 5084, 5212, 5916, 7516, 8092, 10268, 12444, 14748, 14876, 24860, 29852, 30940, 33244, 34396, 39324, 39644, 44252, 44380, 44508, 45084, 48348, 49436, 51740, 54044, 67932, 174556, 193052, 211548, 285532, 329180, 432412, 451996, 525980, 565148, 643612, 673948, 682908, 751708, 752284, 754460, 755740, 835228, 840412, 859996, 879580, 918748, 919004, 997340, 1086364, 1105436, 1213596, 1233180, 1252828, 1302812, 7369500, 8941660, 10199388, 13029276, 17622940, 18689052, 19003484, 19460444, 20631132, 22968284, 23636444, 23719964, 280296476, 328404572, 376512668]
def tgB29 : List Nat := [29, 157, 1309, 4637, 5213, 5789, 7517, 8093, 17629, 19805, 24861, 39389, 44381, 44509, 45085, 47005, 49181, 49309, 54045, 54621, 56797, 58973, 74205, 75293, 78621, 202589, 221085, 239581, 258077, 295069, 329181, 334237, 451997, 476765, 591005, 609501, 751709, 752029, 835229, 835805, 837981, 849949, 918749, 923933, 960925, 1002269, 1089821, 1105629, 1144797, 1169885, 1256285, 1297117, 1316701, 1336349, 7453021, 8710749, 12946333, 13029277, 13112797, 16036253, 17514845, 18875933, 20048797, 21715613, 22383645, 22968285, 23552925, 23803485, 280379997, 355214813]
def tgB30 : List Nat := [30, 158, 1054, 3230, 5214, 5406, 7582, 9886, 10846, 14750, 15326, 17374, 19678, 19806, 24862, 27166, 44382, 44510, 44574, 45662, 48926, 49182, 51742, 52318, 54046, 54622, 58974, 64158, 68510, 193630, 304606, 341598, 378590, 417758, 437342, 496222, 674526, 693022, 751710, 751774, 752862, 756318, 835230, 835550, 919326, 920414, 921502, 933470, 970462, 1002270, 1007454, 1027038, 1046622, 1085790, 1125086, 1164382, 1253406, 1303390, 1380638, 1400222, 13029854, 13112798, 13196318, 14454046, 16453790, 17789982, 19170526, 21799134, 23135326, 23469406, 23803486, 23887006, 221664734, 280463518, 328571614, 376679710]
def tgB31 : List Nat := [31, 159, 1887, 5215, 6367, 8671, 19679, 20383, 24735, 24863, 27167, 44383, 44511, 45663, 59551, 61727, 63903, 64031, 64159, 79199, 203167, 226015, 265311, 295647, 304607, 388127, 451999, 471903, 491487, 501279, 540447, 619039, 751711, 751775, 752607, 835231, 835295, 854879, 918751, 919071, 924511, 933471, 1002847, 1005023, 1006111, 1016991, 1053983, 1085791, 1090399, 1130143, 1169311, 1256863, 1336927, 4475743, 7305631, 13113375, 13196319, 13279839, 15869279, 16109727, 17205343, 18625183, 20197343, 20826207, 21769503, 22216671, 23803487, 23804063, 23970527, 328655135, 376763231, 382108575]
def tgB32 : List Nat := [32, 160, 544, 2720, 5152, 5216, 5984, 10336, 11424, 12512, 14752, 14944, 15904, 19680, 22304, 24736, 24864, 27168, 27744, 29920, 32096, 34400, 44384, 44512, 45152, 49504, 50592, 52896, 54048, 54112, 55200, 58976, 59296, 63904, 64032, 64160, 64736, 69088, 71392, 73696, 175712, 194208, 212704, 231200, 265312, 305184, 348832, 379168, 388128, 432480, 471648, 508640, 545632, 584800, 663264, 751712, 753440, 754528, 835232, 860064, 879648, 899232, 918816, 1002272, 1002592, 1008032, 1016992, 1086368, 1088544, 1100512, 1125088, 1169312, 1174496, 1213664, 1252832, 1303968, 11791200, 13196320, 13363360, 14621088, 15952800, 18708704, 19337568, 19460512, 21538592, 22167456, 22300192, 23302368, 328738656, 376846752]
def tgB33 : List Nat := [33, 161, 289, 2465, 5217, 6945, 9249, 19873, 24865, 27169, 37281, 39457, 44385, 44513, 46241, 47073, 49377, 59041, 68833, 73697, 74273, 76449, 78625, 203745, 240737, 277729, 296225, 314721, 432353, 471649, 476833, 555169, 592161, 629153, 668321, 751713, 835233, 918817, 925089, 943585, 980577, 1002337, 1085793, 1086113, 1100513, 1105697, 1144865, 1169889, 1172065, 1184033, 1252833, 1257441, 1258017, 1297185, 1336353, 8730401, 11560289, 13196321, 13279841, 13280417, 13363361, 13446881, 14704609, 17959905, 18625761, 18792225, 19421089, 22049697, 23194273, 23823137, 23887009, 23970529, 23971105, 248642017, 376930273]
def tgB34 : List Nat := [162, 290, 1122, 3298, 5218, 5474, 7650, 9826, 12002, 15330, 16482, 24866, 29538, 34402, 37026, 39330, 39458, 44386, 44514, 44642, 46818, 49250, 55778, 64738, 65314, 71394, 71970, 73698, 78626, 194786, 231778, 324258, 361250, 379746, 398242, 427618, 437410, 476578, 515874, 555170, 638690, 675682, 712674, 751714, 751842, 754018, 835234, 990114, 1008610, 1027106, 1085858, 1086946, 1105442, 1144738, 1169314, 1169634, 1253410, 1255586, 1267554, 1304546, 1336354, 1341538, 1380706, 8813922, 13363362, 13446882, 14473698, 14788130, 15786914, 16036066, 16045858, 16453858, 18709282, 18875746, 19504610, 20133474, 20799330, 21465186, 22133218, 23469410, 227344162, 377013794]
def tgB35 : List Nat := [35, 163, 3043, 5219, 7523, 9827, 24867, 39331, 40035, 44387, 44515, 46819, 65315, 79203, 81379, 167331, 204323, 241315, 245667, 284963, 471651, 520931, 560099, 599395, 629731, 638691, 722211, 751715, 751843, 752675, 835235, 835363, 870179, 874531, 920227, 953123, 1006179, 1026851, 1149795, 1169379, 1252835, 1253155, 1258595, 1267555, 1336931, 1339107, 1351075, 1388067, 4495395, 7325283, 8897443, 13196323, 13446883, 13447459, 14871651, 15814947, 15870435, 17539427, 18626339, 18644835, 18792803, 18875747, 18959267, 20045091, 20216995, 20845859, 21548707, 22884771, 296917155, 355715939]
def tgB36 : List Nat := [36, 164, 868, 2788, 4964, 6052, 9828, 10404, 12580, 14756, 15012, 17060, 24868, 29988, 31076, 34404, 39332, 41956, 44388, 44516, 45220, 46820, 47396, 49572, 51748, 54052, 54180, 56356, 65316, 69156, 70244, 72548, 73700, 78628, 78948, 167076, 176868, 195364, 213860, 232356, 250852, 284964, 324836, 432548, 471716, 491300, 682916, 713252, 722212, 751716, 751844, 752420, 754596, 835236, 835364, 842724, 879716, 899300, 918884, 1087524, 1144740, 1194148, 1252900, 1305124, 1336356, 1336676, 1342116, 1351076, 7408804, 13279844, 15953956, 17470628, 18728356, 18875748, 19042788, 19460580, 20300516, 21465764, 21558244, 21632228, 227511204]
def tgB37 : List Nat := [37, 165, 357, 1445, 3621, 4965, 5797, 7525, 8101, 9829, 10149, 14757, 19941, 24869, 39525, 44517, 45093, 46821, 47397, 56933, 59109, 78693, 204901, 241893, 260389, 297381, 334373, 452005, 491301, 630309, 648805, 751717, 751845, 754341, 835237, 835941, 870757, 889253, 918757, 918885, 926245, 963237, 1000229, 1002405, 1120165, 1144933, 1259173, 1277669, 1336421, 7492325, 8750053, 13029285, 13363365, 15981989, 16370405, 18626917, 18811877, 18875749, 18959269, 18959845, 19042789, 19126309, 20069605, 20212133, 22383781, 23639333, 275702821, 345192293, 355882981, 403991077]
def tgB38 : List Nat := [38, 166, 294, 1446, 3366, 7718, 13158, 15334, 17510, 17638, 19686, 19814, 19942, 24870, 34982, 44518, 44710, 46886, 49190, 49318, 50150, 54054, 54630, 56678, 56934, 58982, 59110, 65894, 66470, 181798, 195942, 232934, 251430, 260390, 334118, 343910, 380902, 437478, 447270, 457062, 476646, 713830, 732326, 751718, 751846, 751910, 752998, 755174, 835238, 837862, 918758, 919462, 1002278, 1002406, 1009766, 1046758, 1085926, 1088102, 1105510, 1125094, 1164390, 1305702, 1342694, 1361190, 4431526, 13029286, 13112806, 13446886, 14493350, 15788070, 16036134, 16065510, 16453926, 17789990, 19042790, 19209830, 20467558, 21466342, 22133286, 23803494, 227678246, 254404966, 323894438, 382693222]
def tgB39 : List Nat := [39, 167, 935, 4199, 5287, 6375, 8679, 9831, 14759, 15079, 19687, 19815, 19943, 20519, 24871, 27175, 29479, 44519, 45671, 47975, 58983, 59687, 64039, 64167, 66471, 168487, 205479, 242471, 260391, 260967, 304615, 334951, 343911, 427431, 491303, 501415, 540583, 579751, 619047, 658343, 751719, 751847, 751911, 752743, 835239, 835431, 855015, 871335, 894183, 918759, 920295, 921383, 933479, 963815, 972775, 1002279, 1002983, 1006247, 1026919, 1056295, 1085799, 1085927, 1169447, 7344935, 13196327, 14576871, 15871591, 16149031, 16204519, 16370983, 17873511, 18627495, 18664487, 19126311, 19126887, 19209831, 19293351, 20379175, 20865511, 23218855, 254488487, 275869863, 302596583, 382776743, 393467431]
def tgB40 : List Nat := [40, 168, 872, 2024, 2856, 12648, 13736, 14824, 15912, 18216, 24616, 29480, 30056, 32232, 34408, 44520, 45288, 49640, 50728, 54056, 54248, 55208, 57512, 58984, 61608, 64040, 66472, 67048, 69224, 71400, 73704, 196520, 215016, 233512, 260392, 270504, 304616, 348840, 427432, 432616, 471784, 501160, 510952, 547944, 584936, 751720, 751848, 753576, 755752, 835240, 899368, 918952, 936360, 1002280, 1004904, 1017000, 1047336, 1056296, 1085800, 1086504, 1088680, 1139816, 1164392, 1169320, 1169448, 1176808, 1213800, 1252968, 1306280, 11830504, 15955112, 16288040, 17957032, 19062440, 19209832, 19293352, 19376872, 19460648, 21466920, 22206760, 22300328, 23150056, 23803496, 254572008, 302680104, 372169576]
def tgB41 : List Nat := [41, 169, 425, 2601, 4777, 5033, 5865, 6953, 9257, 10217, 14825, 21097, 25449, 27177, 27753, 29481, 34409, 39593, 44521, 46249, 48553, 59177, 64169, 66473, 76585, 78761, 206057, 243049, 260393, 280041, 317033, 335529, 354025, 422569, 432361, 471657, 594473, 631465, 668457, 751721, 751849, 754409, 835241, 871913, 918953, 945897, 964393, 982889, 1002473, 1085801, 1088425, 1100521, 1139817, 1145001, 1169321, 1170025, 1223337, 1252841, 1252969, 1260329, 1297321, 1336489, 5939817, 8769705, 11599593, 13363369, 16316073, 18628073, 18708713, 19145961, 19293929, 19376873, 19460393, 20089257, 20546217, 20718121, 22049833, 22919145, 23862441, 23887017, 23973417]
def tgB42 : List Nat := [42, 1450, 2602, 3434, 7786, 14314, 16490, 18794, 21098, 34986, 37162, 39338, 39466, 39594, 44522, 44778, 46954, 49130, 49258, 49386, 51306, 54634, 55786, 58090, 66474, 67050, 68842, 73706, 76330, 78634, 78762, 201450, 234090, 260394, 280042, 400554, 427434, 466922, 476714, 506090, 515882, 555178, 585514, 594474, 668202, 677994, 714986, 751722, 751850, 751978, 754154, 756330, 835242, 1047914, 1066410, 1085994, 1089258, 1105578, 1144746, 1169322, 1171946, 1184042, 1223338, 1252842, 1253546, 1306858, 1336362, 1336490, 1343850, 1380842, 7281066, 10110954, 13446890, 14513002, 14616362, 14827434, 15789226, 16036202, 16085162, 17456042, 17790058, 18708714, 19293354, 19460394, 19543914, 20172778, 20629738, 20801642, 21467498, 22133354, 23469418, 254739050, 302847146, 329573866, 350955242]
def tgB43 : List Nat := [43, 171, 1003, 5355, 6443, 7531, 9835, 24939, 26027, 28331, 29483, 34411, 34731, 39339, 39467, 39595, 40171, 44523, 46827, 49131, 66475, 78635, 79339, 188139, 243627, 260395, 280043, 280619, 324267, 437291, 447083, 502571, 560235, 589611, 599403, 638699, 669035, 677995, 751723, 751851, 751979, 752811, 835243, 835499, 855083, 872491, 874667, 909483, 913835, 920363, 992427, 1026987, 1100523, 1169515, 1252843, 1255467, 1267563, 1297899, 1306859, 1336363, 1337067, 1390379, 7364587, 8936747, 10194475, 14596523, 14910955, 15854251, 16168683, 16483115, 16538603, 17539563, 17873579, 18628651, 18684139, 18875755, 19209835, 19460971, 19543915, 20045227, 20256299, 20713259, 21551019, 22050411, 23552939, 254822571, 281549291, 302930667, 329657387, 351038763, 399146859]
def tgB44 : List Nat := [44, 172, 2028, 3180, 12716, 14892, 17068, 19372, 34476, 44268, 45356, 49132, 49708, 51884, 54060, 54316, 56364, 58668, 66476, 67628, 69292, 70380, 73708, 78636, 81260, 167212, 216172, 234668, 253164, 260396, 280044, 290156, 324268, 447084, 471852, 567596, 673132, 682924, 722220, 751724, 751852, 751980, 752556, 754732, 835244, 835372, 835500, 845036, 882028, 919020, 956012, 1006060, 1089836, 1253036, 1336364, 1338988, 1351084, 1381420, 1390380, 7448108, 10277996, 12945772, 14365612, 16252204, 17509932, 17957100, 18767660, 19396524, 19543916, 21468076, 21634540, 22133932, 23636460, 303014188, 329740908, 351122284, 399230380]
def tgB45 : List Nat := [45, 173, 493, 2669, 3757, 4973, 5101, 5933, 7021, 8109, 9837, 10285, 12461, 14765, 14893, 22253, 26605, 40749, 45101, 46829, 47405, 49133, 54061, 59245, 66477, 78829, 244205, 260397, 280045, 299693, 336685, 373677, 432429, 491309, 669613, 751853, 754477, 835245, 835373, 835501, 836077, 873069, 910061, 918765, 918893, 919021, 928557, 965549, 1002541, 1120173, 1159469, 1298477, 1316973, 1336557, 5959469, 11619245, 14449133, 16021293, 16335725, 16372717, 18040621, 18629229, 18851181, 19042797, 19460461, 19480045, 20108909, 20212269, 20880301, 22383917, 303097709, 329824429, 356551149, 377932525, 399313901]
def tgB46 : List Nat := [46, 174, 302, 2606, 3758, 14766, 14894, 15470, 17646, 19822, 19950, 22254, 40750, 47022, 49326, 52462, 54638, 56814, 56942, 58990, 59118, 59246, 66478, 68206, 74286, 181934, 221102, 235246, 253742, 260398, 280046, 299694, 334254, 383214, 447086, 476782, 486574, 496366, 535534, 614126, 734638, 751854, 753134, 755310, 836078, 849966, 918766, 918894, 919022, 919598, 928558, 1002286, 1002414, 1002542, 1012078, 1049070, 1086062, 1090414, 1105646, 1125230, 1144814, 1164398, 1381998, 1400494, 7300718, 10130606, 10445038, 13112814, 14449134, 14532654, 14847086, 15790382, 16036270, 16104814, 16456238, 17456110, 17790126, 20295790, 20506862, 21468654, 21764590, 22134510, 23135470, 23803502, 329907950, 351289326, 399397422]
def tgB47 : List Nat := [47, 175, 1071, 3247, 5423, 6511, 7599, 8687, 9839, 14767, 14895, 17391, 19823, 22255, 22831, 25007, 27183, 29487, 44591, 45679, 47983, 49135, 49199, 54063, 54383, 58991, 59119, 59247, 59823, 64175, 66479, 68783, 170799, 189295, 207791, 244783, 260399, 280047, 299695, 300271, 337263, 383215, 437359, 466735, 579887, 658351, 751855, 751983, 753135, 836079, 836655, 855151, 873647, 874735, 894319, 910639, 920431, 1002287, 1002415, 1002543, 1003119, 1012079, 1027055, 1085807, 1085935, 1086063, 1095599, 1120175, 1169583, 13196335, 14449711, 14532655, 14616175, 14930607, 16188335, 16539759, 17539631, 17873647, 18629807, 18703791, 19209839, 20379311, 21047343, 21848111, 22218031, 23218991, 223084591, 351372847, 378099567, 399480943, 404826287]
def tgB48 : List Nat := [48, 176, 880, 3184, 4336, 14896, 14960, 18224, 19952, 22256, 32368, 34544, 53040, 54128, 57520, 63920, 66480, 68784, 69360, 71536, 73712, 235824, 260400, 272816, 280048, 299696, 309808, 348976, 388144, 427440, 466736, 471920, 501296, 550256, 587248, 751792, 751856, 752624, 755888, 836080, 836656, 901680, 920176, 975664, 1006128, 1017008, 1085808, 1085936, 1086064, 1086640, 1095600, 1169328, 1169456, 1169584, 1179120, 1216112, 1253104, 13279856, 14616176, 14699696, 15957424, 17289136, 17623152, 18625200, 19101744, 19293360, 20045040, 21469232, 21931632, 22135088, 23189360, 23636528, 223168112, 330074992, 356801712, 383528432, 399564464]
def tgB49 : List Nat := [49, 177, 561, 2737, 4913, 5169, 6001, 8177, 9265, 10353, 10417, 12529, 14897, 14961, 24625, 27761, 29489, 32113, 34417, 34545, 41905, 45169, 48561, 54129, 60401, 64753, 66481, 67057, 68785, 73713, 78897, 245361, 260401, 280049, 299697, 319345, 337841, 356337, 393329, 422705, 432497, 461873, 471665, 633777, 670769, 751857, 752561, 754545, 836081, 874225, 911217, 920177, 985201, 1003697, 1090737, 1100529, 1139825, 1169329, 1169457, 1169585, 1170161, 1252849, 1252977, 1253105, 1262641, 1299633, 1336625, 5979121, 11638897, 13363377, 14468785, 14783217, 16040945, 16355377, 17298673, 17372657, 17706673, 19185265, 19209841, 19376881, 19460529, 20128561, 20546353, 22015153, 22052145, 22958449, 23587313, 23720049, 399647985]
def tgB50 : List Nat := [50, 178, 306, 1458, 3762, 4914, 14898, 18802, 34418, 35122, 39474, 39602, 41906, 47090, 49394, 53618, 58098, 60402, 66482, 74290, 76466, 78642, 78770, 78898, 240754, 260402, 280050, 299698, 319346, 466738, 516018, 545394, 555186, 587826, 594482, 633778, 668338, 717298, 751858, 754290, 756466, 836082, 869618, 918834, 948210, 1003698, 1068722, 1086642, 1087218, 1144882, 1174258, 1184050, 1223346, 1252850, 1252978, 1253106, 1253682, 1262642, 1336370, 1336498, 1336626, 1346162, 1383154, 7320370, 10150258, 13446898, 14616178, 14783218, 14866738, 16124466, 18639922, 19293362, 19379762, 19460402, 20128562, 20212082, 20840946, 21469810, 22135666, 23469554, 330242034, 405076850]
def tgB51 : List Nat := [51, 179, 1139, 3315, 4915, 5491, 7667, 8755, 9843, 14899, 25075, 26163, 28339, 29491, 34419, 37043, 39475, 41907, 42483, 44659, 45747, 46835, 49139, 49267, 64243, 65331, 66483, 67635, 68787, 73715, 74035, 78643, 78771, 78899, 79475, 171955, 190451, 208947, 227443, 260403, 280051, 299699, 319347, 319923, 437427, 476595, 486387, 504883, 628915, 671347, 717299, 751859, 751987, 753139, 754291, 836083, 837811, 874803, 894387, 911795, 913971, 948211, 1087219, 1105459, 1139827, 1170739, 1257779, 1267571, 1306867, 1336371, 1336499, 1336627, 1337203, 1346163, 7403891, 10233779, 14699699, 14866739, 14950259, 16036083, 16522419, 17206771, 17873715, 18875763, 19376883, 19543923, 20128563, 20129139, 20295603, 20713395, 21553331, 22219187, 23553075, 228764019]
def tgB52 : List Nat := [180, 884, 2036, 4340, 4916, 5236, 5492, 9844, 14900, 15028, 19380, 34612, 39604, 41908, 52020, 54196, 58676, 66484, 73780, 255476, 260404, 280052, 292468, 299700, 319348, 329460, 447092, 486388, 683060, 712436, 722228, 751860, 752692, 754292, 754868, 835380, 835508, 836084, 837812, 920244, 921332, 948212, 995316, 1006196, 1026868, 1087220, 1115252, 1170740, 1235764, 1253684, 1254260, 1341300, 1351092, 1390388, 7487412, 10317300, 12945908, 14783220, 15033780, 16291508, 18959284, 19435828, 19460404, 20128564, 20295604, 20379124, 21007988, 21636852, 22136244, 22265716, 22968564, 228847540, 357135796, 378517172]
def tgB53 : List Nat := [181, 2805, 5493, 9333, 9845, 10421, 12597, 14773, 14901, 15029, 24565, 28917, 30069, 44277, 45237, 46325, 49141, 51765, 54069, 54197, 61557, 65909, 66485, 80053, 172533, 176885, 255477, 260405, 280053, 299701, 319349, 338997, 375989, 412981, 432565, 442357, 452149, 471733, 671925, 751989, 753717, 754293, 835381, 836085, 837813, 838389, 912373, 918901, 919029, 921333, 948213, 967861, 1004853, 1120181, 1159477, 1254261, 1337781, 4426613, 5998773, 10400821, 11658549, 14488437, 14866741, 14950837, 16060597, 17318325, 19042805, 19460597, 19519349, 19543925, 20128565, 20212085, 20462645, 20880437, 22978101, 23052085, 228931061]
def tgB54 : List Nat := [182, 374, 2614, 4918, 4982, 5494, 5814, 6070, 9846, 10166, 14774, 14902, 15030, 15606, 19958, 22262, 24566, 54070, 54774, 59126, 59254, 61558, 66486, 80054, 256054, 280054, 299702, 319350, 338998, 422518, 486390, 535670, 574838, 614134, 653430, 754358, 835510, 836086, 837814, 850102, 889270, 918902, 921334, 921910, 948214, 967862, 1002422, 1002550, 1004854, 1051382, 1087798, 1088374, 1144950, 1164534, 1254262, 1337782, 1402806, 7340022, 10169910, 10484342, 13112950, 14449142, 16458550, 17790262, 18659574, 19126326, 20128566, 20295606, 20462646, 20546166, 21489462, 21803894, 22136822, 22432758, 23803638, 229014582, 277122678, 357302838, 405410934]
def tgB55 : List Nat := [183, 3383, 5495, 7735, 9847, 9911, 14903, 19703, 24567, 25143, 27319, 29495, 44727, 45815, 46903, 49143, 49207, 49335, 54071, 56695, 59127, 61559, 62135, 64311, 66487, 68791, 191607, 210103, 228599, 247095, 265591, 280055, 299703, 319351, 339575, 343927, 383223, 422519, 437495, 476663, 506039, 754295, 836087, 838967, 894455, 912951, 914039, 919031, 921335, 931447, 948215, 1002423, 1004855, 1005431, 1051383, 1085943, 1086071, 1088375, 1105527, 1134903, 1159479, 1171895, 5851383, 13196471, 14449143, 16036151, 17207927, 17873783, 19209847, 20128567, 20629687, 21047479, 22516279, 22886199, 23553143, 229098103, 255824823, 325314295, 346695671, 405494455]
def tgB56 : List Nat := [184, 952, 3192, 5304, 5496, 6648, 9848, 14904, 16184, 22264, 22840, 24568, 29496, 34680, 54264, 59256, 61560, 71672, 73848, 275128, 280056, 299704, 312120, 319352, 349112, 417656, 422520, 427448, 466744, 506040, 589560, 751928, 752760, 836088, 920312, 940984, 948216, 1002552, 1004856, 1006264, 1017144, 1026936, 1056312, 1085944, 1088376, 1088952, 1095608, 1134904, 1169464, 1169592, 1171896, 1218424, 1254840, 1255416, 13279992, 14616184, 17291448, 17790840, 19293368, 20128568, 20462648, 20713208, 22137400, 22303864, 22599800, 23857528, 229181624, 277289720, 304016440, 384196600, 405577976]
def tgB57 : List Nat := [185, 2873, 5497, 9849, 12665, 14905, 16185, 30073, 32249, 34425, 34553, 34681, 44217, 45305, 47481, 49721, 54265, 63929, 67065, 68793, 71417, 73721, 73849, 81209, 192185, 196537, 280057, 299705, 319353, 358649, 395641, 422521, 462009, 471801, 501177, 506041, 506617, 510969, 589561, 673081, 754873, 836089, 913529, 948217, 1006009, 1086073, 1088377, 1100665, 1130041, 1139833, 1169465, 1171897, 1172473, 1252985, 1253113, 1255417, 1301945, 1338937, 7276153, 10106041, 11678201, 13363513, 14508089, 16080249, 17337977, 17374969, 17874361, 19376889, 19460665, 20128569, 20546169, 20629689, 20630265, 20796729, 22997753, 23626617, 23720185, 229265145, 304099961, 373589433, 405661497]
def tgB58 : List Nat := [186, 442, 2618, 3770, 4922, 5050, 5498, 5882, 7226, 9850, 10234, 14842, 14906, 20026, 21114, 23418, 24570, 29498, 29818, 34426, 34554, 34682, 35258, 39610, 41914, 44218, 73722, 74426, 78778, 78906, 81210, 183226, 201722, 275706, 299706, 319354, 432378, 442170, 555322, 584698, 589562, 594490, 633786, 673082, 754426, 836090, 850170, 869754, 908922, 918970, 948218, 987514, 1088954, 1095610, 1169594, 1171898, 1184186, 1213562, 1223354, 1252986, 1255418, 1255994, 1301946, 1336506, 1336634, 1338938, 1385466, 7359674, 10189562, 13447034, 14783226, 16163770, 17791418, 18679226, 19460410, 20128570, 20796730, 20880250, 21509114, 22137978, 23469690, 325564858]
def tgB59 : List Nat := [187, 3451, 5499, 7803, 9851, 9979, 14907, 29563, 39355, 44219, 44795, 46971, 48059, 49147, 49275, 49403, 64379, 65467, 67643, 68795, 73723, 76347, 78779, 81211, 81787, 192763, 211259, 229755, 248251, 285243, 299707, 319355, 442171, 476731, 525691, 599675, 668219, 673083, 673659, 678011, 717307, 751995, 754299, 755451, 836091, 840123, 914107, 948219, 951099, 987515, 1105595, 1144763, 1173051, 1253115, 1255419, 1297083, 1302523, 1336507, 1338939, 1339515, 1385467, 11530811, 16036219, 16247291, 17209083, 18875899, 19543931, 20128571, 20713211, 20796731, 20963771, 21592635, 22049595, 22887355, 23553211, 330993723, 352375099]
def tgB60 : List Nat := [1020, 3196, 4348, 4924, 5372, 5500, 7548, 7804, 9852, 9980, 14908, 17340, 35836, 41916, 42492, 44220, 44540, 44796, 49148, 54332, 73916, 78908, 81212, 202300, 294780, 299708, 319356, 331772, 368764, 437308, 486396, 525692, 609212, 683196, 751740, 752828, 835516, 836092, 837820, 920380, 923644, 948220, 960636, 987516, 1027004, 1089532, 1115260, 1154556, 1255996, 1336636, 1338940, 1351228, 1380604, 1390396, 11614332, 16330812, 17292604, 17958460, 18846268, 18959420, 20128572, 20295612, 20629692, 20796732, 20963772, 21047292, 21676156, 22970876, 23470268, 331077244, 400566716]
def tgB61 : List Nat := [5501, 9853, 10557, 14909, 15037, 17341, 35837, 44797, 48637, 49149, 49725, 51901, 54077, 54205, 54333, 63869, 68221, 69373, 193341, 211837, 216189, 255485, 294781, 299709, 319357, 378301, 415293, 442173, 471869, 481661, 491453, 530621, 609213, 692733, 751741, 752573, 754301, 754877, 756029, 835261, 836093, 840701, 845053, 919037, 921341, 923645, 948221, 987517, 1006077, 1007165, 1120317, 1159485, 1303101, 1340093, 7295805, 11697853, 13029565, 14365629, 14527741, 15785469, 16099901, 17357629, 17376125, 17986493, 19376957, 20128573, 20212093, 20796733, 20880253, 20963773, 20964349, 21759677, 22388541, 23017405, 23054397, 23553789, 331160765, 400650237]
def tgB62 : List Nat := [510, 1598, 2686, 4926, 5118, 5502, 5950, 6078, 8382, 9854, 10302, 12478, 14910, 17342, 17918, 20094, 22270, 24574, 39678, 40766, 43070, 44222, 44798, 45118, 45374, 49150, 49470, 54078, 54206, 54334, 54910, 59262, 61566, 63870, 184382, 202878, 221374, 255486, 295358, 319358, 339006, 378302, 432446, 461822, 574974, 653438, 692734, 754494, 837822, 838398, 850238, 869822, 889406, 918782, 948222, 967870, 987518, 1002558, 1004862, 1007166, 1090110, 1090686, 1115262, 1256574, 8951486, 11781374, 13113086, 15868990, 16497854, 17792574, 18698878, 19013310, 19327742, 19460478, 20128574, 20462654, 20796734, 21528766, 21843198, 23470846, 23803774, 331244286]
def tgB63 : List Nat := [5503, 9855, 10047, 11135, 15039, 15615, 17343, 27455, 29631, 44799, 47039, 49151, 49215, 49343, 54911, 59007, 63871, 64447, 66623, 68799, 193919, 230911, 249407, 267903, 304895, 319359, 378879, 383231, 422527, 461823, 476799, 545343, 752063, 753151, 755455, 859775, 918783, 921343, 921919, 933759, 948223, 970751, 987519, 1002303, 1007743, 1012095, 1051391, 1086079, 1088383, 1090687, 1105663, 1144831, 1174207, 1303679, 8720575, 11550463, 11864895, 13030143, 14532671, 15868991, 15952511, 16036287, 17210239, 19209983, 20128575, 20796735, 21715647, 22888511, 245802303, 304601087, 358054527]

def tgBuckets : List (List Nat) := [tgB0, tgB1, tgB2, tgB3, tgB4, tgB5, tgB6, tgB7, tgB8, tgB9, tgB10, tgB11, tgB12, tgB13, tgB14, tgB15, tgB16, tgB17, tgB18, tgB19, tgB20, tgB21, tgB22, tgB23, tgB24, tgB25, tgB26, tgB27, tgB28, tgB29, tgB30, tgB31, tgB32, tgB33, tgB34, tgB35, tgB36, tgB37, tgB38, tgB39, tgB40, tgB41, tgB42, tgB43, tgB44, tgB45, tgB46, tgB47, tgB48, tgB49, tgB50, tgB51, tgB52, tgB53, tgB54, tgB55, tgB56, tgB57, tgB58, tgB59, tgB60, tgB61, tgB62, tgB63]

/-! ## Encoding, decoding, and balanced group lookup -/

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

def encDigit (h : Nat) : Option (Bool × Nat) → Nat
  | none => 0
  | some (false, m) => m + 1
  | some (true, m) => 17 + smaskIdx h m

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

def endCode (e0 e1 e2 e3 : Nat) : Nat :=
  e0 + 17 * (e1 + 17 * (e2 + 17 * e3))

/-! ## Star-word specification and analytic `{0,1,2}` theorem -/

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

private theorem seqStep_mono_of_occ {eAt : Nat → Nat} {h : Nat} (hocc : eAt h != 0)
    (acc : Int) (seq : List Nat) : acc ≤ seqStep eAt h acc seq := by
  unfold seqStep
  dsimp only
  split
  · exact Int.le_refl acc
  · split
    · split <;> omega
    · split
      · next hno hlen =>
        have hne : seq.getLastD 0 ≠ h := by
          intro heq
          rw [heq] at hno
          exact hno hocc
        simp only [Bool.and_eq_true, beq_iff_eq] at hlen
        exact False.elim (hne hlen.2)
      · exact Int.le_refl acc

private theorem foldl_seqStep_nonneg {eAt : Nat → Nat} {h : Nat} (hocc : eAt h != 0)
    (seqs : List (List Nat)) (acc : Int) (hacc : 0 ≤ acc) :
    0 ≤ seqs.foldl (seqStep eAt h) acc := by
  induction seqs generalizing acc with
  | nil => exact hacc
  | cons s ss ih =>
    exact ih _ (Int.le_trans hacc (seqStep_mono_of_occ hocc acc s))

/-- Analytic theorem: whenever heads `0, 1, 2` are all occupied, `starSumSpec ≥ 0`. -/
theorem starSumSpec_nonneg_of_full012 {e0 e1 e2 e3 : Nat}
    (h0 : e0 ≠ 0) (h1 : e1 ≠ 0) (h2 : e2 ≠ 0) :
    0 ≤ starSumSpec e0 e1 e2 e3 := by
  have h0' : (eAt4 e0 e1 e2 e3 0 != 0) = true := bne_iff_ne.mpr h0
  have h1' : (eAt4 e0 e1 e2 e3 1 != 0) = true := bne_iff_ne.mpr h1
  have h2' : (eAt4 e0 e1 e2 e3 2 != 0) = true := bne_iff_ne.mpr h2
  have c0 : 0 ≤ starCoefSpec e0 e1 e2 e3 0 :=
    foldl_seqStep_nonneg h0' allPerms4 0 (Int.le_refl 0)
  have c1 : 0 ≤ starCoefSpec e0 e1 e2 e3 1 :=
    foldl_seqStep_nonneg h1' allPerms4 0 (Int.le_refl 0)
  have c2 : 0 ≤ starCoefSpec e0 e1 e2 e3 2 :=
    foldl_seqStep_nonneg h2' allPerms4 0 (Int.le_refl 0)
  unfold starSumSpec
  exact Int.mul_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg c0 c1) c2)

/-! ## Compact `SeqRec` representation and equivalence to `starSumSpec` -/

structure SeqRec where
  mask : Nat
  hd : Nat
  lst : Nat
  len : Nat
  edges : List (Nat × Nat)
  deriving DecidableEq

def toEdges : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: toEdges (b :: rest)
  | _ => []

def toSeqRec (s : List Nat) : SeqRec :=
  ⟨s.foldl (fun acc x => acc ||| (1 <<< x)) 0, s.headD 0, s.getLastD 0, s.length, toEdges s⟩

def seqsRec64 : List SeqRec := allPerms4.map toSeqRec

def allow (e0 e1 e2 e3 : Nat) (a b : Nat) : Bool :=
  let ea := eAt4 e0 e1 e2 e3 a
  if ea != 0 then (((ea - 1) >>> b) &&& 1) == 0 else hasEdgeC a b

def seqPosRec (o0 o1 o2 o3 : Bool) (k : Nat → Nat → Bool) (r : SeqRec) : Nat :=
  let occ := (if o0 then 1 else 0) + (if o1 then 2 else 0) +
             (if o2 then 4 else 0) + (if o3 then 8 else 0)
  let oLst := match r.lst with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3
  if (occ &&& r.mask) == occ && r.edges.all (fun e => k e.1 e.2) then
    if oLst then (if r.hd < 3 then 1 else 0) else 0
  else 0

def seqNegRec (o0 o1 o2 o3 : Bool) (k : Nat → Nat → Bool) (r : SeqRec) : Nat :=
  let occ := (if o0 then 1 else 0) + (if o1 then 2 else 0) +
             (if o2 then 4 else 0) + (if o3 then 8 else 0)
  let oLst := match r.lst with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3
  if (occ &&& r.mask) == occ && r.edges.all (fun e => k e.1 e.2) then
    if !oLst && r.len >= 2 && r.lst < 3 then 1 else 0
  else 0

private def seqDelta (eAt : Nat → Nat) (s : List Nat) : Int :=
  if !seqValid eAt s then 0
  else
    let hd := s.headD 0
    let lst := s.getLastD 0
    if eAt lst != 0 then (if hd < 3 then 1 else 0)
    else if s.length >= 2 && lst < 3 then -1
    else 0

private theorem getLastD_lt4 : ∀ (s : List Nat), (∀ x ∈ s, x < 4) → s.getLastD 0 < 4
  | [], _ => by decide
  | [a], h => h a (by simp)
  | _ :: b :: bs, h => by
    have hmem : ∀ x ∈ b :: bs, x < 4 := fun x hx => h x (by simp [hx])
    change (b :: bs).getLastD 0 < 4
    exact getLastD_lt4 (b :: bs) hmem

private theorem seqStep_sum3_eq_seqDelta (eAt : Nat → Nat) (s : List Nat)
    (hs : ∀ x ∈ s, x < 4) :
    seqStep eAt 0 0 s + seqStep eAt 1 0 s + seqStep eAt 2 0 s = seqDelta eAt s := by
  unfold seqStep seqDelta
  dsimp only
  cases hval : seqValid eAt s
  · simp
  · cases hocc : (eAt (s.getLastD 0) != 0)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hocc]
      by_cases hlen : s.length ≥ 2
      · have hlenT : decide (s.length ≥ 2) = true := decide_eq_true hlen
        simp only [hlen, ↓reduceIte, hlenT, Bool.true_and]
        have hlt : s.getLastD 0 < 4 := getLastD_lt4 s hs
        rcases (show s.getLastD 0 = 0 ∨ s.getLastD 0 = 1 ∨ s.getLastD 0 = 2 ∨ s.getLastD 0 = 3 by omega)
          with h | h | h | h <;> rw [h] <;> decide
      · have hlenF : decide (s.length ≥ 2) = false := Bool.eq_false_iff.mpr (by simpa using hlen)
        simp [hlen, hlenF]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hocc]
      by_cases hne : s = []
      · subst hne; simp
      · have hhd : s.headD 0 < 4 := by
          cases s with
          | nil => exact absurd rfl hne
          | cons a as => exact hs a (by simp)
        rcases (show s.headD 0 = 0 ∨ s.headD 0 = 1 ∨ s.headD 0 = 2 ∨ s.headD 0 = 3 by omega)
          with h | h | h | h <;> rw [h] <;> decide

private theorem seqStep_eq_add (eAt : Nat → Nat) (h : Nat) (acc : Int) (s : List Nat) :
    seqStep eAt h acc s = acc + seqStep eAt h 0 s := by
  unfold seqStep
  dsimp only
  split
  · omega
  · split
    · split <;> omega
    · split <;> omega

private theorem foldl_seqStep_eq_sum (eAt : Nat → Nat) (h : Nat) (seqs : List (List Nat)) (acc : Int) :
    seqs.foldl (seqStep eAt h) acc = acc + (seqs.map (seqStep eAt h 0)).sum := by
  induction seqs generalizing acc with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, seqStep_eq_add]
    omega

private theorem allPerms4_bounds :
    allPerms4.all (fun s => !s.isEmpty && s.headD 0 < 4 && s.getLastD 0 < 4 && s.all (fun x => x < 4)) = true := by
  decide +kernel

private theorem allPerms4_cov_eq :
    (allPerms4.all fun s =>
      ([false, true].all fun o0 =>
      [false, true].all fun o1 =>
      [false, true].all fun o2 =>
      [false, true].all fun o3 =>
        let occ := (if o0 then 1 else 0) + (if o1 then 2 else 0) +
                   (if o2 then 4 else 0) + (if o3 then 8 else 0)
        ((!o0 || s.contains 0) && (!o1 || s.contains 1) &&
         (!o2 || s.contains 2) && (!o3 || s.contains 3)) ==
        ((occ &&& (toSeqRec s).mask) == occ))) = true := by
  decide +kernel

private theorem checkPairs_eq_all (e0 e1 e2 e3 : Nat) (s : List Nat) :
    seqValid.checkPairs (eAt4 e0 e1 e2 e3) s =
      (toEdges s).all (fun e => allow e0 e1 e2 e3 e.1 e.2) := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [seqValid.checkPairs, toEdges, List.all_cons]
      have ha : (if eAt4 e0 e1 e2 e3 a != 0 then
          (((eAt4 e0 e1 e2 e3 a - 1) >>> b) &&& 1) == 0 else hasEdgeC a b) =
          allow e0 e1 e2 e3 a b := rfl
      rw [ha]
      cases allow e0 e1 e2 e3 a b
      · simp
      · simp [ih]

private theorem seqValid_eAt4 (e0 e1 e2 e3 : Nat) (s : List Nat) :
    seqValid (eAt4 e0 e1 e2 e3) s =
      (((!(e0 != 0) || s.contains 0) && (!(e1 != 0) || s.contains 1) &&
        (!(e2 != 0) || s.contains 2) && (!(e3 != 0) || s.contains 3)) &&
       (toEdges s).all (fun e => allow e0 e1 e2 e3 e.1 e.2)) := by
  unfold seqValid
  rw [checkPairs_eq_all]
  rfl

private theorem seq_sum3_eq_rec (e0 e1 e2 e3 : Nat) (s : List Nat) (hs : s ∈ allPerms4) :
    seqStep (eAt4 e0 e1 e2 e3) 0 0 s + seqStep (eAt4 e0 e1 e2 e3) 1 0 s +
      seqStep (eAt4 e0 e1 e2 e3) 2 0 s =
      (seqPosRec (e0 != 0) (e1 != 0) (e2 != 0) (e3 != 0) (allow e0 e1 e2 e3) (toSeqRec s) : Int) -
      (seqNegRec (e0 != 0) (e1 != 0) (e2 != 0) (e3 != 0) (allow e0 e1 e2 e3) (toSeqRec s) : Int) := by
  have hb := List.all_eq_true.1 allPerms4_bounds s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hhd : s.headD 0 < 4 := hb.1.1.2
  have hlst : s.getLastD 0 < 4 := hb.1.2
  have hcovAll := List.all_eq_true.1 allPerms4_cov_eq s hs
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hcovAll
  have hcov := hcovAll (e0 != 0) (by cases (e0 != 0) <;> simp)
    (e1 != 0) (by cases (e1 != 0) <;> simp)
    (e2 != 0) (by cases (e2 != 0) <;> simp)
    (e3 != 0) (by cases (e3 != 0) <;> simp)
  have hval : seqValid (eAt4 e0 e1 e2 e3) s =
      ((((if e0 != 0 then 1 else 0) + (if e1 != 0 then 2 else 0) +
         (if e2 != 0 then 4 else 0) + (if e3 != 0 then 8 else 0) &&& (toSeqRec s).mask) ==
        ((if e0 != 0 then 1 else 0) + (if e1 != 0 then 2 else 0) +
         (if e2 != 0 then 4 else 0) + (if e3 != 0 then 8 else 0))) &&
       (toSeqRec s).edges.all (fun e => allow e0 e1 e2 e3 e.1 e.2)) := by
    rw [seqValid_eAt4, hcov]
    rfl
  have hoLst : (eAt4 e0 e1 e2 e3 (s.getLastD 0) != 0) =
      (match (toSeqRec s).lst with
       | 0 => (e0 != 0) | 1 => (e1 != 0) | 2 => (e2 != 0) | _ => (e3 != 0)) := by
    change (eAt4 e0 e1 e2 e3 (s.getLastD 0) != 0) = _
    rw [show (toSeqRec s).lst = s.getLastD 0 from rfl]
    rcases (show s.getLastD 0 = 0 ∨ s.getLastD 0 = 1 ∨ s.getLastD 0 = 2 ∨ s.getLastD 0 = 3 by omega)
      with h | h | h | h <;> rw [h] <;> rfl
  unfold seqStep seqPosRec seqNegRec
  dsimp only
  cases hv : seqValid (eAt4 e0 e1 e2 e3) s
  · have hv' : ((((if (e0 != 0) = true then 1 else 0) + (if (e1 != 0) = true then 2 else 0) +
        (if (e2 != 0) = true then 4 else 0) + (if (e3 != 0) = true then 8 else 0) &&&
          (toSeqRec s).mask) ==
        (if (e0 != 0) = true then 1 else 0) + (if (e1 != 0) = true then 2 else 0) +
          (if (e2 != 0) = true then 4 else 0) + (if (e3 != 0) = true then 8 else 0)) &&
        (toSeqRec s).edges.all (fun e => allow e0 e1 e2 e3 e.1 e.2)) = false := by
      have hv2 := hv; rw [hval] at hv2; exact hv2
    simp only [hv, Bool.not_false, ↓reduceIte, hv', Bool.false_eq_true, Int.ofNat_zero, Int.sub_self]
    decide
  · have hv' : ((((if (e0 != 0) = true then 1 else 0) + (if (e1 != 0) = true then 2 else 0) +
        (if (e2 != 0) = true then 4 else 0) + (if (e3 != 0) = true then 8 else 0) &&&
          (toSeqRec s).mask) ==
        (if (e0 != 0) = true then 1 else 0) + (if (e1 != 0) = true then 2 else 0) +
          (if (e2 != 0) = true then 4 else 0) + (if (e3 != 0) = true then 8 else 0)) &&
        (toSeqRec s).edges.all (fun e => allow e0 e1 e2 e3 e.1 e.2)) = true := by
      have hv2 := hv; rw [hval] at hv2; exact hv2
    simp only [hv, Bool.not_true, ↓reduceIte, hv', Bool.false_eq_true, hoLst]
    cases hmatch : (match (toSeqRec s).lst with
        | 0 => e0 != 0 | 1 => e1 != 0 | 2 => e2 != 0 | _ => e3 != 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      rw [show (toSeqRec s).len = s.length from rfl, show (toSeqRec s).lst = s.getLastD 0 from rfl]
      by_cases hlen : s.length ≥ 2
      · have hlenT : decide (s.length ≥ 2) = true := decide_eq_true hlen
        simp only [hlen, ↓reduceIte, hlenT, Bool.true_and]
        rcases (show s.getLastD 0 = 0 ∨ s.getLastD 0 = 1 ∨ s.getLastD 0 = 2 ∨ s.getLastD 0 = 3 by omega)
          with h | h | h | h <;> rw [h] <;> decide
      · have hlenF : decide (s.length ≥ 2) = false := decide_eq_false hlen
        simp only [hlen, ↓reduceIte, hlenF, show decide False = false from rfl, Bool.false_and, Bool.false_eq_true]
        decide
    · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
      rw [show (toSeqRec s).hd = s.headD 0 from rfl]
      rcases (show s.headD 0 = 0 ∨ s.headD 0 = 1 ∨ s.headD 0 = 2 ∨ s.headD 0 = 3 by omega)
        with h | h | h | h <;> rw [h] <;> decide

private theorem list_sum_add3 {α : Type} (xs : List α) (f0 f1 f2 : α → Int) :
    (xs.map f0).sum + (xs.map f1).sum + (xs.map f2).sum =
      (xs.map fun x => f0 x + f1 x + f2 x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem list_sum_sub_int (xs : List (Nat × Nat)) :
    ((xs.map (fun t => (t.1 : Int) - t.2)).sum) =
      ((xs.map Prod.fst).sum : Int) - ((xs.map Prod.snd).sum : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add] at ih ⊢
    omega

theorem starSumSpec_eq_rec (e0 e1 e2 e3 : Nat) :
    starSumSpec e0 e1 e2 e3 =
      36 * ((seqsRec64.map (seqPosRec (e0 != 0) (e1 != 0) (e2 != 0) (e3 != 0) (allow e0 e1 e2 e3))).sum : Int) -
      36 * ((seqsRec64.map (seqNegRec (e0 != 0) (e1 != 0) (e2 != 0) (e3 != 0) (allow e0 e1 e2 e3))).sum : Int) := by
  unfold starSumSpec starCoefSpec
  rw [foldl_seqStep_eq_sum, foldl_seqStep_eq_sum, foldl_seqStep_eq_sum]
  simp only [Int.zero_add]
  have h1 := list_sum_add3 allPerms4
    (seqStep (eAt4 e0 e1 e2 e3) 0 0)
    (seqStep (eAt4 e0 e1 e2 e3) 1 0)
    (seqStep (eAt4 e0 e1 e2 e3) 2 0)
  rw [h1]
  have h2 : (allPerms4.map fun s =>
      seqStep (eAt4 e0 e1 e2 e3) 0 0 s + seqStep (eAt4 e0 e1 e2 e3) 1 0 s +
        seqStep (eAt4 e0 e1 e2 e3) 2 0 s) =
      (allPerms4.map fun s =>
        (seqPosRec (e0 != 0) (e1 != 0) (e2 != 0) (e3 != 0) (allow e0 e1 e2 e3) (toSeqRec s) : Int) -
        (seqNegRec (e0 != 0) (e1 != 0) (e2 != 0) (e3 != 0) (allow e0 e1 e2 e3) (toSeqRec s) : Int)) := by
    refine List.map_congr_left fun s hs => seq_sum3_eq_rec e0 e1 e2 e3 s hs
  rw [h2]
  have h3 := list_sum_sub_int (allPerms4.map fun s =>
    (seqPosRec (e0 != 0) (e1 != 0) (e2 != 0) (e3 != 0) (allow e0 e1 e2 e3) (toSeqRec s),
     seqNegRec (e0 != 0) (e1 != 0) (e2 != 0) (e3 != 0) (allow e0 e1 e2 e3) (toSeqRec s)))
  simp only [List.map_map, Function.comp_def, seqsRec64] at h3 ⊢
  rw [h3]
  omega

private def seqsRec64Lit : List SeqRec := [
  ⟨8, 3, 3, 1, []⟩,
  ⟨4, 2, 2, 1, []⟩,
  ⟨12, 2, 3, 2, [(2, 3)]⟩,
  ⟨12, 3, 2, 2, [(3, 2)]⟩,
  ⟨2, 1, 1, 1, []⟩,
  ⟨10, 1, 3, 2, [(1, 3)]⟩,
  ⟨10, 3, 1, 2, [(3, 1)]⟩,
  ⟨6, 1, 2, 2, [(1, 2)]⟩,
  ⟨6, 2, 1, 2, [(2, 1)]⟩,
  ⟨14, 1, 3, 3, [(1, 2), (2, 3)]⟩,
  ⟨14, 2, 3, 3, [(2, 1), (1, 3)]⟩,
  ⟨14, 2, 1, 3, [(2, 3), (3, 1)]⟩,
  ⟨14, 1, 2, 3, [(1, 3), (3, 2)]⟩,
  ⟨14, 3, 2, 3, [(3, 1), (1, 2)]⟩,
  ⟨14, 3, 1, 3, [(3, 2), (2, 1)]⟩,
  ⟨1, 0, 0, 1, []⟩,
  ⟨9, 0, 3, 2, [(0, 3)]⟩,
  ⟨9, 3, 0, 2, [(3, 0)]⟩,
  ⟨5, 0, 2, 2, [(0, 2)]⟩,
  ⟨5, 2, 0, 2, [(2, 0)]⟩,
  ⟨13, 0, 3, 3, [(0, 2), (2, 3)]⟩,
  ⟨13, 2, 3, 3, [(2, 0), (0, 3)]⟩,
  ⟨13, 2, 0, 3, [(2, 3), (3, 0)]⟩,
  ⟨13, 0, 2, 3, [(0, 3), (3, 2)]⟩,
  ⟨13, 3, 2, 3, [(3, 0), (0, 2)]⟩,
  ⟨13, 3, 0, 3, [(3, 2), (2, 0)]⟩,
  ⟨3, 0, 1, 2, [(0, 1)]⟩,
  ⟨3, 1, 0, 2, [(1, 0)]⟩,
  ⟨11, 0, 3, 3, [(0, 1), (1, 3)]⟩,
  ⟨11, 1, 3, 3, [(1, 0), (0, 3)]⟩,
  ⟨11, 1, 0, 3, [(1, 3), (3, 0)]⟩,
  ⟨11, 0, 1, 3, [(0, 3), (3, 1)]⟩,
  ⟨11, 3, 1, 3, [(3, 0), (0, 1)]⟩,
  ⟨11, 3, 0, 3, [(3, 1), (1, 0)]⟩,
  ⟨7, 0, 2, 3, [(0, 1), (1, 2)]⟩,
  ⟨7, 1, 2, 3, [(1, 0), (0, 2)]⟩,
  ⟨7, 1, 0, 3, [(1, 2), (2, 0)]⟩,
  ⟨7, 0, 1, 3, [(0, 2), (2, 1)]⟩,
  ⟨7, 2, 1, 3, [(2, 0), (0, 1)]⟩,
  ⟨7, 2, 0, 3, [(2, 1), (1, 0)]⟩,
  ⟨15, 0, 3, 4, [(0, 1), (1, 2), (2, 3)]⟩,
  ⟨15, 1, 3, 4, [(1, 0), (0, 2), (2, 3)]⟩,
  ⟨15, 1, 3, 4, [(1, 2), (2, 0), (0, 3)]⟩,
  ⟨15, 1, 0, 4, [(1, 2), (2, 3), (3, 0)]⟩,
  ⟨15, 0, 3, 4, [(0, 2), (2, 1), (1, 3)]⟩,
  ⟨15, 2, 3, 4, [(2, 0), (0, 1), (1, 3)]⟩,
  ⟨15, 2, 3, 4, [(2, 1), (1, 0), (0, 3)]⟩,
  ⟨15, 2, 0, 4, [(2, 1), (1, 3), (3, 0)]⟩,
  ⟨15, 0, 1, 4, [(0, 2), (2, 3), (3, 1)]⟩,
  ⟨15, 2, 1, 4, [(2, 0), (0, 3), (3, 1)]⟩,
  ⟨15, 2, 1, 4, [(2, 3), (3, 0), (0, 1)]⟩,
  ⟨15, 2, 0, 4, [(2, 3), (3, 1), (1, 0)]⟩,
  ⟨15, 0, 2, 4, [(0, 1), (1, 3), (3, 2)]⟩,
  ⟨15, 1, 2, 4, [(1, 0), (0, 3), (3, 2)]⟩,
  ⟨15, 1, 2, 4, [(1, 3), (3, 0), (0, 2)]⟩,
  ⟨15, 1, 0, 4, [(1, 3), (3, 2), (2, 0)]⟩,
  ⟨15, 0, 2, 4, [(0, 3), (3, 1), (1, 2)]⟩,
  ⟨15, 3, 2, 4, [(3, 0), (0, 1), (1, 2)]⟩,
  ⟨15, 3, 2, 4, [(3, 1), (1, 0), (0, 2)]⟩,
  ⟨15, 3, 0, 4, [(3, 1), (1, 2), (2, 0)]⟩,
  ⟨15, 0, 1, 4, [(0, 3), (3, 2), (2, 1)]⟩,
  ⟨15, 3, 1, 4, [(3, 0), (0, 2), (2, 1)]⟩,
  ⟨15, 3, 1, 4, [(3, 2), (2, 0), (0, 1)]⟩,
  ⟨15, 3, 0, 4, [(3, 2), (2, 1), (1, 0)]⟩
]

private theorem seqsRec64_eq_lit : seqsRec64 = seqsRec64Lit := by decide +kernel

private def keepPos (occ : Nat) (r : SeqRec) : Bool :=
  ((occ &&& r.mask) == occ) &&
    r.edges.all (fun e => (((occ >>> e.1) &&& 1) == 1) || hasEdgeC e.1 e.2) &&
    (((occ >>> r.lst) &&& 1) == 1) && (r.hd < 3)

private def keepNeg (occ : Nat) (r : SeqRec) : Bool :=
  ((occ &&& r.mask) == occ) &&
    r.edges.all (fun e => (((occ >>> e.1) &&& 1) == 1) || hasEdgeC e.1 e.2) &&
    (!(((occ >>> r.lst) &&& 1) == 1)) && (r.len >= 2) && (r.lst < 3)

private def edgeTerm (occ : Nat) (k : Nat → Nat → Bool) (r : SeqRec) : Nat :=
  if r.edges.all (fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true) then 1 else 0

private def edgeTerm4 (o0 o1 o2 o3 : Bool) (k : Nat → Nat → Bool) (r : SeqRec) : Nat :=
  if r.edges.all (fun e => if (match e.1 with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3) then k e.1 e.2 else true) then 1 else 0

private theorem edgeTerm_eq_edgeTerm4 (o0 o1 o2 o3 : Bool) (k : Nat → Nat → Bool) (r : SeqRec)
    (he : ∀ e ∈ r.edges, e.1 < 4) :
    let occ := (if o0 then 1 else 0) + (if o1 then 2 else 0) +
               (if o2 then 4 else 0) + (if o3 then 8 else 0)
    edgeTerm occ k r = edgeTerm4 o0 o1 o2 o3 k r := by
  intro occ
  have hb : ∀ u < 4, (((occ >>> u) &&& 1) == 1) =
      (match u with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3) := by
    intro u hu
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl <;>
    cases o0 <;> cases o1 <;> cases o2 <;> cases o3 <;> decide
  unfold edgeTerm edgeTerm4
  have hall : ∀ (l : List (Nat × Nat)), (∀ e ∈ l, e.1 < 4) →
      l.all (fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true) =
      l.all (fun e => if (match e.1 with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3) then k e.1 e.2 else true) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e es ih =>
      intro hle
      change ((if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true) &&
        es.all (fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true)) =
        ((if (match e.1 with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3) then k e.1 e.2 else true) &&
        es.all (fun e => if (match e.1 with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3) then k e.1 e.2 else true))
      rw [ih (fun z hz => hle z (List.mem_cons_of_mem _ hz)), hb e.1 (hle e (by simp))]
  rw [hall r.edges he]

private theorem map_edgeTerm_eq_map_edgeTerm4 (o0 o1 o2 o3 : Bool) (k : Nat → Nat → Bool) (rs : List SeqRec)
    (hrs : ∀ r ∈ rs, ∀ e ∈ r.edges, e.1 < 4) :
    let occ := (if o0 then 1 else 0) + (if o1 then 2 else 0) +
               (if o2 then 4 else 0) + (if o3 then 8 else 0)
    (rs.map (edgeTerm occ k)).sum = (rs.map (edgeTerm4 o0 o1 o2 o3 k)).sum := by
  intro occ
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [edgeTerm_eq_edgeTerm4 o0 o1 o2 o3 k r (hrs r (by simp)),
      ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))]

private theorem seqPosRec_sum_filter (o0 o1 o2 o3 : Bool) (k k_true : Nat → Nat → Bool)
    (rs : List SeqRec)
    (hbd : ∀ r ∈ rs, r.hd < 4 ∧ r.lst < 4 ∧ ∀ e ∈ r.edges, e.1 < 4)
    (hk : ∀ a < 4, ∀ b, k_true a b =
      if ((((if o0 then 1 else 0) + (if o1 then 2 else 0) +
           (if o2 then 4 else 0) + (if o3 then 8 else 0)) >>> a) &&& 1) == 1
      then k a b else hasEdgeC a b) :
    let occ := (if o0 then 1 else 0) + (if o1 then 2 else 0) +
               (if o2 then 4 else 0) + (if o3 then 8 else 0)
    (rs.map (seqPosRec o0 o1 o2 o3 k_true)).sum =
      ((rs.filter (keepPos occ)).map (edgeTerm occ k)).sum := by
  intro occ
  have hb_lst : ∀ u < 4, (((occ >>> u) &&& 1) == 1) =
      (match u with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3) := by
    intro u hu
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl <;>
    cases o0 <;> cases o1 <;> cases o2 <;> cases o3 <;> decide
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hlt := hbd r (by simp)
    have ihr := ih (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
    have hed : r.edges.all (fun e => k_true e.1 e.2) =
        (r.edges.all (fun e => (((occ >>> e.1) &&& 1) == 1) || hasEdgeC e.1 e.2) &&
         r.edges.all (fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true)) := by
      clear ihr
      have hed_l : ∀ (l : List (Nat × Nat)), (∀ e ∈ l, e.1 < 4) →
          l.all (fun e => k_true e.1 e.2) =
          (l.all (fun e => (((occ >>> e.1) &&& 1) == 1) || hasEdgeC e.1 e.2) &&
           l.all (fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons e es ihe =>
          intro hle
          change (k_true e.1 e.2 && es.all (fun e => k_true e.1 e.2)) =
            (((((occ >>> e.1) &&& 1) == 1 || hasEdgeC e.1 e.2) &&
              es.all (fun e => (((occ >>> e.1) &&& 1) == 1) || hasEdgeC e.1 e.2)) &&
             ((if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true) &&
              es.all (fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true)))
          rw [ihe (fun z hz => hle z (List.mem_cons_of_mem _ hz)), hk e.1 (hle e (by simp)) e.2]
          cases (((occ >>> e.1) &&& 1) == 1) <;>
          cases k e.1 e.2 <;>
          cases hasEdgeC e.1 e.2 <;>
          cases (es.all fun e => (((occ >>> e.1) &&& 1) == 1) || hasEdgeC e.1 e.2) <;>
          cases (es.all fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true) <;>
          rfl
      exact hed_l r.edges hlt.2.2
    have hterm : seqPosRec o0 o1 o2 o3 k_true r =
        if keepPos occ r then edgeTerm occ k r else 0 := by
      unfold seqPosRec keepPos edgeTerm
      dsimp only
      change (if (occ &&& r.mask) == occ && r.edges.all (fun e => k_true e.1 e.2) then
          if (match r.lst with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3) then
            if r.hd < 3 then 1 else 0
          else 0
        else 0) = _
      rw [hed, ← hb_lst r.lst hlt.2.1]
      cases ((occ &&& r.mask) == occ) <;>
      cases (r.edges.all fun e => ((occ >>> e.1) &&& 1 == 1) || hasEdgeC e.1 e.2) <;>
      cases (r.edges.all fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true) <;>
      cases (occ >>> r.lst &&& 1 == 1) <;>
      by_cases hlt_hd : r.hd < 3 <;> simp [hlt_hd]
    simp only [List.map_cons, List.sum_cons, List.filter_cons, hterm]
    cases keepPos occ r
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega

private theorem seqNegRec_sum_filter (o0 o1 o2 o3 : Bool) (k k_true : Nat → Nat → Bool)
    (rs : List SeqRec)
    (hbd : ∀ r ∈ rs, r.hd < 4 ∧ r.lst < 4 ∧ ∀ e ∈ r.edges, e.1 < 4)
    (hk : ∀ a < 4, ∀ b, k_true a b =
      if ((((if o0 then 1 else 0) + (if o1 then 2 else 0) +
           (if o2 then 4 else 0) + (if o3 then 8 else 0)) >>> a) &&& 1) == 1
      then k a b else hasEdgeC a b) :
    let occ := (if o0 then 1 else 0) + (if o1 then 2 else 0) +
               (if o2 then 4 else 0) + (if o3 then 8 else 0)
    (rs.map (seqNegRec o0 o1 o2 o3 k_true)).sum =
      ((rs.filter (keepNeg occ)).map (edgeTerm occ k)).sum := by
  intro occ
  have hb_lst : ∀ u < 4, (((occ >>> u) &&& 1) == 1) =
      (match u with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3) := by
    intro u hu
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl <;>
    cases o0 <;> cases o1 <;> cases o2 <;> cases o3 <;> decide
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hlt := hbd r (by simp)
    have ihr := ih (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
    have hed : r.edges.all (fun e => k_true e.1 e.2) =
        (r.edges.all (fun e => (((occ >>> e.1) &&& 1) == 1) || hasEdgeC e.1 e.2) &&
         r.edges.all (fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true)) := by
      clear ihr
      have hed_l : ∀ (l : List (Nat × Nat)), (∀ e ∈ l, e.1 < 4) →
          l.all (fun e => k_true e.1 e.2) =
          (l.all (fun e => (((occ >>> e.1) &&& 1) == 1) || hasEdgeC e.1 e.2) &&
           l.all (fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons e es ihe =>
          intro hle
          change (k_true e.1 e.2 && es.all (fun e => k_true e.1 e.2)) =
            (((((occ >>> e.1) &&& 1) == 1 || hasEdgeC e.1 e.2) &&
              es.all (fun e => (((occ >>> e.1) &&& 1) == 1) || hasEdgeC e.1 e.2)) &&
             ((if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true) &&
              es.all (fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true)))
          rw [ihe (fun z hz => hle z (List.mem_cons_of_mem _ hz)), hk e.1 (hle e (by simp)) e.2]
          cases (((occ >>> e.1) &&& 1) == 1) <;>
          cases k e.1 e.2 <;>
          cases hasEdgeC e.1 e.2 <;>
          cases (es.all fun e => (((occ >>> e.1) &&& 1) == 1) || hasEdgeC e.1 e.2) <;>
          cases (es.all fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true) <;>
          rfl
      exact hed_l r.edges hlt.2.2
    have hterm : seqNegRec o0 o1 o2 o3 k_true r =
        if keepNeg occ r then edgeTerm occ k r else 0 := by
      unfold seqNegRec keepNeg edgeTerm
      dsimp only
      change (if (occ &&& r.mask) == occ && r.edges.all (fun e => k_true e.1 e.2) then
          if !(match r.lst with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3) &&
              decide (r.len ≥ 2) && decide (r.lst < 3) then 1 else 0
        else 0) = _
      rw [hed, ← hb_lst r.lst hlt.2.1]
      cases ((occ &&& r.mask) == occ) <;>
      cases (r.edges.all fun e => ((occ >>> e.1) &&& 1 == 1) || hasEdgeC e.1 e.2) <;>
      cases (r.edges.all fun e => if ((occ >>> e.1) &&& 1) == 1 then k e.1 e.2 else true) <;>
      cases (occ >>> r.lst &&& 1 == 1) <;>
      cases (decide (r.len ≥ 2)) <;> cases (decide (r.lst < 3)) <;> simp
    simp only [List.map_cons, List.sum_cons, List.filter_cons, hterm]
    cases keepNeg occ r
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega

private theorem seqsRec64Lit_bd :
    ∀ r ∈ seqsRec64Lit, r.hd < 4 ∧ r.lst < 4 ∧ ∀ e ∈ r.edges, e.1 < 4 := by
  have hd : (seqsRec64Lit.all fun r => r.hd < 4 && r.lst < 4 && r.edges.all (fun e => e.1 < 4)) = true := by
    decide +kernel
  intro r hr
  have h := List.all_eq_true.1 hd r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def starPos_0 (_e0 _e1 _e2 _e3 : Nat) : Nat := 0
private def starNeg_0 (_e0 _e1 _e2 _e3 : Nat) : Nat := 1 + (1 + (1 + (1 + (1 + (1)))))

private theorem posRecs_0_eq : seqsRec64Lit.filter (keepPos 0) = [] := by
  decide +kernel

private theorem negRecs_0_eq : seqsRec64Lit.filter (keepNeg 0) = [⟨6, 1, 2, 2, [(1, 2)]⟩, ⟨5, 2, 0, 2, [(2, 0)]⟩, ⟨3, 0, 1, 2, [(0, 1)]⟩, ⟨7, 0, 2, 3, [(0, 1), (1, 2)]⟩, ⟨7, 1, 0, 3, [(1, 2), (2, 0)]⟩, ⟨7, 2, 1, 3, [(2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem starPos_0_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqPosRec false false false false (allow e0 e1 e2 e3))).sum =
      starPos_0 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter false false false false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false false false false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if false then 2 else 0) +
      (if false then 4 else 0) + (if false then 8 else 0) = 0 := rfl
  rw [hocc, posRecs_0_eq]
  unfold starPos_0
  rfl

private theorem starNeg_0_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqNegRec false false false false (allow e0 e1 e2 e3))).sum =
      starNeg_0 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter false false false false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false false false false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if false then 2 else 0) +
      (if false then 4 else 0) + (if false then 8 else 0) = 0 := rfl
  rw [hocc, negRecs_0_eq]
  unfold starNeg_0
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_1 (_e0 _e1 _e2 _e3 : Nat) : Nat := 1 + (1 + (1))
private def starNeg_1 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1) = true then 1 else 0))))

private theorem posRecs_1_eq : seqsRec64Lit.filter (keepPos 1) = [⟨1, 0, 0, 1, []⟩, ⟨5, 2, 0, 2, [(2, 0)]⟩, ⟨7, 1, 0, 3, [(1, 2), (2, 0)]⟩] := by
  decide +kernel

private theorem negRecs_1_eq : seqsRec64Lit.filter (keepNeg 1) = [⟨5, 0, 2, 2, [(0, 2)]⟩, ⟨3, 0, 1, 2, [(0, 1)]⟩, ⟨7, 0, 2, 3, [(0, 1), (1, 2)]⟩, ⟨7, 2, 1, 3, [(2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem starPos_1_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqPosRec true false false false (allow e0 e1 e2 e3))).sum =
      starPos_1 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter true false false false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true false false false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if false then 2 else 0) +
      (if false then 4 else 0) + (if false then 8 else 0) = 1 := rfl
  rw [hocc, posRecs_1_eq]
  unfold starPos_1
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_1_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqNegRec true false false false (allow e0 e1 e2 e3))).sum =
      starNeg_1 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter true false false false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true false false false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if false then 2 else 0) +
      (if false then 4 else 0) + (if false then 8 else 0) = 1 := rfl
  rw [hocc, negRecs_1_eq]
  unfold starNeg_1
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_2 (_e0 _e1 _e2 _e3 : Nat) : Nat := 1 + (1 + (1))
private def starNeg_2 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 1 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2) = true then 1 else 0))))

private theorem posRecs_2_eq : seqsRec64Lit.filter (keepPos 2) = [⟨2, 1, 1, 1, []⟩, ⟨3, 0, 1, 2, [(0, 1)]⟩, ⟨7, 2, 1, 3, [(2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem negRecs_2_eq : seqsRec64Lit.filter (keepNeg 2) = [⟨6, 1, 2, 2, [(1, 2)]⟩, ⟨3, 1, 0, 2, [(1, 0)]⟩, ⟨7, 0, 2, 3, [(0, 1), (1, 2)]⟩, ⟨7, 1, 0, 3, [(1, 2), (2, 0)]⟩] := by
  decide +kernel

private theorem starPos_2_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqPosRec false true false false (allow e0 e1 e2 e3))).sum =
      starPos_2 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter false true false false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false true false false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if true then 2 else 0) +
      (if false then 4 else 0) + (if false then 8 else 0) = 2 := rfl
  rw [hocc, posRecs_2_eq]
  unfold starPos_2
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_2_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqNegRec false true false false (allow e0 e1 e2 e3))).sum =
      starNeg_2 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter false true false false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false true false false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if true then 2 else 0) +
      (if false then 4 else 0) + (if false then 8 else 0) = 2 := rfl
  rw [hocc, negRecs_2_eq]
  unfold starNeg_2
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_3 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1) = true then 1 else 0))))
private def starNeg_3 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 1 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 0 2)) = true then 1 else 0))

private theorem posRecs_3_eq : seqsRec64Lit.filter (keepPos 3) = [⟨3, 0, 1, 2, [(0, 1)]⟩, ⟨3, 1, 0, 2, [(1, 0)]⟩, ⟨7, 1, 0, 3, [(1, 2), (2, 0)]⟩, ⟨7, 2, 1, 3, [(2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem negRecs_3_eq : seqsRec64Lit.filter (keepNeg 3) = [⟨7, 0, 2, 3, [(0, 1), (1, 2)]⟩, ⟨7, 1, 2, 3, [(1, 0), (0, 2)]⟩] := by
  decide +kernel

private theorem starPos_3_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqPosRec true true false false (allow e0 e1 e2 e3))).sum =
      starPos_3 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter true true false false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true true false false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if true then 2 else 0) +
      (if false then 4 else 0) + (if false then 8 else 0) = 3 := rfl
  rw [hocc, posRecs_3_eq]
  unfold starPos_3
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_3_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqNegRec true true false false (allow e0 e1 e2 e3))).sum =
      starNeg_3 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter true true false false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true true false false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if true then 2 else 0) +
      (if false then 4 else 0) + (if false then 8 else 0) = 3 := rfl
  rw [hocc, negRecs_3_eq]
  unfold starNeg_3
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_4 (_e0 _e1 _e2 _e3 : Nat) : Nat := 1 + (1 + (1))
private def starNeg_4 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 2 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0) = true then 1 else 0))))

private theorem posRecs_4_eq : seqsRec64Lit.filter (keepPos 4) = [⟨4, 2, 2, 1, []⟩, ⟨6, 1, 2, 2, [(1, 2)]⟩, ⟨7, 0, 2, 3, [(0, 1), (1, 2)]⟩] := by
  decide +kernel

private theorem negRecs_4_eq : seqsRec64Lit.filter (keepNeg 4) = [⟨6, 2, 1, 2, [(2, 1)]⟩, ⟨5, 2, 0, 2, [(2, 0)]⟩, ⟨7, 1, 0, 3, [(1, 2), (2, 0)]⟩, ⟨7, 2, 1, 3, [(2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem starPos_4_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqPosRec false false true false (allow e0 e1 e2 e3))).sum =
      starPos_4 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter false false true false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false false true false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if false then 2 else 0) +
      (if true then 4 else 0) + (if false then 8 else 0) = 4 := rfl
  rw [hocc, posRecs_4_eq]
  unfold starPos_4
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_4_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqNegRec false false true false (allow e0 e1 e2 e3))).sum =
      starNeg_4 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter false false true false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false false true false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if false then 2 else 0) +
      (if true then 4 else 0) + (if false then 8 else 0) = 4 := rfl
  rw [hocc, negRecs_4_eq]
  unfold starNeg_4
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_5 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0) = true then 1 else 0))))
private def starNeg_5 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 2 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 0 1)) = true then 1 else 0))

private theorem posRecs_5_eq : seqsRec64Lit.filter (keepPos 5) = [⟨5, 0, 2, 2, [(0, 2)]⟩, ⟨5, 2, 0, 2, [(2, 0)]⟩, ⟨7, 0, 2, 3, [(0, 1), (1, 2)]⟩, ⟨7, 1, 0, 3, [(1, 2), (2, 0)]⟩] := by
  decide +kernel

private theorem negRecs_5_eq : seqsRec64Lit.filter (keepNeg 5) = [⟨7, 0, 1, 3, [(0, 2), (2, 1)]⟩, ⟨7, 2, 1, 3, [(2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem starPos_5_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqPosRec true false true false (allow e0 e1 e2 e3))).sum =
      starPos_5 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter true false true false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true false true false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if false then 2 else 0) +
      (if true then 4 else 0) + (if false then 8 else 0) = 5 := rfl
  rw [hocc, posRecs_5_eq]
  unfold starPos_5
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_5_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqNegRec true false true false (allow e0 e1 e2 e3))).sum =
      starNeg_5 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter true false true false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true false true false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if false then 2 else 0) +
      (if true then 4 else 0) + (if false then 8 else 0) = 5 := rfl
  rw [hocc, negRecs_5_eq]
  unfold starNeg_5
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_6 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 1 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0) = true then 1 else 0))))
private def starNeg_6 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 2 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 1 0)) = true then 1 else 0))

private theorem posRecs_6_eq : seqsRec64Lit.filter (keepPos 6) = [⟨6, 1, 2, 2, [(1, 2)]⟩, ⟨6, 2, 1, 2, [(2, 1)]⟩, ⟨7, 0, 2, 3, [(0, 1), (1, 2)]⟩, ⟨7, 2, 1, 3, [(2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem negRecs_6_eq : seqsRec64Lit.filter (keepNeg 6) = [⟨7, 1, 0, 3, [(1, 2), (2, 0)]⟩, ⟨7, 2, 0, 3, [(2, 1), (1, 0)]⟩] := by
  decide +kernel

private theorem starPos_6_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqPosRec false true true false (allow e0 e1 e2 e3))).sum =
      starPos_6 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter false true true false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false true true false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if true then 2 else 0) +
      (if true then 4 else 0) + (if false then 8 else 0) = 6 := rfl
  rw [hocc, posRecs_6_eq]
  unfold starPos_6
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_6_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqNegRec false true true false (allow e0 e1 e2 e3))).sum =
      starNeg_6 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter false true true false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false true true false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if true then 2 else 0) +
      (if true then 4 else 0) + (if false then 8 else 0) = 6 := rfl
  rw [hocc, negRecs_6_eq]
  unfold starNeg_6
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_7 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 1 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 0 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 2 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 2 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 0 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 1 0)) = true then 1 else 0))))))
private def starNeg_7 (_e0 _e1 _e2 _e3 : Nat) : Nat := 0

private theorem posRecs_7_eq : seqsRec64Lit.filter (keepPos 7) = [⟨7, 0, 2, 3, [(0, 1), (1, 2)]⟩, ⟨7, 1, 2, 3, [(1, 0), (0, 2)]⟩, ⟨7, 1, 0, 3, [(1, 2), (2, 0)]⟩, ⟨7, 0, 1, 3, [(0, 2), (2, 1)]⟩, ⟨7, 2, 1, 3, [(2, 0), (0, 1)]⟩, ⟨7, 2, 0, 3, [(2, 1), (1, 0)]⟩] := by
  decide +kernel

private theorem negRecs_7_eq : seqsRec64Lit.filter (keepNeg 7) = [] := by
  decide +kernel

private theorem starPos_7_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqPosRec true true true false (allow e0 e1 e2 e3))).sum =
      starPos_7 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter true true true false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true true true false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if true then 2 else 0) +
      (if true then 4 else 0) + (if false then 8 else 0) = 7 := rfl
  rw [hocc, posRecs_7_eq]
  unfold starPos_7
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_7_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = false) :
    (seqsRec64.map (seqNegRec true true true false (allow e0 e1 e2 e3))).sum =
      starNeg_7 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if false then 8 else 0)) >>> 3) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho3]
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter true true true false (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true true true false (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if true then 2 else 0) +
      (if true then 4 else 0) + (if false then 8 else 0) = 7 := rfl
  rw [hocc, negRecs_7_eq]
  unfold starNeg_7
  rfl

private def starPos_8 (_e0 _e1 _e2 _e3 : Nat) : Nat := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1))))))))
private def starNeg_8 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 3 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2) = true then 1 else 0)))))))))))))))))))))

private theorem posRecs_8_eq : seqsRec64Lit.filter (keepPos 8) = [⟨12, 2, 3, 2, [(2, 3)]⟩, ⟨10, 1, 3, 2, [(1, 3)]⟩, ⟨14, 1, 3, 3, [(1, 2), (2, 3)]⟩, ⟨9, 0, 3, 2, [(0, 3)]⟩, ⟨13, 2, 3, 3, [(2, 0), (0, 3)]⟩, ⟨11, 0, 3, 3, [(0, 1), (1, 3)]⟩, ⟨15, 0, 3, 4, [(0, 1), (1, 2), (2, 3)]⟩, ⟨15, 1, 3, 4, [(1, 2), (2, 0), (0, 3)]⟩, ⟨15, 2, 3, 4, [(2, 0), (0, 1), (1, 3)]⟩] := by
  decide +kernel

private theorem negRecs_8_eq : seqsRec64Lit.filter (keepNeg 8) = [⟨12, 3, 2, 2, [(3, 2)]⟩, ⟨10, 3, 1, 2, [(3, 1)]⟩, ⟨14, 2, 1, 3, [(2, 3), (3, 1)]⟩, ⟨14, 1, 2, 3, [(1, 3), (3, 2)]⟩, ⟨14, 3, 2, 3, [(3, 1), (1, 2)]⟩, ⟨9, 3, 0, 2, [(3, 0)]⟩, ⟨13, 2, 0, 3, [(2, 3), (3, 0)]⟩, ⟨13, 0, 2, 3, [(0, 3), (3, 2)]⟩, ⟨13, 3, 0, 3, [(3, 2), (2, 0)]⟩, ⟨11, 1, 0, 3, [(1, 3), (3, 0)]⟩, ⟨11, 0, 1, 3, [(0, 3), (3, 1)]⟩, ⟨11, 3, 1, 3, [(3, 0), (0, 1)]⟩, ⟨15, 1, 0, 4, [(1, 2), (2, 3), (3, 0)]⟩, ⟨15, 2, 1, 4, [(2, 0), (0, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 3), (3, 0), (0, 1)]⟩, ⟨15, 0, 2, 4, [(0, 1), (1, 3), (3, 2)]⟩, ⟨15, 1, 0, 4, [(1, 3), (3, 2), (2, 0)]⟩, ⟨15, 0, 2, 4, [(0, 3), (3, 1), (1, 2)]⟩, ⟨15, 3, 2, 4, [(3, 0), (0, 1), (1, 2)]⟩, ⟨15, 3, 0, 4, [(3, 1), (1, 2), (2, 0)]⟩, ⟨15, 3, 1, 4, [(3, 2), (2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem starPos_8_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqPosRec false false false true (allow e0 e1 e2 e3))).sum =
      starPos_8 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter false false false true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false false false true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if false then 2 else 0) +
      (if false then 4 else 0) + (if true then 8 else 0) = 8 := rfl
  rw [hocc, posRecs_8_eq]
  unfold starPos_8
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_8_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqNegRec false false false true (allow e0 e1 e2 e3))).sum =
      starNeg_8 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter false false false true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false false false true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if false then 2 else 0) +
      (if false then 4 else 0) + (if true then 8 else 0) = 8 := rfl
  rw [hocc, negRecs_8_eq]
  unfold starNeg_8
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_9 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 3) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2) = true then 1 else 0)))))))))))
private def starNeg_9 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 0 1)) = true then 1 else 0))))))))))))

private theorem posRecs_9_eq : seqsRec64Lit.filter (keepPos 9) = [⟨9, 0, 3, 2, [(0, 3)]⟩, ⟨13, 0, 3, 3, [(0, 2), (2, 3)]⟩, ⟨13, 2, 3, 3, [(2, 0), (0, 3)]⟩, ⟨13, 2, 0, 3, [(2, 3), (3, 0)]⟩, ⟨11, 0, 3, 3, [(0, 1), (1, 3)]⟩, ⟨11, 1, 0, 3, [(1, 3), (3, 0)]⟩, ⟨15, 0, 3, 4, [(0, 1), (1, 2), (2, 3)]⟩, ⟨15, 1, 3, 4, [(1, 2), (2, 0), (0, 3)]⟩, ⟨15, 1, 0, 4, [(1, 2), (2, 3), (3, 0)]⟩, ⟨15, 2, 3, 4, [(2, 0), (0, 1), (1, 3)]⟩, ⟨15, 1, 0, 4, [(1, 3), (3, 2), (2, 0)]⟩] := by
  decide +kernel

private theorem negRecs_9_eq : seqsRec64Lit.filter (keepNeg 9) = [⟨13, 0, 2, 3, [(0, 3), (3, 2)]⟩, ⟨13, 3, 2, 3, [(3, 0), (0, 2)]⟩, ⟨11, 0, 1, 3, [(0, 3), (3, 1)]⟩, ⟨11, 3, 1, 3, [(3, 0), (0, 1)]⟩, ⟨15, 0, 1, 4, [(0, 2), (2, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 0), (0, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 3), (3, 0), (0, 1)]⟩, ⟨15, 0, 2, 4, [(0, 1), (1, 3), (3, 2)]⟩, ⟨15, 1, 2, 4, [(1, 3), (3, 0), (0, 2)]⟩, ⟨15, 0, 2, 4, [(0, 3), (3, 1), (1, 2)]⟩, ⟨15, 3, 2, 4, [(3, 0), (0, 1), (1, 2)]⟩, ⟨15, 3, 1, 4, [(3, 2), (2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem starPos_9_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqPosRec true false false true (allow e0 e1 e2 e3))).sum =
      starPos_9 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter true false false true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true false false true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if false then 2 else 0) +
      (if false then 4 else 0) + (if true then 8 else 0) = 9 := rfl
  rw [hocc, posRecs_9_eq]
  unfold starPos_9
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_9_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqNegRec true false false true (allow e0 e1 e2 e3))).sum =
      starNeg_9 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter true false false true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true false false true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if false then 2 else 0) +
      (if false then 4 else 0) + (if true then 8 else 0) = 9 := rfl
  rw [hocc, negRecs_9_eq]
  unfold starNeg_9
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_10 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 1 3) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0) = true then 1 else 0)))))))))))
private def starNeg_10 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 1 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 2)) = true then 1 else 0))))))))))))

private theorem posRecs_10_eq : seqsRec64Lit.filter (keepPos 10) = [⟨10, 1, 3, 2, [(1, 3)]⟩, ⟨14, 1, 3, 3, [(1, 2), (2, 3)]⟩, ⟨14, 2, 1, 3, [(2, 3), (3, 1)]⟩, ⟨11, 0, 3, 3, [(0, 1), (1, 3)]⟩, ⟨11, 1, 3, 3, [(1, 0), (0, 3)]⟩, ⟨11, 0, 1, 3, [(0, 3), (3, 1)]⟩, ⟨15, 0, 3, 4, [(0, 1), (1, 2), (2, 3)]⟩, ⟨15, 1, 3, 4, [(1, 2), (2, 0), (0, 3)]⟩, ⟨15, 2, 3, 4, [(2, 0), (0, 1), (1, 3)]⟩, ⟨15, 2, 1, 4, [(2, 0), (0, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 3), (3, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem negRecs_10_eq : seqsRec64Lit.filter (keepNeg 10) = [⟨14, 1, 2, 3, [(1, 3), (3, 2)]⟩, ⟨14, 3, 2, 3, [(3, 1), (1, 2)]⟩, ⟨11, 1, 0, 3, [(1, 3), (3, 0)]⟩, ⟨11, 3, 0, 3, [(3, 1), (1, 0)]⟩, ⟨15, 1, 0, 4, [(1, 2), (2, 3), (3, 0)]⟩, ⟨15, 2, 0, 4, [(2, 3), (3, 1), (1, 0)]⟩, ⟨15, 0, 2, 4, [(0, 1), (1, 3), (3, 2)]⟩, ⟨15, 1, 2, 4, [(1, 0), (0, 3), (3, 2)]⟩, ⟨15, 1, 0, 4, [(1, 3), (3, 2), (2, 0)]⟩, ⟨15, 0, 2, 4, [(0, 3), (3, 1), (1, 2)]⟩, ⟨15, 3, 2, 4, [(3, 0), (0, 1), (1, 2)]⟩, ⟨15, 3, 0, 4, [(3, 1), (1, 2), (2, 0)]⟩] := by
  decide +kernel

private theorem starPos_10_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqPosRec false true false true (allow e0 e1 e2 e3))).sum =
      starPos_10 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter false true false true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false true false true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if true then 2 else 0) +
      (if false then 4 else 0) + (if true then 8 else 0) = 10 := rfl
  rw [hocc, posRecs_10_eq]
  unfold starPos_10
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_10_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqNegRec false true false true (allow e0 e1 e2 e3))).sum =
      starNeg_10 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter false true false true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false true false true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if true then 2 else 0) +
      (if false then 4 else 0) + (if true then 8 else 0) = 10 := rfl
  rw [hocc, negRecs_10_eq]
  unfold starNeg_10
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_11 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 1 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 0 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 1 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 0 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 0 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 1 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0))))))))))))))
private def starNeg_11 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 2))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 2))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 2))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 2))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 1 2))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 0 2))) = true then 1 else 0))))))

private theorem posRecs_11_eq : seqsRec64Lit.filter (keepPos 11) = [⟨11, 0, 3, 3, [(0, 1), (1, 3)]⟩, ⟨11, 1, 3, 3, [(1, 0), (0, 3)]⟩, ⟨11, 1, 0, 3, [(1, 3), (3, 0)]⟩, ⟨11, 0, 1, 3, [(0, 3), (3, 1)]⟩, ⟨15, 0, 3, 4, [(0, 1), (1, 2), (2, 3)]⟩, ⟨15, 1, 3, 4, [(1, 0), (0, 2), (2, 3)]⟩, ⟨15, 1, 3, 4, [(1, 2), (2, 0), (0, 3)]⟩, ⟨15, 1, 0, 4, [(1, 2), (2, 3), (3, 0)]⟩, ⟨15, 2, 3, 4, [(2, 0), (0, 1), (1, 3)]⟩, ⟨15, 0, 1, 4, [(0, 2), (2, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 0), (0, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 3), (3, 0), (0, 1)]⟩, ⟨15, 2, 0, 4, [(2, 3), (3, 1), (1, 0)]⟩, ⟨15, 1, 0, 4, [(1, 3), (3, 2), (2, 0)]⟩] := by
  decide +kernel

private theorem negRecs_11_eq : seqsRec64Lit.filter (keepNeg 11) = [⟨15, 0, 2, 4, [(0, 1), (1, 3), (3, 2)]⟩, ⟨15, 1, 2, 4, [(1, 0), (0, 3), (3, 2)]⟩, ⟨15, 1, 2, 4, [(1, 3), (3, 0), (0, 2)]⟩, ⟨15, 0, 2, 4, [(0, 3), (3, 1), (1, 2)]⟩, ⟨15, 3, 2, 4, [(3, 0), (0, 1), (1, 2)]⟩, ⟨15, 3, 2, 4, [(3, 1), (1, 0), (0, 2)]⟩] := by
  decide +kernel

private theorem starPos_11_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqPosRec true true false true (allow e0 e1 e2 e3))).sum =
      starPos_11 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter true true false true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true true false true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if true then 2 else 0) +
      (if false then 4 else 0) + (if true then 8 else 0) = 11 := rfl
  rw [hocc, posRecs_11_eq]
  unfold starPos_11
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_11_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = false) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqNegRec true true false true (allow e0 e1 e2 e3))).sum =
      starNeg_11 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho2]
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if false then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter true true false true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true true false true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if true then 2 else 0) +
      (if false then 4 else 0) + (if true then 8 else 0) = 11 := rfl
  rw [hocc, negRecs_11_eq]
  unfold starNeg_11
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_12 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 2 3) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1) = true then 1 else 0)))))))))))
private def starNeg_12 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 2 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 0)) = true then 1 else 0))))))))))))

private theorem posRecs_12_eq : seqsRec64Lit.filter (keepPos 12) = [⟨12, 2, 3, 2, [(2, 3)]⟩, ⟨14, 1, 3, 3, [(1, 2), (2, 3)]⟩, ⟨14, 2, 3, 3, [(2, 1), (1, 3)]⟩, ⟨14, 1, 2, 3, [(1, 3), (3, 2)]⟩, ⟨13, 2, 3, 3, [(2, 0), (0, 3)]⟩, ⟨13, 0, 2, 3, [(0, 3), (3, 2)]⟩, ⟨15, 0, 3, 4, [(0, 1), (1, 2), (2, 3)]⟩, ⟨15, 1, 3, 4, [(1, 2), (2, 0), (0, 3)]⟩, ⟨15, 2, 3, 4, [(2, 0), (0, 1), (1, 3)]⟩, ⟨15, 0, 2, 4, [(0, 1), (1, 3), (3, 2)]⟩, ⟨15, 0, 2, 4, [(0, 3), (3, 1), (1, 2)]⟩] := by
  decide +kernel

private theorem negRecs_12_eq : seqsRec64Lit.filter (keepNeg 12) = [⟨14, 2, 1, 3, [(2, 3), (3, 1)]⟩, ⟨14, 3, 1, 3, [(3, 2), (2, 1)]⟩, ⟨13, 2, 0, 3, [(2, 3), (3, 0)]⟩, ⟨13, 3, 0, 3, [(3, 2), (2, 0)]⟩, ⟨15, 1, 0, 4, [(1, 2), (2, 3), (3, 0)]⟩, ⟨15, 2, 0, 4, [(2, 1), (1, 3), (3, 0)]⟩, ⟨15, 2, 1, 4, [(2, 0), (0, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 3), (3, 0), (0, 1)]⟩, ⟨15, 1, 0, 4, [(1, 3), (3, 2), (2, 0)]⟩, ⟨15, 3, 0, 4, [(3, 1), (1, 2), (2, 0)]⟩, ⟨15, 0, 1, 4, [(0, 3), (3, 2), (2, 1)]⟩, ⟨15, 3, 1, 4, [(3, 2), (2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem starPos_12_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqPosRec false false true true (allow e0 e1 e2 e3))).sum =
      starPos_12 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter false false true true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false false true true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if false then 2 else 0) +
      (if true then 4 else 0) + (if true then 8 else 0) = 12 := rfl
  rw [hocc, posRecs_12_eq]
  unfold starPos_12
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_12_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqNegRec false false true true (allow e0 e1 e2 e3))).sum =
      starNeg_12 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter false false true true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false false true true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if false then 2 else 0) +
      (if true then 4 else 0) + (if true then 8 else 0) = 12 := rfl
  rw [hocc, negRecs_12_eq]
  unfold starNeg_12
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_13 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 2 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 0 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 2 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 0 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 2 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 0 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0))))))))))))))
private def starNeg_13 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 1))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 1))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 1))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 1))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 2 1))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 0 1))) = true then 1 else 0))))))

private theorem posRecs_13_eq : seqsRec64Lit.filter (keepPos 13) = [⟨13, 0, 3, 3, [(0, 2), (2, 3)]⟩, ⟨13, 2, 3, 3, [(2, 0), (0, 3)]⟩, ⟨13, 2, 0, 3, [(2, 3), (3, 0)]⟩, ⟨13, 0, 2, 3, [(0, 3), (3, 2)]⟩, ⟨15, 0, 3, 4, [(0, 1), (1, 2), (2, 3)]⟩, ⟨15, 1, 3, 4, [(1, 2), (2, 0), (0, 3)]⟩, ⟨15, 1, 0, 4, [(1, 2), (2, 3), (3, 0)]⟩, ⟨15, 0, 3, 4, [(0, 2), (2, 1), (1, 3)]⟩, ⟨15, 2, 3, 4, [(2, 0), (0, 1), (1, 3)]⟩, ⟨15, 2, 0, 4, [(2, 1), (1, 3), (3, 0)]⟩, ⟨15, 0, 2, 4, [(0, 1), (1, 3), (3, 2)]⟩, ⟨15, 1, 2, 4, [(1, 3), (3, 0), (0, 2)]⟩, ⟨15, 1, 0, 4, [(1, 3), (3, 2), (2, 0)]⟩, ⟨15, 0, 2, 4, [(0, 3), (3, 1), (1, 2)]⟩] := by
  decide +kernel

private theorem negRecs_13_eq : seqsRec64Lit.filter (keepNeg 13) = [⟨15, 0, 1, 4, [(0, 2), (2, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 0), (0, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 3), (3, 0), (0, 1)]⟩, ⟨15, 0, 1, 4, [(0, 3), (3, 2), (2, 1)]⟩, ⟨15, 3, 1, 4, [(3, 0), (0, 2), (2, 1)]⟩, ⟨15, 3, 1, 4, [(3, 2), (2, 0), (0, 1)]⟩] := by
  decide +kernel

private theorem starPos_13_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqPosRec true false true true (allow e0 e1 e2 e3))).sum =
      starPos_13 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter true false true true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true false true true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if false then 2 else 0) +
      (if true then 4 else 0) + (if true then 8 else 0) = 13 := rfl
  rw [hocc, posRecs_13_eq]
  unfold starPos_13
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_13_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = false)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqNegRec true false true true (allow e0 e1 e2 e3))).sum =
      starNeg_13 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho1]
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if false then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter true false true true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true false true true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if false then 2 else 0) +
      (if true then 4 else 0) + (if true then 8 else 0) = 13 := rfl
  rw [hocc, negRecs_13_eq]
  unfold starNeg_13
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_14 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 2 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 1 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 2 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 2 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 1 3)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 1 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 3 1)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 0)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 3 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 2)) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 1)) = true then 1 else 0))))))))))))))
private def starNeg_14 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 0))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 0))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 0))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 0))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 2 0))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 1 0))) = true then 1 else 0))))))

private theorem posRecs_14_eq : seqsRec64Lit.filter (keepPos 14) = [⟨14, 1, 3, 3, [(1, 2), (2, 3)]⟩, ⟨14, 2, 3, 3, [(2, 1), (1, 3)]⟩, ⟨14, 2, 1, 3, [(2, 3), (3, 1)]⟩, ⟨14, 1, 2, 3, [(1, 3), (3, 2)]⟩, ⟨15, 0, 3, 4, [(0, 1), (1, 2), (2, 3)]⟩, ⟨15, 1, 3, 4, [(1, 2), (2, 0), (0, 3)]⟩, ⟨15, 2, 3, 4, [(2, 0), (0, 1), (1, 3)]⟩, ⟨15, 2, 3, 4, [(2, 1), (1, 0), (0, 3)]⟩, ⟨15, 2, 1, 4, [(2, 0), (0, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 3), (3, 0), (0, 1)]⟩, ⟨15, 0, 2, 4, [(0, 1), (1, 3), (3, 2)]⟩, ⟨15, 1, 2, 4, [(1, 0), (0, 3), (3, 2)]⟩, ⟨15, 0, 2, 4, [(0, 3), (3, 1), (1, 2)]⟩, ⟨15, 0, 1, 4, [(0, 3), (3, 2), (2, 1)]⟩] := by
  decide +kernel

private theorem negRecs_14_eq : seqsRec64Lit.filter (keepNeg 14) = [⟨15, 1, 0, 4, [(1, 2), (2, 3), (3, 0)]⟩, ⟨15, 2, 0, 4, [(2, 1), (1, 3), (3, 0)]⟩, ⟨15, 2, 0, 4, [(2, 3), (3, 1), (1, 0)]⟩, ⟨15, 1, 0, 4, [(1, 3), (3, 2), (2, 0)]⟩, ⟨15, 3, 0, 4, [(3, 1), (1, 2), (2, 0)]⟩, ⟨15, 3, 0, 4, [(3, 2), (2, 1), (1, 0)]⟩] := by
  decide +kernel

private theorem starPos_14_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqPosRec false true true true (allow e0 e1 e2 e3))).sum =
      starPos_14 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter false true true true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false true true true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if true then 2 else 0) +
      (if true then 4 else 0) + (if true then 8 else 0) = 14 := rfl
  rw [hocc, posRecs_14_eq]
  unfold starPos_14
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_14_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = false) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqNegRec false true true true (allow e0 e1 e2 e3))).sum =
      starNeg_14 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = false := by decide
      rw [hb]; simp [allow, eAt4, ho0]
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if false then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter false true true true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 false true true true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if false then 1 else 0) + (if true then 2 else 0) +
      (if true then 4 else 0) + (if true then 8 else 0) = 14 := rfl
  rw [hocc, negRecs_14_eq]
  unfold starNeg_14
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def starPos_15 (e0 e1 e2 e3 : Nat) : Nat := (if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 2 3))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 2 3))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 0 3))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 2 && (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 0))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 1 3))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 1 3))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 0 3))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 1 && (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 0))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 2 && (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 1))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 0 && (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 1))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 1))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 2 3 && (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 0))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 1 && (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 2))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 0 && (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 2))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 0 && (allow e0 e1 e2 e3 0 2))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 1 3 && (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 0))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 1 && (allow e0 e1 e2 e3 1 2))) = true then 1 else 0) + ((if (allow e0 e1 e2 e3 0 3 && (allow e0 e1 e2 e3 3 2 && (allow e0 e1 e2 e3 2 1))) = true then 1 else 0))))))))))))))))))
private def starNeg_15 (_e0 _e1 _e2 _e3 : Nat) : Nat := 0

private theorem posRecs_15_eq : seqsRec64Lit.filter (keepPos 15) = [⟨15, 0, 3, 4, [(0, 1), (1, 2), (2, 3)]⟩, ⟨15, 1, 3, 4, [(1, 0), (0, 2), (2, 3)]⟩, ⟨15, 1, 3, 4, [(1, 2), (2, 0), (0, 3)]⟩, ⟨15, 1, 0, 4, [(1, 2), (2, 3), (3, 0)]⟩, ⟨15, 0, 3, 4, [(0, 2), (2, 1), (1, 3)]⟩, ⟨15, 2, 3, 4, [(2, 0), (0, 1), (1, 3)]⟩, ⟨15, 2, 3, 4, [(2, 1), (1, 0), (0, 3)]⟩, ⟨15, 2, 0, 4, [(2, 1), (1, 3), (3, 0)]⟩, ⟨15, 0, 1, 4, [(0, 2), (2, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 0), (0, 3), (3, 1)]⟩, ⟨15, 2, 1, 4, [(2, 3), (3, 0), (0, 1)]⟩, ⟨15, 2, 0, 4, [(2, 3), (3, 1), (1, 0)]⟩, ⟨15, 0, 2, 4, [(0, 1), (1, 3), (3, 2)]⟩, ⟨15, 1, 2, 4, [(1, 0), (0, 3), (3, 2)]⟩, ⟨15, 1, 2, 4, [(1, 3), (3, 0), (0, 2)]⟩, ⟨15, 1, 0, 4, [(1, 3), (3, 2), (2, 0)]⟩, ⟨15, 0, 2, 4, [(0, 3), (3, 1), (1, 2)]⟩, ⟨15, 0, 1, 4, [(0, 3), (3, 2), (2, 1)]⟩] := by
  decide +kernel

private theorem negRecs_15_eq : seqsRec64Lit.filter (keepNeg 15) = [] := by
  decide +kernel

private theorem starPos_15_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqPosRec true true true true (allow e0 e1 e2 e3))).sum =
      starPos_15 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqPosRec_sum_filter true true true true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true true true true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if true then 2 else 0) +
      (if true then 4 else 0) + (if true then 8 else 0) = 15 := rfl
  rw [hocc, posRecs_15_eq]
  unfold starPos_15
  simp only [edgeTerm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem starNeg_15_eq (e0 e1 e2 e3 : Nat)
    (ho0 : (e0 != 0) = true) (ho1 : (e1 != 0) = true)
    (ho2 : (e2 != 0) = true) (ho3 : (e3 != 0) = true) :
    (seqsRec64.map (seqNegRec true true true true (allow e0 e1 e2 e3))).sum =
      starNeg_15 e0 e1 e2 e3 := by
  have hk : ∀ a < 4, ∀ b, allow e0 e1 e2 e3 a b =
      if ((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> a) &&& 1) == 1
      then allow e0 e1 e2 e3 a b else hasEdgeC a b := by
    intro a ha b
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 0) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 1) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 2) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
    · have hb : (((((if true then 1 else 0) + (if true then 2 else 0) +
           (if true then 4 else 0) + (if true then 8 else 0)) >>> 3) &&& 1) == 1) = true := by decide
      rw [hb]; rfl
  rw [seqsRec64_eq_lit, seqNegRec_sum_filter true true true true (allow e0 e1 e2 e3)
    (allow e0 e1 e2 e3) seqsRec64Lit seqsRec64Lit_bd hk]
  rw [map_edgeTerm_eq_map_edgeTerm4 true true true true (allow e0 e1 e2 e3) _
    (fun r hr => (seqsRec64Lit_bd r (List.mem_filter.1 hr).1).2.2)]
  have hocc : (if true then 1 else 0) + (if true then 2 else 0) +
      (if true then 4 else 0) + (if true then 8 else 0) = 15 := rfl
  rw [hocc, negRecs_15_eq]
  unfold starNeg_15
  rfl

def starPN (e0 e1 e2 e3 : Nat) : Nat × Nat :=
  let occ := (if e0 != 0 then 1 else 0) + (if e1 != 0 then 2 else 0) + (if e2 != 0 then 4 else 0) + (if e3 != 0 then 8 else 0)
  match occ with
  | 0 => (36 * starPos_0 e0 e1 e2 e3, 36 * starNeg_0 e0 e1 e2 e3)
  | 1 => (36 * starPos_1 e0 e1 e2 e3, 36 * starNeg_1 e0 e1 e2 e3)
  | 2 => (36 * starPos_2 e0 e1 e2 e3, 36 * starNeg_2 e0 e1 e2 e3)
  | 3 => (36 * starPos_3 e0 e1 e2 e3, 36 * starNeg_3 e0 e1 e2 e3)
  | 4 => (36 * starPos_4 e0 e1 e2 e3, 36 * starNeg_4 e0 e1 e2 e3)
  | 5 => (36 * starPos_5 e0 e1 e2 e3, 36 * starNeg_5 e0 e1 e2 e3)
  | 6 => (36 * starPos_6 e0 e1 e2 e3, 36 * starNeg_6 e0 e1 e2 e3)
  | 7 => (36 * starPos_7 e0 e1 e2 e3, 36 * starNeg_7 e0 e1 e2 e3)
  | 8 => (36 * starPos_8 e0 e1 e2 e3, 36 * starNeg_8 e0 e1 e2 e3)
  | 9 => (36 * starPos_9 e0 e1 e2 e3, 36 * starNeg_9 e0 e1 e2 e3)
  | 10 => (36 * starPos_10 e0 e1 e2 e3, 36 * starNeg_10 e0 e1 e2 e3)
  | 11 => (36 * starPos_11 e0 e1 e2 e3, 36 * starNeg_11 e0 e1 e2 e3)
  | 12 => (36 * starPos_12 e0 e1 e2 e3, 36 * starNeg_12 e0 e1 e2 e3)
  | 13 => (36 * starPos_13 e0 e1 e2 e3, 36 * starNeg_13 e0 e1 e2 e3)
  | 14 => (36 * starPos_14 e0 e1 e2 e3, 36 * starNeg_14 e0 e1 e2 e3)
  | _ => (36 * starPos_15 e0 e1 e2 e3, 36 * starNeg_15 e0 e1 e2 e3)

theorem starPN_eq_starSumSpec (e0 e1 e2 e3 : Nat) :
    ((starPN e0 e1 e2 e3).1 : Int) - ((starPN e0 e1 e2 e3).2 : Int) =
      starSumSpec e0 e1 e2 e3 := by
  rw [starSumSpec_eq_rec]
  unfold starPN
  dsimp only
  cases ho0 : (e0 != 0) <;> cases ho1 : (e1 != 0) <;> cases ho2 : (e2 != 0) <;> cases ho3 : (e3 != 0)
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [starPos_0_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_0_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_8_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_8_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_4_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_4_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_12_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_12_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_2_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_2_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_10_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_10_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_6_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_6_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_14_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_14_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_1_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_1_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_9_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_9_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_5_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_5_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_13_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_13_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_3_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_3_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_11_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_11_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_7_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_7_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega
  · rw [starPos_15_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3, starNeg_15_eq e0 e1 e2 e3 ho0 ho1 ho2 ho3]; omega

/-! ## Packed `16 × 16 × 16` verification for missing-`{0,1,2}` configurations -/

def allowMask16 (b : Nat) : Nat :=
  (List.range 16).foldr (fun e acc =>
    let bit := if ((e >>> b) &&& 1) == 0 then 1 else 0
    bit + (acc <<< 1)) 0

def seqReqMask (occ : Nat) (seq : List Nat) (h : Nat) : Option Nat :=
  let rec go : List Nat → Nat
    | a :: b :: rest =>
      if a == h then
        if ((occ >>> a) &&& 1) == 1 then allowMask16 b
        else if hasEdgeC a b then go (b :: rest) else 0
      else go (b :: rest)
    | _ => 65535
  let rec staticOk : List Nat → Bool
    | a :: b :: rest =>
      if ((occ >>> a) &&& 1) == 0 && !hasEdgeC a b then false
      else staticOk (b :: rest)
    | _ => true
  if !staticOk seq then none else some (go seq)

def rects3 (a b : Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  let occ := (1 <<< a) ||| (1 <<< b) ||| 8
  allPerms4.filterMap fun seq =>
    if (occ &&& seq.foldl (fun acc x => acc ||| (1 <<< x)) 0) != occ then none
    else
      match seqReqMask occ seq a, seqReqMask occ seq b, seqReqMask occ seq 3 with
      | some ma, some mb, some m3 =>
        let hd := seq.headD 0
        let lst := seq.getLastD 0
        let w : Int :=
          if ((occ >>> lst) &&& 1) == 1 then (if hd < 3 then 1 else 0)
          else if seq.length >= 2 && lst < 3 then -1 else 0
        if w > 0 then some (ma, mb, m3, 36 * w.toNat, 0)
        else if w < 0 then some (ma, mb, m3, 0, 36 * (-w).toNat)
        else none
      | _, _, _ => none

private def bias16 : Nat := 2 ^ 31
private def ones16 : Nat := ones 16 32
private def tile16 : Nat := ones 16 (32 * 16)

private def lanes16 (m w : Nat) : Nat :=
  digits 16 w (fun i => (m >>> i) % 2)

private def accum16 (z : Nat) (s : Nat × Nat) : (Nat × Nat × Nat × Nat × Nat) → Nat × Nat
  | (mx, my, mz, p, n) =>
    if ((mz >>> z) % 2) == 0 then s else
      let x := lanes16 mx 32 * tile16
      let y := lanes16 my (32 * 16) * ones16
      let hit := x &&& y
      (s.1 + p * hit, s.2 + n * hit)

def passesL3 (a b : Nat) : Bool :=
  let rs := rects3 a b
  let bound := (rs.map fun (_, _, _, p, n) => p + n).sum
  bound < bias16 && (List.range 16).all fun z =>
    let base := bias16 * ones16 * tile16
    let (p, n) := rs.foldl (accum16 z) (base, 0)
    let legal := bias16 * ones16 * tile16
    ((p - n) &&& legal) == legal

def checkSmallMissing : Bool :=
  (List.range 17).all fun e0 =>
    (List.range 17).all fun e1 =>
      (List.range 17).all fun e2 =>
        (List.range 17).all fun e3 =>
          let cnt := (if e0 != 0 then 1 else 0) + (if e1 != 0 then 1 else 0) +
                     (if e2 != 0 then 1 else 0) + (if e3 != 0 then 1 else 0)
          if cnt > 2 then true
          else
            let (p, n) := starPN e0 e1 e2 e3
            let code := endCode e0 e1 e2 e3
            if p < n then negEndsCodes.contains code
            else !negEndsCodes.contains code

private theorem check_missing_bundle :
    (passesL3 0 1 && passesL3 0 2 && passesL3 1 2) = true ∧ checkSmallMissing = true := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem check_missing_L3 : (passesL3 0 1 && passesL3 0 2 && passesL3 1 2) = true :=
  check_missing_bundle.1

theorem check_missing_small : checkSmallMissing = true :=
  check_missing_bundle.2

-- Prove Slice16 soundness connecting `passesL3 a b = true` directly to `0 ≤ starSumSpec`!
private abbrev Grid16 := Nat → Nat → Nat

private def pack16 (f : Grid16) : Nat :=
  digits 16 (32 * 16) (fun y => digits 16 32 (fun x => f x y))

private theorem pack16_add (f g : Grid16) :
    pack16 f + pack16 g = pack16 (fun x y => f x y + g x y) := by
  simp only [pack16, d_add]

private theorem pack16_mul (c : Nat) (f : Grid16) :
    c * pack16 f = pack16 (fun x y => c * f x y) := by
  simp only [pack16, d_mul]

private theorem ones16_eq : ones16 = ones 16 32 := by decide
private theorem tile16_eq : tile16 = ones 16 (32 * 16) := by decide

private theorem pack16_const (c : Nat) : c * ones16 * tile16 = pack16 (fun _ _ => c) := by
  unfold pack16
  rw [ones16_eq, tile16_eq, ← d_const, ← d_const]

private theorem hit16_eq (mx my : Nat) :
    (lanes16 mx 32 * tile16 &&& lanes16 my (32 * 16) * ones16) =
    pack16 (fun x y => ((mx >>> x) % 2) &&& ((my >>> y) % 2)) := by
  have hx : ∀ i, (mx >>> i) % 2 < 2 ^ 32 := fun i => by omega
  have hy : ∀ i, (my >>> i) % 2 < 2 ^ 32 := fun i => by omega
  unfold lanes16
  rw [tile16_eq, ← d_const, Nat.mul_comm _ ones16, ← d_mul]
  have col (y : Nat) : ones16 * ((my >>> y) % 2) = digits 16 32 (fun _ => (my >>> y) % 2) := by
    rw [ones16_eq, Nat.mul_comm, ← d_const]
  simp only [col]
  rw [d_and (fun _ => d_lt hx) (fun i => d_lt (fun _ => hy i))]
  unfold pack16
  exact congrArg (digits 16 (32 * 16)) (funext fun y => d_and hx (fun _ => hy y))

private theorem pack16_bit {f : Grid16} (h : ∀ x y, f x y < 2 ^ 32)
    {x y : Nat} (hx : x < 16) (hy : y < 16) :
    (pack16 f).testBit (32 * 16 * y + (32 * x + 31)) = (f x y).testBit 31 := by
  unfold pack16
  rw [d_bit (fun j => d_lt (fun i => h i j)) hy (by omega : 32 * x + 31 < 32 * 16),
    d_bit (fun i => h i y) hx (by decide : 31 < 32)]

private def rectGrid16 (z : Nat) (r : Nat × Nat × Nat × Nat × Nat) (x y : Nat) : Nat :=
  if (r.2.2.1 >>> z) % 2 == 0 then 0 else ((r.1 >>> x) % 2) &&& ((r.2.1 >>> y) % 2)

private theorem passesL3_rect_sound (a b : Nat) (hp : passesL3 a b = true) :
    ∀ x y z : Fin 16,
      0 ≤ (((rects3 a b).map fun r => (r.2.2.2.1 : Int) * rectGrid16 z.val r x.val y.val).sum) -
          (((rects3 a b).map fun r => (r.2.2.2.2 : Int) * rectGrid16 z.val r x.val y.val).sum) := by
  intro x y z
  unfold passesL3 at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hp
  obtain ⟨hb, hz⟩ := hp
  have hzz := hz z.val z.isLt
  let rs := rects3 a b
  have hb' : (rs.map fun r => r.2.2.2.1 + r.2.2.2.2).sum < bias16 := hb
  let posF : Grid16 := fun u v => (rs.map fun r => r.2.2.2.1 * rectGrid16 z.val r u v).sum
  let negF : Grid16 := fun u v => (rs.map fun r => r.2.2.2.2 * rectGrid16 z.val r u v).sum
  have hstep : ∀ (l : List (Nat × Nat × Nat × Nat × Nat)) (f g : Grid16),
      l.foldl (accum16 z.val) (pack16 f, pack16 g) =
        (pack16 (fun u v => f u v + (l.map fun r => r.2.2.2.1 * rectGrid16 z.val r u v).sum),
         pack16 (fun u v => g u v + (l.map fun r => r.2.2.2.2 * rectGrid16 z.val r u v).sum)) := by
    intro l
    induction l with
    | nil => intro f g; simp
    | cons r lr ih =>
      intro f g
      rcases r with ⟨mx, my, mz, p, n⟩
      have hacc : accum16 z.val (pack16 f, pack16 g) (mx, my, mz, p, n) =
          (pack16 (fun u v => f u v + p * rectGrid16 z.val (mx, my, mz, p, n) u v),
           pack16 (fun u v => g u v + n * rectGrid16 z.val (mx, my, mz, p, n) u v)) := by
        unfold accum16 rectGrid16
        dsimp only
        by_cases h0 : ((mz >>> z.val) % 2 == 0) = true
        · simp [h0]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, hit16_eq, pack16_mul, pack16_add]
      rw [List.foldl_cons, hacc, ih]
      simp only [List.map_cons, List.sum_cons, Nat.add_assoc]
  have hfold := hstep rs (fun _ _ => bias16) (fun _ _ => 0)
  rw [← pack16_const bias16, show pack16 (fun _ _ => 0) = 0 from by simp [pack16, d_zero]] at hfold
  change (rs.foldl (accum16 z.val) (bias16 * ones16 * tile16, 0)).1 -
    (rs.foldl (accum16 z.val) (bias16 * ones16 * tile16, 0)).2 &&& (bias16 * ones16 * tile16) =
    bias16 * ones16 * tile16 at hzz
  rw [hfold] at hzz
  have hle_bud : ∀ u v, posF u v + negF u v ≤ (rs.map fun r => r.2.2.2.1 + r.2.2.2.2).sum := by
    intro u v
    dsimp [posF, negF]
    clear hzz hfold hstep hb hb' hz
    induction rs with
    | nil => simp
    | cons r lr ih =>
      have h01 : rectGrid16 z.val r u v ≤ 1 := by
        unfold rectGrid16; split <;> first | decide | exact Nat.le_trans Nat.and_le_left (by omega)
      have hp1 := Nat.mul_le_mul_left r.2.2.2.1 h01
      have hn1 := Nat.mul_le_mul_left r.2.2.2.2 h01
      simp only [Nat.mul_one] at hp1 hn1
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      omega
  let diffF : Grid16 := fun u v => bias16 + posF u v - negF u v
  have hsum : pack16 diffF + pack16 (fun u v => 0 + negF u v) =
      pack16 (fun u v => bias16 + posF u v) := by
    rw [pack16_add]
    apply congrArg pack16
    funext u v
    have := hle_bud u v
    have hlt_b : (rs.map fun r => r.2.2.2.1 + r.2.2.2.2).sum < 2 ^ 31 := hb'
    unfold diffF bias16 at *
    omega
  have hsub : pack16 (fun u v => bias16 + posF u v) - pack16 (fun u v => 0 + negF u v) =
      pack16 diffF := by
    rw [← hsum, Nat.add_sub_cancel]
  rw [hsub, pack16_const bias16] at hzz
  have hdiff_lt : ∀ u v, diffF u v < 2 ^ 32 := fun u v => by
    have := hle_bud u v
    have hlt_b : (rs.map fun r => r.2.2.2.1 + r.2.2.2.2).sum < 2 ^ 31 := hb'
    unfold diffF bias16 at *
    omega
  have hbias_lt : ∀ _ _ : Nat, bias16 < 2 ^ 32 := fun _ _ => by decide
  have hbit := congrArg (fun m => m.testBit (32 * 16 * y.val + (32 * x.val + 31))) hzz
  rw [Nat.testBit_and, pack16_bit hdiff_lt x.isLt y.isLt, pack16_bit hbias_lt x.isLt y.isLt] at hbit
  have hb31 : bias16.testBit 31 = true := by decide
  rw [hb31, Bool.and_true] at hbit
  have hge : bias16 ≤ diffF x.val y.val := Nat.le_of_not_lt fun hlt => by
    have hlt' : diffF x.val y.val < 2 ^ 31 := by unfold bias16 at hlt; omega
    rw [Nat.testBit_lt_two_pow hlt'] at hbit
    cases hbit
  have hneg_le : negF x.val y.val ≤ posF x.val y.val := by
    have := hle_bud x.val y.val
    unfold diffF bias16 at hge hb'
    omega
  have hp_cast : (((rs.map fun r => (r.2.2.2.1 : Int) * rectGrid16 z.val r x.val y.val).sum)) =
      (posF x.val y.val : Int) := by
    dsimp [posF]; clear hneg_le hzz hfold hstep hsum hsub hbit hb hb' hz
    induction rs with
    | nil => simp
    | cons r lr ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_mul, ih]
  have hn_cast : (((rs.map fun r => (r.2.2.2.2 : Int) * rectGrid16 z.val r x.val y.val).sum)) =
      (negF x.val y.val : Int) := by
    dsimp [negF]; clear hneg_le hzz hfold hstep hsum hsub hbit hb hb' hz
    induction rs with
    | nil => simp
    | cons r lr ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_mul, ih]
  rw [hp_cast, hn_cast]
  omega

private theorem allowMask16_bit {b : Nat} (hb : b < 4) {x : Fin 16} :
    ((allowMask16 b >>> x.val) % 2) = if (((x.val >>> b) &&& 1) == 0) then 1 else 0 := by
  have hd : ((List.range 4).all fun b => (List.range 16).all fun x =>
      ((allowMask16 b >>> x) % 2) == (if (((x >>> b) &&& 1) == 0) then 1 else 0)) = true := by
    decide
  have hb' := List.all_eq_true.1 hd b (List.mem_range.2 hb)
  exact beq_iff_eq.1 (List.all_eq_true.1 hb' x.val (List.mem_range.2 x.isLt))

private theorem all16_bit {x : Fin 16} : ((65535 >>> x.val) % 2) = 1 := by
  have hd : ((List.range 16).all fun x => ((65535 >>> x) % 2) == 1) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hd
  exact hd x.val x.isLt

private theorem allPerms4_nodup : allPerms4.all (fun s => decide s.Nodup) = true := by decide +kernel

private theorem seqReqMask_staticOk_iff {occ : Nat}
    (s : List Nat) :
    seqReqMask.staticOk occ s = true ↔
      ∀ a b, (∃ p q, s = p ++ a :: b :: q) →
        ((occ >>> a) &&& 1) = 1 ∨ hasEdgeC a b = true := by
  induction s with
  | nil => simp [seqReqMask.staticOk]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [seqReqMask.staticOk, true_iff]
      intro a b hex
      rcases hex with ⟨p, q, hpq⟩
      cases p with
      | nil => simp at hpq
      | cons _ ps => cases ps <;> simp at hpq
    | cons y ys =>
      simp only [seqReqMask.staticOk]
      by_cases hocc : ((occ >>> x) &&& 1) = 0
      · have hoccT : (((occ >>> x) &&& 1) == 0) = true := beq_iff_eq.mpr hocc
        by_cases he : hasEdgeC x y = true
        · simp only [he, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih]
          constructor
          · intro h a b ⟨p, q, hpq⟩
            cases p with
            | nil => simp at hpq; rcases hpq with ⟨rfl, rfl, rfl⟩; right; exact he
            | cons z zs => simp at hpq; exact h a b ⟨zs, q, hpq.2⟩
          · intro h a b ⟨p, q, hpq⟩; exact h a b ⟨x :: p, q, by simp [hpq]⟩
        · simp only [hoccT, he, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro h
          rcases h x y ⟨[], ys, rfl⟩ with h1 | h2 <;> first | omega | exact he h2
      · have hocc1 : ((occ >>> x) &&& 1) = 1 := by
          have : (occ >>> x) &&& 1 ≤ 1 := Nat.and_le_right
          omega
        have hoccF : (((occ >>> x) &&& 1) == 0) = false := beq_false_of_ne hocc
        simp only [hoccF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · intro h a b ⟨p, q, hpq⟩
          cases p with
          | nil => simp at hpq; rcases hpq with ⟨rfl, rfl, rfl⟩; left; exact hocc1
          | cons z zs => simp at hpq; exact h a b ⟨zs, q, hpq.2⟩
        · intro h a b ⟨p, q, hpq⟩; exact h a b ⟨x :: p, q, by simp [hpq]⟩

private theorem seqReqMask_go_bit_eq {occ : Nat} {h : Nat} {x : Fin 16}
    (s : List Nat) (hs : ∀ u ∈ s, u < 4) (hnd : s.Nodup) (hmem : h ∈ s)
    (hocc : ((occ >>> h) &&& 1) = 1) :
    ((seqReqMask.go occ h s >>> x.val) % 2 = 1) ↔
      ∀ b, (∃ p q, s = p ++ h :: b :: q) → (((x.val >>> b) &&& 1) == 0) = true := by
  induction s with
  | nil => simp at hmem
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp only [seqReqMask.go, all16_bit, true_iff]
      intro b hex
      rcases hex with ⟨p, q, hpq⟩
      cases p with
      | nil => simp at hpq
      | cons _ ps => cases ps <;> simp at hpq
    | cons b bs =>
      have hnd_as := (List.nodup_cons.1 hnd).2
      have hs_as : ∀ u ∈ b :: bs, u < 4 := fun u hu => hs u (List.mem_cons_of_mem _ hu)
      simp only [seqReqMask.go]
      by_cases hah : a = h
      · subst hah
        have hlt_b : b < 4 := hs b (by simp)
        have hnot_mem : a ∉ b :: bs := (List.nodup_cons.1 hnd).1
        have hoccB : (((occ >>> a) &&& 1) == 1) = true := beq_iff_eq.mpr hocc
        simp only [beq_self_eq_true, ↓reduceIte, hoccB, allowMask16_bit hlt_b]
        constructor
        · intro hbit c ⟨p, q, hpq⟩
          cases p with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hpq
            rcases hpq with ⟨_, rfl, _⟩
            split at hbit <;> first | assumption | cases hbit
          | cons z zs =>
            simp only [List.cons_append, List.cons.injEq] at hpq
            have ha_in : a ∈ b :: bs := hpq.2 ▸ by simp
            exact absurd ha_in hnot_mem
        · intro hall
          have hb_ok := hall b ⟨[], bs, rfl⟩
          simp only [hb_ok, ↓reduceIte]
      · have hmem_as : h ∈ b :: bs := by
          rcases List.mem_cons.1 hmem with rfl | h'
          · exact absurd rfl hah
          · exact h'
        have ha_ne : (a == h) = false := beq_false_of_ne hah
        simp only [ha_ne, Bool.false_eq_true, ↓reduceIte, ih hs_as hnd_as hmem_as]
        constructor
        · intro hall c ⟨p, q, hpq⟩
          cases p with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hpq
            exact absurd hpq.1 hah
          | cons z zs =>
            simp only [List.cons_append, List.cons.injEq] at hpq
            exact hall c ⟨zs, q, hpq.2⟩
        · intro hall c ⟨p, q, hpq⟩
          exact hall c ⟨a :: p, q, by simp [hpq]⟩

private theorem checkPairs_iff_sublist (eAt : Nat → Nat) (s : List Nat) :
    seqValid.checkPairs eAt s = true ↔
      ∀ a b, (∃ p q, s = p ++ a :: b :: q) →
        (if eAt a != 0 then (((eAt a - 1) >>> b) &&& 1) == 0 else hasEdgeC a b) = true := by
  induction s with
  | nil =>
    simp only [seqValid.checkPairs, true_iff]
    intro a b hex
    rcases hex with ⟨p, q, hpq⟩
    cases p <;> simp at hpq
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [seqValid.checkPairs, true_iff]
      intro a b hex
      rcases hex with ⟨p, q, hpq⟩
      cases p with
      | nil => simp at hpq
      | cons _ ps => cases ps <;> simp at hpq
    | cons y ys =>
      simp only [seqValid.checkPairs]
      by_cases hok : (if eAt x != 0 then (((eAt x - 1) >>> y) &&& 1) == 0 else hasEdgeC x y) = true
      · simp only [hok, ↓reduceIte, ih]
        constructor
        · intro h a b ⟨p, q, hpq⟩
          cases p with
          | nil => simp at hpq; rcases hpq with ⟨rfl, rfl, rfl⟩; exact hok
          | cons z zs => simp at hpq; exact h a b ⟨zs, q, hpq.2⟩
        · intro h a b ⟨p, q, hpq⟩; exact h a b ⟨x :: p, q, by simp [hpq]⟩
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, false_iff]
        intro hall
        exact hok (hall x y ⟨[], ys, rfl⟩)

private theorem match_rect_zero (z x y : Fin 16) (ma mb m3 p n : Nat)
    (hzero : (if (m3 >>> z.val) % 2 == 0 then 0 else ((ma >>> x.val) % 2) &&& ((mb >>> y.val) % 2)) = 0)
    (w : Int) :
    (match (if w > 0 then some (ma, mb, m3, p, 0)
            else if w < 0 then some (ma, mb, m3, 0, n)
            else none) with
     | none => (0 : Int)
     | some r => (r.2.2.2.1 : Int) * rectGrid16 z.val r x.val y.val -
         (r.2.2.2.2 : Int) * rectGrid16 z.val r x.val y.val) = 0 := by
  by_cases hp : w > 0
  · simp only [hp, ↓reduceIte, rectGrid16, hzero, Int.natCast_zero, Int.mul_zero, Int.sub_self]
  · by_cases hn : w < 0
    · simp only [hp, hn, ↓reduceIte, rectGrid16, hzero, Int.natCast_zero, Int.mul_zero, Int.sub_self]
    · simp only [hp, hn, ↓reduceIte]

private theorem match_rect_val (z x y : Fin 16) (ma mb m3 : Nat)
    (hm3 : ((m3 >>> z.val) % 2 == 0) = false)
    (hma : ((ma >>> x.val) % 2) &&& ((mb >>> y.val) % 2) = 1)
    (w : Int) (hw : w = -1 ∨ w = 0 ∨ w = 1) :
    (match (if w > 0 then some (ma, mb, m3, 36 * w.toNat, 0)
            else if w < 0 then some (ma, mb, m3, 0, 36 * (-w).toNat)
            else none) with
     | none => (0 : Int)
     | some r => (r.2.2.2.1 : Int) * rectGrid16 z.val r x.val y.val -
         (r.2.2.2.2 : Int) * rectGrid16 z.val r x.val y.val) = 36 * w := by
  rcases hw with rfl | rfl | rfl <;> simp [rectGrid16, hm3, hma]

private theorem passesL3_sound_aux (a b : Nat) (ha : a < 3) (hb : b < 3) (hab : a < b)
    (hp : passesL3 a b = true) (x y z : Fin 16) :
    let e0 := if a == 0 then x.val + 1 else 0
    let e1 := if a == 1 then x.val + 1 else if b == 1 then y.val + 1 else 0
    let e2 := if b == 2 then y.val + 1 else 0
    let e3 := z.val + 1
    0 ≤ starSumSpec e0 e1 e2 e3 := by
  intro e0 e1 e2 e3
  have hrect := passesL3_rect_sound a b hp x y z
  let eAt := eAt4 e0 e1 e2 e3
  let occ := (1 <<< a) ||| (1 <<< b) ||| 8
  have hocc_a : ((occ >>> a) &&& 1) = 1 := by
    rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hocc_b : ((occ >>> b) &&& 1) = 1 := by
    rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hocc_3 : ((occ >>> 3) &&& 1) = 1 := by
    rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hocc_eq : ∀ u < 4, (((occ >>> u) &&& 1) == 1) = (eAt u != 0) := by
    intro u hu
    rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl <;>
    simp [occ, eAt, eAt4, e0, e1, e2, e3]
  have he_a : eAt a = x.val + 1 := by
    rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [eAt, eAt4, e0, e1, e2, e3]
  have he_b : eAt b = y.val + 1 := by
    rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [eAt, eAt4, e0, e1, e2, e3]
  have he_3 : eAt 3 = z.val + 1 := rfl
  have hsum_eq :
      (((rects3 a b).map fun r => (r.2.2.2.1 : Int) * rectGrid16 z.val r x.val y.val).sum -
       ((rects3 a b).map fun r => (r.2.2.2.2 : Int) * rectGrid16 z.val r x.val y.val).sum) =
      starSumSpec e0 e1 e2 e3 := by
    unfold rects3 starSumSpec starCoefSpec
    rw [foldl_seqStep_eq_sum, foldl_seqStep_eq_sum, foldl_seqStep_eq_sum]
    simp only [Int.zero_add]
    have h1 : (allPerms4.map (seqStep eAt 0 0)).sum +
        (allPerms4.map (seqStep eAt 1 0)).sum +
        (allPerms4.map (seqStep eAt 2 0)).sum =
        (allPerms4.map (seqDelta eAt)).sum := by
      rw [list_sum_add3 allPerms4 (seqStep eAt 0 0) (seqStep eAt 1 0) (seqStep eAt 2 0)]
      refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
      have hb_s := List.all_eq_true.1 allPerms4_bounds s hs
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb_s
      exact seqStep_sum3_eq_seqDelta eAt s hb_s.2
    rw [h1]
    suffices hterm : ∀ s ∈ allPerms4,
        (match (if (occ &&& s.foldl (fun acc u => acc ||| (1 <<< u)) 0) != occ then none
           else match seqReqMask occ s a, seqReqMask occ s b, seqReqMask occ s 3 with
             | some ma, some mb, some m3 =>
               let hd := s.headD 0
               let lst := s.getLastD 0
               let w : Int := if ((occ >>> lst) &&& 1) == 1 then (if hd < 3 then 1 else 0)
                 else if s.length >= 2 && lst < 3 then -1 else 0
               if w > 0 then some (ma, mb, m3, 36 * w.toNat, 0)
               else if w < 0 then some (ma, mb, m3, 0, 36 * (-w).toNat)
               else none
             | _, _, _ => none) with
         | none => (0 : Int)
         | some r => (r.2.2.2.1 : Int) * rectGrid16 z.val r x.val y.val -
             (r.2.2.2.2 : Int) * rectGrid16 z.val r x.val y.val) = 36 * seqDelta eAt s by
      clear hrect
      have hfm : ∀ (f : List Nat → Option (Nat × Nat × Nat × Nat × Nat)) (ls : List (List Nat)),
          (((ls.filterMap f).map fun r => (r.2.2.2.1 : Int) * rectGrid16 z.val r x.val y.val).sum -
           ((ls.filterMap f).map fun r => (r.2.2.2.2 : Int) * rectGrid16 z.val r x.val y.val).sum) =
          (ls.map fun s => match f s with
            | none => (0 : Int)
            | some r => (r.2.2.2.1 : Int) * rectGrid16 z.val r x.val y.val -
                (r.2.2.2.2 : Int) * rectGrid16 z.val r x.val y.val).sum := by
        intro f ls
        induction ls with
        | nil => simp
        | cons l ls' ih =>
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          cases f l <;> simp only [List.map_cons, List.sum_cons] <;> omega
      rw [hfm _ allPerms4]
      have hmap : (allPerms4.map fun s => _) = allPerms4.map (fun s => 36 * seqDelta eAt s) :=
        List.map_congr_left hterm
      rw [hmap]
      clear hterm hfm
      induction allPerms4 with
      | nil => simp
      | cons s ss ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    intro s hs
    have hbd := List.all_eq_true.1 allPerms4_bounds s hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hbd
    have hnd := of_decide_eq_true (List.all_eq_true.1 allPerms4_nodup s hs)
    have hcov_all := List.all_eq_true.1 allPerms4_cov_eq s hs
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hcov_all
    have hcov := hcov_all (e0 != 0) (by cases (e0 != 0) <;> simp)
      (e1 != 0) (by cases (e1 != 0) <;> simp)
      (e2 != 0) (by cases (e2 != 0) <;> simp)
      (e3 != 0) (by cases (e3 != 0) <;> simp)
    have hocc_mask : occ = (if e0 != 0 then 1 else 0) + (if e1 != 0 then 2 else 0) +
        (if e2 != 0 then 4 else 0) + (if e3 != 0 then 8 else 0) := by
      rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [occ, e0, e1, e2, e3]
    by_cases hmask : (occ &&& s.foldl (fun acc u => acc ||| (1 <<< u)) 0) == occ
    · have hne : ((occ &&& s.foldl (fun acc u => acc ||| (1 <<< u)) 0) != occ) = false := by
        simp only [bne, hmask, Bool.not_true]
      have hcov_true : ((!(e0 != 0) || s.contains 0) && (!(e1 != 0) || s.contains 1) &&
          (!(e2 != 0) || s.contains 2) && (!(e3 != 0) || s.contains 3)) = true := by
        rw [hcov, ← hocc_mask]; exact hmask
      have hmem_a : a ∈ s := by
        rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [e0, e1, e2, e3] at hcov_true <;> exact List.contains_iff_mem.1 (by simp_all)
      have hmem_b : b ∈ s := by
        rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [e0, e1, e2, e3] at hcov_true <;> exact List.contains_iff_mem.1 (by simp_all)
      have hmem_3 : 3 ∈ s := by
        simp [e0, e1, e2, e3] at hcov_true; exact List.contains_iff_mem.1 (by simp_all)
      by_cases hst : seqReqMask.staticOk occ s = true
      · have hm_a : seqReqMask occ s a = some (seqReqMask.go occ a s) := by simp [seqReqMask, hst]
        have hm_b : seqReqMask occ s b = some (seqReqMask.go occ b s) := by simp [seqReqMask, hst]
        have hm_3 : seqReqMask occ s 3 = some (seqReqMask.go occ 3 s) := by simp [seqReqMask, hst]
        have hit_iff :
            (if (seqReqMask.go occ 3 s >>> z.val) % 2 == 0 then 0
              else ((seqReqMask.go occ a s >>> x.val) % 2) &&& ((seqReqMask.go occ b s >>> y.val) % 2)) = 1 ↔
              seqValid eAt s = true := by
          have ha_bit := seqReqMask_go_bit_eq (x := x) s hbd.2 hnd hmem_a hocc_a
          have hb_bit := seqReqMask_go_bit_eq (x := y) s hbd.2 hnd hmem_b hocc_b
          have h3_bit := seqReqMask_go_bit_eq (x := z) s hbd.2 hnd hmem_3 hocc_3
          have hst_iff := (seqReqMask_staticOk_iff s).1 hst
          have hcp := checkPairs_iff_sublist eAt s
          unfold seqValid
          dsimp only
          change _ ↔
            ((!(e0 != 0) || s.contains 0) && (!(e1 != 0) || s.contains 1) &&
             (!(e2 != 0) || s.contains 2) && (!(e3 != 0) || s.contains 3) &&
             seqValid.checkPairs eAt s) = true
          rw [hcov_true, Bool.true_and, hcp]
          have h3_01 : (seqReqMask.go occ 3 s >>> z.val) % 2 = 0 ∨
              (seqReqMask.go occ 3 s >>> z.val) % 2 = 1 := by omega
          have ha_01 : (seqReqMask.go occ a s >>> x.val) % 2 = 0 ∨
              (seqReqMask.go occ a s >>> x.val) % 2 = 1 := by omega
          have hb_01 : (seqReqMask.go occ b s >>> y.val) % 2 = 0 ∨
              (seqReqMask.go occ b s >>> y.val) % 2 = 1 := by omega
          constructor
          · intro hhit u v hsub
            have h3_1 : (seqReqMask.go occ 3 s >>> z.val) % 2 = 1 := by
              split at hhit <;> first | omega | (rcases h3_01 with h0 | h1 <;> first | simp [h0] at * | exact h1)
            have ha_1 : (seqReqMask.go occ a s >>> x.val) % 2 = 1 := by
              split at hhit <;> first | omega | (rcases ha_01 with h0 | h1 <;> first | simp [h0] at hhit | exact h1)
            have hb_1 : (seqReqMask.go occ b s >>> y.val) % 2 = 1 := by
              split at hhit <;> first | omega | (rcases hb_01 with h0 | h1 <;> first | simp [h0] at hhit | exact h1)
            have hu : u < 4 := by rcases hsub with ⟨p, q, rfl⟩; exact hbd.2 u (by simp)
            have hst_uv := hst_iff u v hsub
            by_cases hua : u = a
            · subst hua; simp only [he_a, Nat.add_sub_cancel]; exact ha_bit.1 ha_1 v hsub
            · by_cases hub : u = b
              · subst hub; simp only [he_b, Nat.add_sub_cancel]; exact hb_bit.1 hb_1 v hsub
              · by_cases hu3 : u = 3
                · subst hu3; simp only [he_3, Nat.add_sub_cancel]; exact h3_bit.1 h3_1 v hsub
                · have hne0 : ((occ >>> u) &&& 1) = 0 := by
                    have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
                    rcases this with rfl | rfl | rfl | rfl <;>
                    rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega) with
                      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [occ]
                  have he0 : eAt u = 0 := by
                    have := hocc_eq u hu
                    simp [hne0] at this
                    exact this
                  simp [he0]
                  rcases hst_uv with h1 | h2
                  · omega
                  · exact h2
          · intro hall
            have hok_a : (seqReqMask.go occ a s >>> x.val) % 2 = 1 := ha_bit.2 fun v hsub => by
              have := hall a v hsub; rwa [he_a] at this
            have hok_b : (seqReqMask.go occ b s >>> y.val) % 2 = 1 := hb_bit.2 fun v hsub => by
              have := hall b v hsub; rwa [he_b] at this
            have hok_3 : (seqReqMask.go occ 3 s >>> z.val) % 2 = 1 := h3_bit.2 fun v hsub => by
              have := hall 3 v hsub; rwa [he_3] at this
            simp [hok_a, hok_b, hok_3]
        have hhit_01 :
            (if (seqReqMask.go occ 3 s >>> z.val) % 2 == 0 then 0
              else ((seqReqMask.go occ a s >>> x.val) % 2) &&& ((seqReqMask.go occ b s >>> y.val) % 2)) = 0 ∨
            (if (seqReqMask.go occ 3 s >>> z.val) % 2 == 0 then 0
              else ((seqReqMask.go occ a s >>> x.val) % 2) &&& ((seqReqMask.go occ b s >>> y.val) % 2)) = 1 := by
          split
          · left; rfl
          · have hlt_a : ((seqReqMask.go occ a s >>> x.val) % 2) ≤ 1 := by omega
            have hle1 : ((seqReqMask.go occ a s >>> x.val) % 2) &&& ((seqReqMask.go occ b s >>> y.val) % 2) ≤ 1 :=
              Nat.le_trans Nat.and_le_left hlt_a
            omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hm_a, hm_b, hm_3]
        unfold rectGrid16 seqDelta
        dsimp only
        have hlst_lt : s.getLastD 0 < 4 := getLastD_lt4 s hbd.2
        have hocc_lst := hocc_eq (s.getLastD 0) hlst_lt
        cases hv : seqValid eAt s
        · have hit0 : (if (seqReqMask.go occ 3 s >>> z.val) % 2 == 0 then 0
              else ((seqReqMask.go occ a s >>> x.val) % 2) &&& ((seqReqMask.go occ b s >>> y.val) % 2)) = 0 := by
            rcases hhit_01 with h0 | h1; exact h0; rw [hit_iff.1 h1] at hv; cases hv
          simp only [hv, Bool.not_false, ↓reduceIte, Int.mul_zero]
          exact match_rect_zero z x y _ _ _ _ _ hit0 _
        · have hit1 := hit_iff.2 hv
          simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hgo3 : ((seqReqMask.go occ 3 s >>> z.val) % 2 == 0) = false := by
            split at hit1
            · cases hit1
            · next h => exact Bool.eq_false_iff.mpr h
          have hand : ((seqReqMask.go occ a s >>> x.val) % 2) &&& ((seqReqMask.go occ b s >>> y.val) % 2) = 1 := by
            split at hit1 <;> first | omega | exact hit1
          cases hoccl : (eAt (s.getLastD 0) != 0)
          · have hoccl' : (((occ >>> s.getLastD 0) &&& 1) == 1) = false := by
              rw [hocc_eq _ hlst_lt]; exact hoccl
            simp only [hoccl, hoccl', Bool.false_eq_true, ↓reduceIte]
            have hw01 : (if ((s.length >= 2 && s.getLastD 0 < 3) = true) then (-1 : Int) else 0) = -1 ∨
                (if ((s.length >= 2 && s.getLastD 0 < 3) = true) then (-1 : Int) else 0) = 0 ∨
                (if ((s.length >= 2 && s.getLastD 0 < 3) = true) then (-1 : Int) else 0) = 1 := by
              cases (s.length >= 2 && s.getLastD 0 < 3) <;> simp
            exact match_rect_val z x y _ _ _ hgo3 hand _ hw01
          · have hoccl' : (((occ >>> s.getLastD 0) &&& 1) == 1) = true := by
              rw [hocc_eq _ hlst_lt]; exact hoccl
            simp only [hoccl, hoccl', ↓reduceIte]
            have hw01 : (if s.headD 0 < 3 then (1 : Int) else 0) = -1 ∨
                (if s.headD 0 < 3 then (1 : Int) else 0) = 0 ∨
                (if s.headD 0 < 3 then (1 : Int) else 0) = 1 := by
              split <;> decide
            exact match_rect_val z x y _ _ _ hgo3 hand _ hw01
      · have hnone : seqReqMask occ s a = none := by simp [seqReqMask, hst]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hnone]
        have hnot_val : seqValid eAt s = false := by
          cases hv' : seqValid eAt s
          · rfl
          · exfalso
            unfold seqValid at hv'
            dsimp only at hv'
            simp only [Bool.and_eq_true] at hv'
            have hcp := (checkPairs_iff_sublist eAt s).1 hv'.2
            apply hst
            rw [seqReqMask_staticOk_iff]
            intro u v huv
            have hlt_u : u < 4 := by rcases huv with ⟨p, q, rfl⟩; exact hbd.2 u (by simp)
            have hcp_uv := hcp u v huv
            by_cases hu0 : eAt u = 0
            · right; simp [hu0] at hcp_uv; exact hcp_uv
            · left
              have he0 := hocc_eq u hlt_u
              rw [bne_iff_ne.mpr hu0] at he0
              exact beq_iff_eq.1 he0
        simp [seqDelta, hnot_val]
    · have hne : ((occ &&& s.foldl (fun acc u => acc ||| (1 <<< u)) 0) != occ) = true := by
        simp only [bne, hmask, Bool.not_false]
      have hnot_cov : ((!(e0 != 0) || s.contains 0) && (!(e1 != 0) || s.contains 1) &&
          (!(e2 != 0) || s.contains 2) && (!(e3 != 0) || s.contains 3)) = false := by
        rw [hcov, ← hocc_mask]; exact Bool.eq_false_iff.mpr hmask
      have hnot_val : seqValid eAt s = false := by
        dsimp [eAt]
        rw [seqValid_eAt4, hnot_cov, Bool.false_and]
      simp only [hne, ↓reduceIte, seqDelta, hnot_val, Bool.not_false, Int.mul_zero]
  rw [← hsum_eq]
  exact hrect

/-- Master missing-`{0,1,2}` nonnegativity theorem directly on `starSumSpec`:
if any head among `{0, 1, 2}` is empty (`e = 0`) and `endCode e0 e1 e2 e3 ∉ negEndsCodes`,
then `0 ≤ starSumSpec e0 e1 e2 e3`. -/
theorem missing012_nonneg_of_not_negEnds {e0 e1 e2 e3 : Nat}
    (he0 : e0 < 17) (he1 : e1 < 17) (he2 : e2 < 17) (he3 : e3 < 17)
    (hmiss : e0 = 0 ∨ e1 = 0 ∨ e2 = 0)
    (hnot : endCode e0 e1 e2 e3 ∉ negEndsCodes) :
    0 ≤ starSumSpec e0 e1 e2 e3 := by
  let cnt := (if e0 != 0 then 1 else 0) + (if e1 != 0 then 1 else 0) +
             (if e2 != 0 then 1 else 0) + (if e3 != 0 then 1 else 0)
  have hb01 : ∀ x : Nat, (x = 0 ∧ (if x != 0 then 1 else 0) = 0) ∨
      (x ≠ 0 ∧ (if x != 0 then 1 else 0) = 1) := fun x => by
    cases x with
    | zero => left; decide
    | succ k => right; exact ⟨Nat.succ_ne_zero k, by simp⟩
  by_cases hcnt : cnt ≤ 2
  · have hchk := check_missing_small
    unfold checkSmallMissing at hchk
    simp only [List.all_eq_true, List.mem_range] at hchk
    have hc := hchk e0 he0 e1 he1 e2 he2 e3 he3
    have hgt : ¬ (cnt > 2) := by omega
    simp only [cnt, hgt, ↓reduceIte] at hc
    rw [← starPN_eq_starSumSpec e0 e1 e2 e3]
    cases hlt : decide ((starPN e0 e1 e2 e3).1 < (starPN e0 e1 e2 e3).2)
    · have hle : (starPN e0 e1 e2 e3).2 ≤ (starPN e0 e1 e2 e3).1 := by
        have := of_decide_eq_false hlt; omega
      omega
    · have hlt' : (starPN e0 e1 e2 e3).1 < (starPN e0 e1 e2 e3).2 := of_decide_eq_true hlt
      simp only [hlt', ↓reduceIte, List.contains_iff_mem] at hc
      exact absurd hc hnot
  · rcases hb01 e0 with ⟨he0z, hk0⟩ | ⟨he0nz, hk0⟩ <;>
    rcases hb01 e1 with ⟨he1z, hk1⟩ | ⟨he1nz, hk1⟩ <;>
    rcases hb01 e2 with ⟨he2z, hk2⟩ | ⟨he2nz, hk2⟩ <;>
    rcases hb01 e3 with ⟨he3z, hk3⟩ | ⟨he3nz, hk3⟩ <;>
    (dsimp [cnt] at hcnt; rw [hk0, hk1, hk2, hk3] at hcnt; try omega)
    · have hpass := check_missing_L3
      simp only [Bool.and_eq_true] at hpass
      let x : Fin 16 := ⟨e1 - 1, by omega⟩
      let y : Fin 16 := ⟨e2 - 1, by omega⟩
      let z : Fin 16 := ⟨e3 - 1, by omega⟩
      have hx : e1 = x.val + 1 := by dsimp [x]; omega
      have hy : e2 = y.val + 1 := by dsimp [y]; omega
      have hz : e3 = z.val + 1 := by dsimp [z]; omega
      simpa [he0z, hx, hy, hz] using
        passesL3_sound_aux 1 2 (by decide) (by decide) (by decide) hpass.2 x y z
    · have hpass := check_missing_L3
      simp only [Bool.and_eq_true] at hpass
      let x : Fin 16 := ⟨e0 - 1, by omega⟩
      let y : Fin 16 := ⟨e2 - 1, by omega⟩
      let z : Fin 16 := ⟨e3 - 1, by omega⟩
      have hx : e0 = x.val + 1 := by dsimp [x]; omega
      have hy : e2 = y.val + 1 := by dsimp [y]; omega
      have hz : e3 = z.val + 1 := by dsimp [z]; omega
      simpa [he1z, hx, hy, hz] using
        passesL3_sound_aux 0 2 (by decide) (by decide) (by decide) hpass.1.2 x y z
    · have hpass := check_missing_L3
      simp only [Bool.and_eq_true] at hpass
      let x : Fin 16 := ⟨e0 - 1, by omega⟩
      let y : Fin 16 := ⟨e1 - 1, by omega⟩
      let z : Fin 16 := ⟨e3 - 1, by omega⟩
      have hx : e0 = x.val + 1 := by dsimp [x]; omega
      have hy : e1 = y.val + 1 := by dsimp [y]; omega
      have hz : e3 = z.val + 1 := by dsimp [z]; omega
      simpa [he2z, hx, hy, hz] using
        passesL3_sound_aux 0 1 (by decide) (by decide) (by decide) hpass.1.1 x y z

/-! ## Group code, transfer replay, and complete 355,430-group nonnegativity -/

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

inductive NatTree
  | leaf
  | node (l : NatTree) (k : Nat) (r : NatTree)

def mkTreeAux : List Nat → Nat → List Nat × NatTree
  | xs, 0 => (xs, .leaf)
  | xs, n + 1 =>
    let half := n / 2
    let (ys, l) := mkTreeAux xs half
    match ys with
    | [] => ([], l)
    | k :: zs =>
      let (ws, r) := mkTreeAux zs (n - half)
      (ws, .node l k r)

def mkTree (xs : List Nat) : NatTree := (mkTreeAux xs xs.length).2

def treeMem (k : Nat) : NatTree → Bool
  | .leaf => false
  | .node l x r => if k == x then true else if k < x then treeMem k l else treeMem k r

private def tgT0 : NatTree := mkTree tgB0
private def tgT1 : NatTree := mkTree tgB1
private def tgT2 : NatTree := mkTree tgB2
private def tgT3 : NatTree := mkTree tgB3
private def tgT4 : NatTree := mkTree tgB4
private def tgT5 : NatTree := mkTree tgB5
private def tgT6 : NatTree := mkTree tgB6
private def tgT7 : NatTree := mkTree tgB7
private def tgT8 : NatTree := mkTree tgB8
private def tgT9 : NatTree := mkTree tgB9
private def tgT10 : NatTree := mkTree tgB10
private def tgT11 : NatTree := mkTree tgB11
private def tgT12 : NatTree := mkTree tgB12
private def tgT13 : NatTree := mkTree tgB13
private def tgT14 : NatTree := mkTree tgB14
private def tgT15 : NatTree := mkTree tgB15
private def tgT16 : NatTree := mkTree tgB16
private def tgT17 : NatTree := mkTree tgB17
private def tgT18 : NatTree := mkTree tgB18
private def tgT19 : NatTree := mkTree tgB19
private def tgT20 : NatTree := mkTree tgB20
private def tgT21 : NatTree := mkTree tgB21
private def tgT22 : NatTree := mkTree tgB22
private def tgT23 : NatTree := mkTree tgB23
private def tgT24 : NatTree := mkTree tgB24
private def tgT25 : NatTree := mkTree tgB25
private def tgT26 : NatTree := mkTree tgB26
private def tgT27 : NatTree := mkTree tgB27
private def tgT28 : NatTree := mkTree tgB28
private def tgT29 : NatTree := mkTree tgB29
private def tgT30 : NatTree := mkTree tgB30
private def tgT31 : NatTree := mkTree tgB31
private def tgT32 : NatTree := mkTree tgB32
private def tgT33 : NatTree := mkTree tgB33
private def tgT34 : NatTree := mkTree tgB34
private def tgT35 : NatTree := mkTree tgB35
private def tgT36 : NatTree := mkTree tgB36
private def tgT37 : NatTree := mkTree tgB37
private def tgT38 : NatTree := mkTree tgB38
private def tgT39 : NatTree := mkTree tgB39
private def tgT40 : NatTree := mkTree tgB40
private def tgT41 : NatTree := mkTree tgB41
private def tgT42 : NatTree := mkTree tgB42
private def tgT43 : NatTree := mkTree tgB43
private def tgT44 : NatTree := mkTree tgB44
private def tgT45 : NatTree := mkTree tgB45
private def tgT46 : NatTree := mkTree tgB46
private def tgT47 : NatTree := mkTree tgB47
private def tgT48 : NatTree := mkTree tgB48
private def tgT49 : NatTree := mkTree tgB49
private def tgT50 : NatTree := mkTree tgB50
private def tgT51 : NatTree := mkTree tgB51
private def tgT52 : NatTree := mkTree tgB52
private def tgT53 : NatTree := mkTree tgB53
private def tgT54 : NatTree := mkTree tgB54
private def tgT55 : NatTree := mkTree tgB55
private def tgT56 : NatTree := mkTree tgB56
private def tgT57 : NatTree := mkTree tgB57
private def tgT58 : NatTree := mkTree tgB58
private def tgT59 : NatTree := mkTree tgB59
private def tgT60 : NatTree := mkTree tgB60
private def tgT61 : NatTree := mkTree tgB61
private def tgT62 : NatTree := mkTree tgB62
private def tgT63 : NatTree := mkTree tgB63
def inTouchedGroups (g : Nat) : Bool :=
  match g % 64 with
  | 0 => treeMem g tgT0
  | 1 => treeMem g tgT1
  | 2 => treeMem g tgT2
  | 3 => treeMem g tgT3
  | 4 => treeMem g tgT4
  | 5 => treeMem g tgT5
  | 6 => treeMem g tgT6
  | 7 => treeMem g tgT7
  | 8 => treeMem g tgT8
  | 9 => treeMem g tgT9
  | 10 => treeMem g tgT10
  | 11 => treeMem g tgT11
  | 12 => treeMem g tgT12
  | 13 => treeMem g tgT13
  | 14 => treeMem g tgT14
  | 15 => treeMem g tgT15
  | 16 => treeMem g tgT16
  | 17 => treeMem g tgT17
  | 18 => treeMem g tgT18
  | 19 => treeMem g tgT19
  | 20 => treeMem g tgT20
  | 21 => treeMem g tgT21
  | 22 => treeMem g tgT22
  | 23 => treeMem g tgT23
  | 24 => treeMem g tgT24
  | 25 => treeMem g tgT25
  | 26 => treeMem g tgT26
  | 27 => treeMem g tgT27
  | 28 => treeMem g tgT28
  | 29 => treeMem g tgT29
  | 30 => treeMem g tgT30
  | 31 => treeMem g tgT31
  | 32 => treeMem g tgT32
  | 33 => treeMem g tgT33
  | 34 => treeMem g tgT34
  | 35 => treeMem g tgT35
  | 36 => treeMem g tgT36
  | 37 => treeMem g tgT37
  | 38 => treeMem g tgT38
  | 39 => treeMem g tgT39
  | 40 => treeMem g tgT40
  | 41 => treeMem g tgT41
  | 42 => treeMem g tgT42
  | 43 => treeMem g tgT43
  | 44 => treeMem g tgT44
  | 45 => treeMem g tgT45
  | 46 => treeMem g tgT46
  | 47 => treeMem g tgT47
  | 48 => treeMem g tgT48
  | 49 => treeMem g tgT49
  | 50 => treeMem g tgT50
  | 51 => treeMem g tgT51
  | 52 => treeMem g tgT52
  | 53 => treeMem g tgT53
  | 54 => treeMem g tgT54
  | 55 => treeMem g tgT55
  | 56 => treeMem g tgT56
  | 57 => treeMem g tgT57
  | 58 => treeMem g tgT58
  | 59 => treeMem g tgT59
  | 60 => treeMem g tgT60
  | 61 => treeMem g tgT61
  | 62 => treeMem g tgT62
  | _ => treeMem g tgT63

def strictInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && strictInc (b :: rest)

def budgetAt (t h : Nat) : Nat :=
  let used := [0, 1, 2, 3].foldl (fun acc j =>
    match decDigit j (digitAt t j) with
    | none => acc
    | some (false, _) => acc + 1
    | some (true, m) => if ((m >>> h) &&& 1) == 1 then acc + 1 else acc) 0
  minReq h - used

def validTransfer (tr : Nat × Nat × Nat × Nat) : Bool :=
  let (t, h, i1, p) := tr
  t < 390625 && h < 4 && i1 < 5 && 0 < p && digitAt t h == 0 &&
  if i1 == 0 then 0 < budgetAt t h
  else
    let ip := i1 - 1
    ip != h &&
    match decDigit ip (digitAt t ip) with
    | some (false, m) => ((m >>> h) &&& 1) == 1
    | _ => false

def fwdFromTransfer : Nat × Nat × Nat × Nat → List Nat
  | (ut, h, i1, _) =>
    if i1 == 0 then
      let c1 := (List.range 8).map fun k => setDigit ut h (17 + k)
      let c2 := [0, 1, 2, 3].flatMap fun ip =>
        if ip == h then []
        else
          match decDigit ip (digitAt ut ip) with
          | some (false, m) =>
            let hDigits := (m + 1) :: (if ((m >>> h) &&& 1) == 1 then [17 + smaskIdx h m] else [])
            hDigits.flatMap fun hd =>
              (List.range 24).map fun y0 =>
                setDigit (setDigit ut h hd) ip (y0 + 1)
          | _ => []
      ut :: (c1 ++ c2)
    else
      let ip := i1 - 1
      match decDigit ip (digitAt ut ip) with
      | some (false, m) =>
        if ((m >>> h) &&& 1) == 1 then
          let hd := 17 + smaskIdx h m
          ut :: (List.range 24).map fun y0 =>
            setDigit (setDigit ut h hd) ip (y0 + 1)
        else [ut]
      | _ => [ut]

inductive MapTree
  | leaf
  | node (l : MapTree) (k : Nat) (v : List (Nat × Nat × Nat)) (r : MapTree)

def insertSortPair : List (Nat × List (Nat × Nat × Nat)) → Nat × (Nat × Nat × Nat) → List (Nat × List (Nat × Nat × Nat))
  | [], (k, v) => [(k, [v])]
  | (k0, vs) :: rest, (k, v) =>
    if k == k0 then (k0, v :: vs) :: rest
    else if k < k0 then (k, [v]) :: (k0, vs) :: rest
    else (k0, vs) :: insertSortPair rest (k, v)

def groupedTransfers : List (Nat × List (Nat × Nat × Nat)) :=
  transfersRaw.foldl (fun acc (t, h, i1, p) => insertSortPair acc (t, (h, i1, p))) []

def mkMapTreeAux : List (Nat × List (Nat × Nat × Nat)) → Nat → List (Nat × List (Nat × Nat × Nat)) × MapTree
  | xs, 0 => (xs, .leaf)
  | xs, n + 1 =>
    let half := n / 2
    let (ys, l) := mkMapTreeAux xs half
    match ys with
    | [] => ([], l)
    | (k, vs) :: zs =>
      let (ws, r) := mkMapTreeAux zs (n - half)
      (ws, .node l k vs r)

def transferTree : MapTree := (mkMapTreeAux groupedTransfers groupedTransfers.length).2

def lookupTransfer (k : Nat) : MapTree → List (Nat × Nat × Nat)
  | .leaf => []
  | .node l x vs r =>
    if k == x then vs
    else if k < x then lookupTransfer k l
    else lookupTransfer k r

def creditRawNat (t : Nat) : Nat :=
  (lookupTransfer t transferTree).foldl (fun acc (h, i1, p) =>
      let b := if i1 == 0 then budgetAt t h else 1
      acc + p * b) 0

def priceLookupNat (ut h i1 : Nat) : Nat :=
  (lookupTransfer ut transferTree).foldl (fun acc (h', i1', p) =>
      if h' == h && i1' == i1 then acc + p else acc) 0

def debitRawNat (t : Nat) : Nat :=
  [0, 1, 2, 3].foldl (fun acc h =>
    match decDigit h (digitAt t h) with
    | none => acc
    | some (sing, m) =>
      let par := setDigit t h 0
      let acc1 := if sing then acc + priceLookupNat par h 0 else acc
      [0, 1, 2, 3].foldl (fun acc2 i =>
        if i == h || digitAt t i == 0 then acc2
        else
          let ut := setDigit par i (m + 1)
          let acc3 := acc2 + priceLookupNat ut h 0
          if sing then acc3 + priceLookupNat ut h (i + 1) else acc3) acc1) 0

def rawPN (t : Nat) : Nat × Nat :=
  let (sp, sn) := starPN (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3)
  (sp + creditRawNat t, sn + debitRawNat t)

def rawScore (t : Nat) : Int :=
  starSumSpec (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) +
    (creditRawNat t : Int) - (debitRawNat t : Int)

theorem rawScore_eq_rawPN (t : Nat) :
    rawScore t = ((rawPN t).1 : Int) - ((rawPN t).2 : Int) := by
  unfold rawScore rawPN
  dsimp only
  rw [← starPN_eq_starSumSpec (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3)]
  omega

def enumSingAux : List Nat → Nat → Nat → List Nat → Nat → List Nat
  | [], _, _, _, t => [t]
  | m :: ms, prevM, prevH, freeHeads, t =>
    let minH := if m == prevM then prevH + 1 else 0
    freeHeads.flatMap fun h =>
      if h >= minH && ((m >>> h) &&& 1) == 1 then
        let t' := setDigit t h (17 + smaskIdx h m)
        enumSingAux ms m h (freeHeads.filter (· != h)) t'
      else []

def enumGroupCode (g : Nat) : List Nat :=
  let nsCode := g % 83521
  let ssCode := g / 83521
  let d0 := nsCode % 17
  let d1 := (nsCode / 17) % 17
  let d2 := (nsCode / 289) % 17
  let d3 := (nsCode / 4913) % 17
  let baseT := d0 + 25 * (d1 + 25 * (d2 + 25 * d3))
  let freeHeads := [0, 1, 2, 3].filter fun h =>
    (match h with | 0 => d0 | 1 => d1 | 2 => d2 | _ => d3) == 0
  let s0 := ssCode % 17
  let s1 := (ssCode / 17) % 17
  let s2 := (ssCode / 289) % 17
  let s3 := (ssCode / 4913) % 17
  let ss := ([s0, s1, s2, s3].filter (· > 0)).map (· - 1)
  enumSingAux ss 16 0 freeHeads baseT

def groupPN (g : Nat) : Nat × Nat :=
  (enumGroupCode g).foldl (fun (ap, an) t =>
    let (rp, rn) := rawPN t
    (ap + rp, an + rn)) (0, 0)

def groupScore (g : Nat) : Int :=
  ((enumGroupCode g).map rawScore).sum

theorem groupScore_eq_groupPN (g : Nat) :
    groupScore g = ((groupPN g).1 : Int) - ((groupPN g).2 : Int) := by
  unfold groupScore groupPN
  suffices h : ∀ (ts : List Nat) (ap an : Nat),
      let r := ts.foldl (fun (p : Nat × Nat) t => let rp := rawPN t; (p.1 + rp.1, p.2 + rp.2)) (ap, an)
      ((r.1 : Int) - (r.2 : Int)) = ((ap : Int) - (an : Int)) + (ts.map rawScore).sum by
    simpa using (h (enumGroupCode g) 0 0).symm
  intro ts
  induction ts with
  | nil => intro ap an; simp
  | cons t ts ih =>
    intro ap an
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, rawScore_eq_rawPN]
    omega

def checkBucketPair (b1 b2 : List Nat) : Bool :=
  (b1.all fun g => let (p, n) := groupPN g; n <= p) &&
  (b2.all fun g => let (p, n) := groupPN g; n <= p)

def rawTypesForEndCode (code : Nat) : List Nat :=
  let e0 := code % 17
  let e1 := (code / 17) % 17
  let e2 := (code / 289) % 17
  let e3 := (code / 4913) % 17
  let choices := fun h e =>
    if e == 0 then [0]
    else if (((e - 1) >>> h) &&& 1) == 1 then [e, 17 + smaskIdx h (e - 1)]
    else [e]
  (choices 0 e0).flatMap fun d0 =>
    (choices 1 e1).flatMap fun d1 =>
      (choices 2 e2).flatMap fun d2 =>
        (choices 3 e3).map fun d3 =>
          d0 + 25 * (d1 + 25 * (d2 + 25 * d3))


set_option maxHeartbeats 20000000 in
private theorem check_flagc_bundle :
    (transfersRaw.length == 183 && transfersRaw.all validTransfer) = true ∧
    (tgBuckets.all strictInc) = true ∧
    (transfersRaw.all fun tr => (fwdFromTransfer tr).all fun t => inTouchedGroups (groupCode t)) = true ∧
    (negEndsCodes.all fun c => (rawTypesForEndCode c).all fun t => inTouchedGroups (groupCode t)) = true ∧
    groupPN 0 = (2592, 216) ∧
    strictInc (groupedTransfers.map Prod.fst) = true ∧
    (groupedTransfers.all fun p => p.2 == (transfersRaw.filter (fun tr => tr.1 == p.1)).reverse.map (fun tr => (tr.2.1, tr.2.2.1, tr.2.2.2))) = true ∧
    (transfersRaw.all fun tr => groupedTransfers.any (fun p => p.1 == tr.1)) = true ∧
    checkBucketPair tgB0 tgB1 = true ∧
    checkBucketPair tgB2 tgB3 = true ∧
    checkBucketPair tgB4 tgB5 = true ∧
    checkBucketPair tgB6 tgB7 = true ∧
    checkBucketPair tgB8 tgB9 = true ∧
    checkBucketPair tgB10 tgB11 = true ∧
    checkBucketPair tgB12 tgB13 = true ∧
    checkBucketPair tgB14 tgB15 = true ∧
    checkBucketPair tgB16 tgB17 = true ∧
    checkBucketPair tgB18 tgB19 = true ∧
    checkBucketPair tgB20 tgB21 = true ∧
    checkBucketPair tgB22 tgB23 = true ∧
    checkBucketPair tgB24 tgB25 = true ∧
    checkBucketPair tgB26 tgB27 = true ∧
    checkBucketPair tgB28 tgB29 = true ∧
    checkBucketPair tgB30 tgB31 = true ∧
    checkBucketPair tgB32 tgB33 = true ∧
    checkBucketPair tgB34 tgB35 = true ∧
    checkBucketPair tgB36 tgB37 = true ∧
    checkBucketPair tgB38 tgB39 = true ∧
    checkBucketPair tgB40 tgB41 = true ∧
    checkBucketPair tgB42 tgB43 = true ∧
    checkBucketPair tgB44 tgB45 = true ∧
    checkBucketPair tgB46 tgB47 = true ∧
    checkBucketPair tgB48 tgB49 = true ∧
    checkBucketPair tgB50 tgB51 = true ∧
    checkBucketPair tgB52 tgB53 = true ∧
    checkBucketPair tgB54 tgB55 = true ∧
    checkBucketPair tgB56 tgB57 = true ∧
    checkBucketPair tgB58 tgB59 = true ∧
    checkBucketPair tgB60 tgB61 = true ∧
    checkBucketPair tgB62 tgB63 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem validTransfers_true : (transfersRaw.length == 183 && transfersRaw.all validTransfer) = true := check_flagc_bundle.1
theorem check_buckets_inc : (tgBuckets.all strictInc) = true := check_flagc_bundle.2.1
theorem check_touched_cov : (transfersRaw.all fun tr => (fwdFromTransfer tr).all fun t => inTouchedGroups (groupCode t)) = true := check_flagc_bundle.2.2.1
theorem check_neg_ends_cov : (negEndsCodes.all fun c => (rawTypesForEndCode c).all fun t => inTouchedGroups (groupCode t)) = true := check_flagc_bundle.2.2.2.1
theorem check_empty_group : groupPN 0 = (2592, 216) := check_flagc_bundle.2.2.2.2.1
theorem groupedTransfers_strict' : strictInc (groupedTransfers.map Prod.fst) = true := check_flagc_bundle.2.2.2.2.2.1
theorem groupedTransfers_eq_filter' : (groupedTransfers.all fun p => p.2 == (transfersRaw.filter (fun tr => tr.1 == p.1)).reverse.map (fun tr => (tr.2.1, tr.2.2.1, tr.2.2.2))) = true := check_flagc_bundle.2.2.2.2.2.2.1
theorem transfersRaw_has_groupedKey' : (transfersRaw.all fun tr => groupedTransfers.any (fun p => p.1 == tr.1)) = true := check_flagc_bundle.2.2.2.2.2.2.2.1
theorem check_tg_p0 : checkBucketPair tgB0 tgB1 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.1
theorem check_tg_p1 : checkBucketPair tgB2 tgB3 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p2 : checkBucketPair tgB4 tgB5 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p3 : checkBucketPair tgB6 tgB7 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p4 : checkBucketPair tgB8 tgB9 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p5 : checkBucketPair tgB10 tgB11 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p6 : checkBucketPair tgB12 tgB13 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p7 : checkBucketPair tgB14 tgB15 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p8 : checkBucketPair tgB16 tgB17 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p9 : checkBucketPair tgB18 tgB19 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p10 : checkBucketPair tgB20 tgB21 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p11 : checkBucketPair tgB22 tgB23 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p12 : checkBucketPair tgB24 tgB25 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p13 : checkBucketPair tgB26 tgB27 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p14 : checkBucketPair tgB28 tgB29 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p15 : checkBucketPair tgB30 tgB31 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p16 : checkBucketPair tgB32 tgB33 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p17 : checkBucketPair tgB34 tgB35 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p18 : checkBucketPair tgB36 tgB37 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p19 : checkBucketPair tgB38 tgB39 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p20 : checkBucketPair tgB40 tgB41 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p21 : checkBucketPair tgB42 tgB43 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p22 : checkBucketPair tgB44 tgB45 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p23 : checkBucketPair tgB46 tgB47 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p24 : checkBucketPair tgB48 tgB49 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p25 : checkBucketPair tgB50 tgB51 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p26 : checkBucketPair tgB52 tgB53 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p27 : checkBucketPair tgB54 tgB55 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p28 : checkBucketPair tgB56 tgB57 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p29 : checkBucketPair tgB58 tgB59 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p30 : checkBucketPair tgB60 tgB61 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem check_tg_p31 : checkBucketPair tgB62 tgB63 = true := check_flagc_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end OMA.Reid.Four.FlagCKernel



/-!
# Flag-C Replay Lemmas (Init-only)

Pure Init soundness lemmas for FlagCKernel: BST lookup equivalence, creditRawNat_eq_sum,
debitRawNat_eq_sum, groupScore_nonneg_of_inTouchedGroups, and 
awScore_nonneg_of_not_inTouchedGroups.
-/

namespace OMA.Reid.Four.FlagC

open OMA.Reid.Four.FlagCKernel



private theorem list_sum_eq_zero_iff : ∀ l : List Nat, l.sum = 0 ↔ ∀ x ∈ l, x = 0
  | [] => by simp
  | a :: as => by
    simp only [List.sum_cons, Nat.add_eq_zero_iff, List.mem_cons, forall_eq_or_imp]
    rw [list_sum_eq_zero_iff as]

private theorem decDigit_some_false {h d m : Nat} (hd : decDigit h d = some (false, m)) :
    d ≠ 0 ∧ d ≤ 16 ∧ m = d - 1 := by
  unfold decDigit at hd
  by_cases h0 : d = 0
  · simp [h0] at hd
  · have hb0 : (d == 0) = false := beq_eq_false_iff_ne.2 h0
    by_cases h16 : d ≤ 16
    · simp [hb0, h16] at hd; exact ⟨h0, h16, hd.symm⟩
    · simp [hb0, h16] at hd

private theorem decDigit_some_true {h d m : Nat} (hd : decDigit h d = some (true, m)) :
    17 ≤ d ∧ m = smask h (d - 17) := by
  unfold decDigit at hd
  by_cases h0 : d = 0
  · simp [h0] at hd
  · have hb0 : (d == 0) = false := beq_eq_false_iff_ne.2 h0
    by_cases h16 : d ≤ 16
    · simp [hb0, h16] at hd
    · simp [hb0, h16] at hd; exact ⟨by omega, hd.symm⟩

private theorem strictInc_pairwise : ∀ xs : List Nat, strictInc xs = true → xs.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: rest, h => by
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := strictInc_pairwise (b :: rest) h.2
    refine List.pairwise_cons.2 ⟨?_, hp⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 hp).1 z hz')

private theorem pairwise_strictInc : ∀ l : List Nat, l.Pairwise (· < ·) → strictInc l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(List.pairwise_cons.1 h).1 b List.mem_cons_self,
      pairwise_strictInc (b :: rest) (List.pairwise_cons.1 h).2⟩

private theorem mkTreeAux_spec : ∀ (m : Nat) (xs : List Nat), m ≤ xs.length →
    strictInc xs = true →
    ∃ pref : List Nat, xs = pref ++ (mkTreeAux xs m).1 ∧ pref.length = m ∧
      ∀ g, treeMem g (mkTreeAux xs m).2 = true ↔ g ∈ pref := by
  intro m
  refine Nat.strongRecOn m fun m ih => by
    intro xs hm hinc
    cases m with
    | zero =>
      refine ⟨[], by simp [mkTreeAux], rfl, fun g => by simp [mkTreeAux, treeMem]⟩
    | succ n =>
      let half := n / 2
      have hhalf_lt : half < n + 1 := by omega
      have hhalf_le : half ≤ xs.length := by omega
      have ih1 := ih half hhalf_lt xs hhalf_le hinc
      rcases ih1 with ⟨prefL, hxsL, hlenL, hmemL⟩
      cases hys : (mkTreeAux xs half).1 with
      | nil =>
        exfalso
        have hlen := congrArg List.length hxsL
        rw [hys, List.append_nil, hlenL] at hlen
        omega
      | cons k zs =>
        have hxs_split : xs = prefL ++ k :: zs := by rw [← hys]; exact hxsL
        have hinc_zs : strictInc zs = true := by
          have hpw := strictInc_pairwise xs hinc
          rw [hxs_split] at hpw
          have hpw_r := (List.pairwise_append.1 hpw).2.1
          exact pairwise_strictInc zs (List.pairwise_cons.1 hpw_r).2
        have hrem_lt : n - half < n + 1 := by omega
        have hrem_le : n - half ≤ zs.length := by
          have hlen := congrArg List.length hxs_split
          rw [List.length_append, hlenL, List.length_cons] at hlen
          omega
        have ih2 := ih (n - half) hrem_lt zs hrem_le hinc_zs
        rcases ih2 with ⟨prefR, hzsR, hlenR, hmemR⟩
        have hres : mkTreeAux xs (n + 1) =
            ((mkTreeAux zs (n - half)).1, .node (mkTreeAux xs half).2 k (mkTreeAux zs (n - half)).2) := by
          rw [mkTreeAux]
          simp only [half, hys]
        refine ⟨prefL ++ k :: prefR, ?_, ?_, ?_⟩
        · conv => lhs; rw [hxs_split]; rw [hzsR]
          rw [hres]; simp [List.append_assoc]
        · rw [List.length_append, List.length_cons, hlenL, hlenR]
          omega
        · intro g
          rw [hres]
          have hpw := strictInc_pairwise xs hinc
          rw [hxs_split, hzsR] at hpw
          have hltL : ∀ x ∈ prefL, x < k := fun x hx =>
            (List.pairwise_append.1 hpw).2.2 x hx k List.mem_cons_self
          have hltR : ∀ y ∈ prefR, k < y := fun y hy =>
            (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 y (List.mem_append_left _ hy)
          simp only [treeMem, List.mem_append, List.mem_cons]
          by_cases hgk : g = k
          · subst hgk; simp
          · have hgk_b : (g == k) = false := beq_eq_false_iff_ne.2 hgk
            simp only [hgk_b, Bool.false_eq_true, ↓reduceIte, hgk, false_or]
            by_cases hlt : g < k
            · have hnotR : g ∉ prefR := fun hr => by have := hltR g hr; omega
              simp [hlt, hmemL, hnotR]
            · have hnotL : g ∉ prefL := fun hl => by have := hltL g hl; omega
              simp [hlt, hmemR, hnotL]

private theorem treeMem_mkTree_iff (xs : List Nat) (hinc : strictInc xs = true) (g : Nat) :
    treeMem g (mkTree xs) = true ↔ g ∈ xs := by
  have h := mkTreeAux_spec xs.length xs (Nat.le_refl _) hinc
  rcases h with ⟨pref, hxs, hlen, hmem⟩
  have hnil : (mkTreeAux xs xs.length).1 = [] := by
    have := congrArg List.length hxs
    rw [List.length_append, hlen] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil, List.append_nil] at hxs
  unfold mkTree
  rw [← hxs] at hmem
  exact hmem g

private theorem bucket_nonneg_of_check {b1 b2 : List Nat} (hc : checkBucketPair b1 b2 = true) :
    (∀ g ∈ b1, 0 ≤ groupScore g) ∧ (∀ g ∈ b2, 0 ≤ groupScore g) := by
  simp only [checkBucketPair, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  constructor
  · intro g hg
    have hle := hc.1 g hg
    rw [groupScore_eq_groupPN]
    omega
  · intro g hg
    have hle := hc.2 g hg
    rw [groupScore_eq_groupPN]
    omega

theorem groupScore_nonneg_of_inTouchedGroups {g : Nat} (hg : inTouchedGroups g = true) :
    0 ≤ groupScore g := by
  have hinc : ∀ b ∈ tgBuckets, strictInc b = true := List.all_eq_true.1 check_buckets_inc
  simp only [tgBuckets, List.mem_cons, List.not_mem_nil, or_false] at hinc
  have hmod : g % 64 < 64 := Nat.mod_lt g (by decide)
  rcases (by omega :
    g % 64 = 0 ∨ g % 64 = 1 ∨ g % 64 = 2 ∨ g % 64 = 3 ∨
    g % 64 = 4 ∨ g % 64 = 5 ∨ g % 64 = 6 ∨ g % 64 = 7 ∨
    g % 64 = 8 ∨ g % 64 = 9 ∨ g % 64 = 10 ∨ g % 64 = 11 ∨
    g % 64 = 12 ∨ g % 64 = 13 ∨ g % 64 = 14 ∨ g % 64 = 15 ∨
    g % 64 = 16 ∨ g % 64 = 17 ∨ g % 64 = 18 ∨ g % 64 = 19 ∨
    g % 64 = 20 ∨ g % 64 = 21 ∨ g % 64 = 22 ∨ g % 64 = 23 ∨
    g % 64 = 24 ∨ g % 64 = 25 ∨ g % 64 = 26 ∨ g % 64 = 27 ∨
    g % 64 = 28 ∨ g % 64 = 29 ∨ g % 64 = 30 ∨ g % 64 = 31 ∨
    g % 64 = 32 ∨ g % 64 = 33 ∨ g % 64 = 34 ∨ g % 64 = 35 ∨
    g % 64 = 36 ∨ g % 64 = 37 ∨ g % 64 = 38 ∨ g % 64 = 39 ∨
    g % 64 = 40 ∨ g % 64 = 41 ∨ g % 64 = 42 ∨ g % 64 = 43 ∨
    g % 64 = 44 ∨ g % 64 = 45 ∨ g % 64 = 46 ∨ g % 64 = 47 ∨
    g % 64 = 48 ∨ g % 64 = 49 ∨ g % 64 = 50 ∨ g % 64 = 51 ∨
    g % 64 = 52 ∨ g % 64 = 53 ∨ g % 64 = 54 ∨ g % 64 = 55 ∨
    g % 64 = 56 ∨ g % 64 = 57 ∨ g % 64 = 58 ∨ g % 64 = 59 ∨
    g % 64 = 60 ∨ g % 64 = 61 ∨ g % 64 = 62 ∨ g % 64 = 63) with
    h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p0).1 g ((treeMem_mkTree_iff tgB0 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p0).2 g ((treeMem_mkTree_iff tgB1 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p1).1 g ((treeMem_mkTree_iff tgB2 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p1).2 g ((treeMem_mkTree_iff tgB3 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p2).1 g ((treeMem_mkTree_iff tgB4 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p2).2 g ((treeMem_mkTree_iff tgB5 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p3).1 g ((treeMem_mkTree_iff tgB6 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p3).2 g ((treeMem_mkTree_iff tgB7 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p4).1 g ((treeMem_mkTree_iff tgB8 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p4).2 g ((treeMem_mkTree_iff tgB9 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p5).1 g ((treeMem_mkTree_iff tgB10 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p5).2 g ((treeMem_mkTree_iff tgB11 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p6).1 g ((treeMem_mkTree_iff tgB12 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p6).2 g ((treeMem_mkTree_iff tgB13 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p7).1 g ((treeMem_mkTree_iff tgB14 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p7).2 g ((treeMem_mkTree_iff tgB15 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p8).1 g ((treeMem_mkTree_iff tgB16 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p8).2 g ((treeMem_mkTree_iff tgB17 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p9).1 g ((treeMem_mkTree_iff tgB18 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p9).2 g ((treeMem_mkTree_iff tgB19 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p10).1 g ((treeMem_mkTree_iff tgB20 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p10).2 g ((treeMem_mkTree_iff tgB21 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p11).1 g ((treeMem_mkTree_iff tgB22 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p11).2 g ((treeMem_mkTree_iff tgB23 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p12).1 g ((treeMem_mkTree_iff tgB24 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p12).2 g ((treeMem_mkTree_iff tgB25 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p13).1 g ((treeMem_mkTree_iff tgB26 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p13).2 g ((treeMem_mkTree_iff tgB27 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p14).1 g ((treeMem_mkTree_iff tgB28 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p14).2 g ((treeMem_mkTree_iff tgB29 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p15).1 g ((treeMem_mkTree_iff tgB30 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p15).2 g ((treeMem_mkTree_iff tgB31 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p16).1 g ((treeMem_mkTree_iff tgB32 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p16).2 g ((treeMem_mkTree_iff tgB33 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p17).1 g ((treeMem_mkTree_iff tgB34 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p17).2 g ((treeMem_mkTree_iff tgB35 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p18).1 g ((treeMem_mkTree_iff tgB36 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p18).2 g ((treeMem_mkTree_iff tgB37 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p19).1 g ((treeMem_mkTree_iff tgB38 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p19).2 g ((treeMem_mkTree_iff tgB39 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p20).1 g ((treeMem_mkTree_iff tgB40 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p20).2 g ((treeMem_mkTree_iff tgB41 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p21).1 g ((treeMem_mkTree_iff tgB42 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p21).2 g ((treeMem_mkTree_iff tgB43 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p22).1 g ((treeMem_mkTree_iff tgB44 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p22).2 g ((treeMem_mkTree_iff tgB45 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p23).1 g ((treeMem_mkTree_iff tgB46 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p23).2 g ((treeMem_mkTree_iff tgB47 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p24).1 g ((treeMem_mkTree_iff tgB48 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p24).2 g ((treeMem_mkTree_iff tgB49 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p25).1 g ((treeMem_mkTree_iff tgB50 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p25).2 g ((treeMem_mkTree_iff tgB51 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p26).1 g ((treeMem_mkTree_iff tgB52 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p26).2 g ((treeMem_mkTree_iff tgB53 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p27).1 g ((treeMem_mkTree_iff tgB54 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p27).2 g ((treeMem_mkTree_iff tgB55 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p28).1 g ((treeMem_mkTree_iff tgB56 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p28).2 g ((treeMem_mkTree_iff tgB57 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p29).1 g ((treeMem_mkTree_iff tgB58 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p29).2 g ((treeMem_mkTree_iff tgB59 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p30).1 g ((treeMem_mkTree_iff tgB60 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p30).2 g ((treeMem_mkTree_iff tgB61 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p31).1 g ((treeMem_mkTree_iff tgB62 (hinc _ (by simp)) g).1 hg)
  · rw [inTouchedGroups, h] at hg; exact (bucket_nonneg_of_check check_tg_p31).2 g ((treeMem_mkTree_iff tgB63 (hinc _ (by simp)) g).1 hg)

theorem flagC_empty_group_score : groupScore 0 = 2376 := by
  rw [groupScore_eq_groupPN, check_empty_group]
  decide

private theorem groupedTransfers_strict :
    strictInc (groupedTransfers.map Prod.fst) = true :=
  groupedTransfers_strict'

private theorem groupedTransfers_eq_filter :
    (groupedTransfers.all fun p =>
      p.2 == (transfersRaw.filter (fun tr => tr.1 == p.1)).reverse.map
        (fun tr => (tr.2.1, tr.2.2.1, tr.2.2.2))) = true :=
  groupedTransfers_eq_filter'

private theorem transfersRaw_has_groupedKey :
    (transfersRaw.all fun tr => groupedTransfers.any (fun p => p.1 == tr.1)) = true :=
  transfersRaw_has_groupedKey'

private theorem mkMapTreeAux_spec : ∀ (m : Nat) (xs : List (Nat × List (Nat × Nat × Nat))),
    m ≤ xs.length → strictInc (xs.map Prod.fst) = true →
    ∃ pref : List (Nat × List (Nat × Nat × Nat)), xs = pref ++ (mkMapTreeAux xs m).1 ∧ pref.length = m ∧
      ∀ k, (lookupTransfer k (mkMapTreeAux xs m).2 = [] ∧ k ∉ pref.map Prod.fst) ∨
           (k, lookupTransfer k (mkMapTreeAux xs m).2) ∈ pref := by
  intro m
  refine Nat.strongRecOn m fun m ih => by
    intro xs hm hinc
    cases m with
    | zero =>
      refine ⟨[], by simp [mkMapTreeAux], rfl, fun k => Or.inl ⟨by simp [mkMapTreeAux, lookupTransfer], by simp⟩⟩
    | succ n =>
      let half := n / 2
      have hhalf_lt : half < n + 1 := by omega
      have hhalf_le : half ≤ xs.length := by omega
      have ih1 := ih half hhalf_lt xs hhalf_le hinc
      rcases ih1 with ⟨prefL, hxsL, hlenL, hlookL⟩
      cases hys : (mkMapTreeAux xs half).1 with
      | nil =>
        exfalso
        have hlen := congrArg List.length hxsL
        rw [hys, List.append_nil, hlenL] at hlen
        omega
      | cons kv zs =>
        rcases kv with ⟨k0, vs0⟩
        have hxs_split : xs = prefL ++ (k0, vs0) :: zs := by rw [← hys]; exact hxsL
        have hinc_zs : strictInc (zs.map Prod.fst) = true := by
          have hpw := strictInc_pairwise (xs.map Prod.fst) hinc
          rw [hxs_split, List.map_append, List.map_cons] at hpw
          have hpw_r := (List.pairwise_append.1 hpw).2.1
          exact pairwise_strictInc (zs.map Prod.fst) (List.pairwise_cons.1 hpw_r).2
        have hrem_lt : n - half < n + 1 := by omega
        have hrem_le : n - half ≤ zs.length := by
          have hlen := congrArg List.length hxs_split
          rw [List.length_append, hlenL, List.length_cons] at hlen
          omega
        have ih2 := ih (n - half) hrem_lt zs hrem_le hinc_zs
        rcases ih2 with ⟨prefR, hzsR, hlenR, hlookR⟩
        have hres : mkMapTreeAux xs (n + 1) =
            ((mkMapTreeAux zs (n - half)).1,
              .node (mkMapTreeAux xs half).2 k0 vs0 (mkMapTreeAux zs (n - half)).2) := by
          rw [mkMapTreeAux]
          simp only [half, hys]
        refine ⟨prefL ++ (k0, vs0) :: prefR, ?_, ?_, ?_⟩
        · conv => lhs; rw [hxs_split]; rw [hzsR]
          rw [hres]; simp [List.append_assoc]
        · rw [List.length_append, List.length_cons, hlenL, hlenR]; omega
        · intro k
          rw [hres]
          have hpw := strictInc_pairwise (xs.map Prod.fst) hinc
          rw [hxs_split, hzsR, List.map_append, List.map_cons, List.map_append] at hpw
          have hltL : ∀ x ∈ prefL.map Prod.fst, x < k0 := fun x hx =>
            (List.pairwise_append.1 hpw).2.2 x hx k0 List.mem_cons_self
          have hltR : ∀ y ∈ prefR.map Prod.fst, k0 < y := fun y hy =>
            (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 y (List.mem_append_left _ hy)
          simp only [lookupTransfer]
          by_cases hk : k = k0
          · subst hk
            simp only [beq_self_eq_true, ↓reduceIte]
            right; simp
          · have hkb : (k == k0) = false := beq_eq_false_iff_ne.2 hk
            simp only [hkb, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : k < k0
            · simp only [hlt, ↓reduceIte]
              have hnotR : k ∉ prefR.map Prod.fst := fun hr => by have := hltR k hr; omega
              rcases hlookL k with ⟨h0, hnotL⟩ | hinL
              · left; exact ⟨h0, by simp [hk, hnotL, hnotR]⟩
              · right; exact List.mem_append_left _ hinL
            · simp only [hlt, ↓reduceIte]
              have hnotL : k ∉ prefL.map Prod.fst := fun hl => by have := hltL k hl; omega
              rcases hlookR k with ⟨h0, hnotR⟩ | hinR
              · left; exact ⟨h0, by simp [hk, hnotL, hnotR]⟩
              · right; exact List.mem_append_right _ (List.mem_cons_of_mem _ hinR)

private theorem lookupTransfer_eq_filter (k : Nat) :
    ∃ vs : List (Nat × Nat × Nat),
      lookupTransfer k transferTree = vs ∧
      (∀ (f : Nat × Nat × Nat → Nat),
        (vs.map f).sum = ((transfersRaw.filter (fun tr => tr.1 == k)).map
          (fun tr => f (tr.2.1, tr.2.2.1, tr.2.2.2))).sum) := by
  have hspec := mkMapTreeAux_spec groupedTransfers.length groupedTransfers (Nat.le_refl _)
    groupedTransfers_strict
  rcases hspec with ⟨pref, hxs, hlen, hlook⟩
  have hnil : (mkMapTreeAux groupedTransfers groupedTransfers.length).1 = [] := by
    have := congrArg List.length hxs
    rw [List.length_append, hlen] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil, List.append_nil] at hxs
  have hgt_all := List.all_eq_true.1 groupedTransfers_eq_filter
  have hhas_all := List.all_eq_true.1 transfersRaw_has_groupedKey
  rcases hlook k with ⟨h0, hnot⟩ | hin
  · refine ⟨[], h0, fun f => ?_⟩
    have hfilt : transfersRaw.filter (fun tr => tr.1 == k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro tr htr
      have hk := hhas_all tr htr
      rw [hxs, List.any_eq_true] at hk
      obtain ⟨p, hp, hpk⟩ := hk
      have hp_eq : p.1 = tr.1 := beq_iff_eq.1 hpk
      intro htr_eq
      apply hnot
      rw [List.mem_map]
      exact ⟨p, hp, hp_eq.trans (beq_iff_eq.1 htr_eq)⟩
    rw [hfilt]
    simp
  · refine ⟨lookupTransfer k transferTree, rfl, fun f => ?_⟩
    have hmem : (k, lookupTransfer k transferTree) ∈ groupedTransfers := by rw [hxs]; exact hin
    have hfilt_eq := beq_iff_eq.1 (hgt_all (k, lookupTransfer k transferTree) hmem)
    dsimp only at hfilt_eq
    rw [hfilt_eq, List.map_reverse, List.map_reverse, List.sum_reverse, List.map_map]
    rfl

private theorem foldl_add_eq_sum {α : Type _} (l : List α) (f : α → Nat) (acc : Nat) :
    l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem creditRawNat_eq_sum (u : Nat) :
    creditRawNat u =
      (transfersRaw.map fun tr =>
        if tr.1 == u then tr.2.2.2 * (if tr.2.2.1 == 0 then budgetAt tr.1 tr.2.1 else 1) else 0).sum := by
  unfold creditRawNat
  obtain ⟨vs, hvs_eq, hvs_sum⟩ := lookupTransfer_eq_filter u
  rw [hvs_eq]
  have hfold : vs.foldl (fun acc (x : Nat × Nat × Nat) =>
      let b := if x.2.1 == 0 then budgetAt u x.1 else 1
      acc + x.2.2 * b) 0 =
      (vs.map fun x => x.2.2 * (if x.2.1 == 0 then budgetAt u x.1 else 1)).sum := by
    have := foldl_add_eq_sum vs (fun x => x.2.2 * (if x.2.1 == 0 then budgetAt u x.1 else 1)) 0
    simpa using this
  rw [hfold, hvs_sum (fun x => x.2.2 * (if x.2.1 == 0 then budgetAt u x.1 else 1))]
  clear hvs_eq hvs_sum hfold vs
  induction transfersRaw with
  | nil => simp
  | cons tr trs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases htru : tr.1 == u
    · have htru' : tr.1 = u := beq_iff_eq.1 htru
      simp only [htru', beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · simp only [htru, Bool.false_eq_true, ↓reduceIte, ih, Nat.zero_add]

theorem priceLookupNat_eq_sum (ut h i1 : Nat) :
    priceLookupNat ut h i1 =
      (transfersRaw.map fun tr =>
        if tr.1 == ut && tr.2.1 == h && tr.2.2.1 == i1 then tr.2.2.2 else 0).sum := by
  unfold priceLookupNat
  obtain ⟨vs, hvs_eq, hvs_sum⟩ := lookupTransfer_eq_filter ut
  rw [hvs_eq]
  have hfold : vs.foldl (fun acc (x : Nat × Nat × Nat) =>
      if x.1 == h && x.2.1 == i1 then acc + x.2.2 else acc) 0 =
      (vs.map fun x => if x.1 == h && x.2.1 == i1 then x.2.2 else 0).sum := by
    have hstep : ∀ (l : List (Nat × Nat × Nat)) (acc : Nat),
        l.foldl (fun a x => if x.1 == h && x.2.1 == i1 then a + x.2.2 else a) acc =
        acc + (l.map fun x => if x.1 == h && x.2.1 == i1 then x.2.2 else 0).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        cases (x.1 == h && x.2.1 == i1) <;> simp <;> omega
    simpa using hstep vs 0
  rw [hfold, hvs_sum (fun x => if x.1 == h && x.2.1 == i1 then x.2.2 else 0)]
  clear hvs_eq hvs_sum hfold vs
  induction transfersRaw with
  | nil => simp
  | cons tr trs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases htru : tr.1 == ut
    · simp only [htru, Bool.true_and, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · simp only [htru, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih, Nat.zero_add]

/-- Explicit per-transfer child inverse multiplicity bound matching `debitRawNat`. -/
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

private theorem list_map_zero_sum {α : Type _} (l : List α) : (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem list_sum_map_swap {α β : Type _} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons _ _ ihy =>
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.zero_add] at ihy ⊢
      exact ihy
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      omega

theorem validTransfers_spec :
    ∀ tr ∈ transfersRaw, tr.1 < 390625 ∧ tr.2.1 < 4 ∧ tr.2.2.1 < 5 ∧ 0 < tr.2.2.2 ∧
      digitAt tr.1 tr.2.1 = 0 ∧
      (tr.2.2.1 = 0 → 0 < budgetAt tr.1 tr.2.1) ∧
      (tr.2.2.1 ≠ 0 → tr.2.2.1 - 1 ≠ tr.2.1 ∧
        ∃ m, decDigit (tr.2.2.1 - 1) (digitAt tr.1 (tr.2.2.1 - 1)) = some (false, m) ∧
             ((m >>> tr.2.1) &&& 1) = 1) := by
  have h : ∀ tr ∈ transfersRaw, validTransfer tr = true := by
    have hv := validTransfers_true
    simp only [Bool.and_eq_true, List.all_eq_true] at hv
    exact hv.2
  intro tr htr
  have htr' := h tr htr
  rcases tr with ⟨t, h0, i1, p⟩
  simp only [validTransfer, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htr'
  rcases htr' with ⟨⟨⟨⟨⟨ht, hh⟩, hi1⟩, hp⟩, hdig⟩, hrest⟩
  refine ⟨ht, hh, hi1, hp, hdig, ?_, ?_⟩
  · intro hz; rw [if_pos hz] at hrest; exact of_decide_eq_true hrest
  · intro hnz
    rw [if_neg hnz] at hrest
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hrest
    refine ⟨hrest.1, ?_⟩
    cases hd : decDigit (i1 - 1) (digitAt t (i1 - 1)) with
    | none => simp [hd] at hrest
    | some sm =>
      rcases sm with ⟨sing, m⟩
      cases sing with
      | false =>
        simp only [hd] at hrest
        exact ⟨m, rfl, by simpa [beq_iff_eq] using hrest.2⟩
      | true => simp [hd] at hrest

private theorem sum_eq_ite_mem {α : Type _} [DecidableEq α] (l : List α) (x : α) (hx : x ∈ l)
    (hnd : l.Nodup) (f : α → Nat) :
    (l.map fun y => if y = x then f y else 0).sum = f x := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have hnd' := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 hx with rfl | hx'
    · have h0 : (as.map fun y => if y = x then f y else 0).sum = 0 := by
        rw [list_sum_eq_zero_iff]
        intro z hz
        rw [List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        by_cases hyx : y = x
        · exact absurd (hyx ▸ hy) hnd'.1
        · simp [hyx]
      simp [h0]
    · have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx')
      simp [hne.symm, ih hx' hnd'.2]

private theorem list_filter_length_eq_sum {α : Type _} (l : List α) (P : α → Bool) :
    (l.filter P).length = (l.map fun x => if P x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases P a <;> (simp [ih]; try omega)

theorem debitRawNat_eq_sum (t : Nat) :
    debitRawNat t = (transfersRaw.map fun tr => tr.2.2.2 * flagCInvBound tr.1 tr.2.1 tr.2.2.1 t).sum := by
  have hterm : ∀ tr ∈ transfersRaw,
      tr.2.2.2 * flagCInvBound tr.1 tr.2.1 tr.2.2.1 t =
      ([0, 1, 2, 3].map fun h =>
        match decDigit h (digitAt t h) with
        | none => 0
        | some (sing, m) =>
          let par := setDigit t h 0
          (if sing then (if tr.1 == par && tr.2.1 == h && tr.2.2.1 == 0 then tr.2.2.2 else 0) else 0) +
          ([0, 1, 2, 3].map fun i =>
            if i == h || digitAt t i == 0 then 0
            else
              let ut := setDigit par i (m + 1)
              (if tr.1 == ut && tr.2.1 == h && tr.2.2.1 == 0 then tr.2.2.2 else 0) +
              (if sing then (if tr.1 == ut && tr.2.1 == h && tr.2.2.1 == i + 1 then tr.2.2.2 else 0) else 0)).sum).sum := by
    intro tr htr
    obtain ⟨_, hh, hi1, _, _, _, _⟩ := validTransfers_spec tr htr
    rcases tr with ⟨ut, h0, i1, p⟩
    dsimp only at hh hi1 ⊢
    have h0mem : h0 ∈ [0, 1, 2, 3] := by
      rcases (by omega : h0 = 0 ∨ h0 = 1 ∨ h0 = 2 ∨ h0 = 3) with rfl | rfl | rfl | rfl <;> simp
    have hnd4 : ([0, 1, 2, 3] : List Nat).Nodup := by decide
    have h_zero : ∀ h' : Nat, h' ≠ h0 →
        (match decDigit h' (digitAt t h') with
         | none => 0
         | some (sing, m) =>
           let par := setDigit t h' 0
           (if sing then (if ut == par && h0 == h' && i1 == 0 then p else 0) else 0) +
           ([0, 1, 2, 3].map fun i =>
             if i == h' || digitAt t i == 0 then 0
             else
               let ut' := setDigit par i (m + 1)
               (if ut == ut' && h0 == h' && i1 == 0 then p else 0) +
               (if sing then (if ut == ut' && h0 == h' && i1 == i + 1 then p else 0) else 0)).sum) = 0 := by
      intro h' hne
      have hnb : (h0 == h') = false := beq_eq_false_iff_ne.2 hne.symm
      cases hd : decDigit h' (digitAt t h') with
      | none => rfl
      | some sm =>
        rcases sm with ⟨sing, m⟩
        dsimp only
        have h1 : (if sing = true then (if (ut == setDigit t h' 0 && h0 == h' && i1 == 0) = true then p else 0) else 0) = 0 := by
          cases sing <;> simp [hnb]
        have h2 : ([0, 1, 2, 3].map fun i =>
            if i == h' || digitAt t i == 0 then 0
            else
              let ut' := setDigit (setDigit t h' 0) i (m + 1)
              (if ut == ut' && h0 == h' && i1 == 0 then p else 0) +
              (if sing then (if ut == ut' && h0 == h' && i1 == i + 1 then p else 0) else 0)).sum = 0 := by
          rw [list_sum_eq_zero_iff]
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          cases sing <;> by_cases hskip : (i == h' || digitAt t i == 0) = true <;> simp [hskip, hnb]
        rw [h1, h2]
    have hrhs : ([0, 1, 2, 3].map fun h =>
        match decDigit h (digitAt t h) with
        | none => 0
        | some (sing, m) =>
          let par := setDigit t h 0
          (if sing then (if ut == par && h0 == h && i1 == 0 then p else 0) else 0) +
          ([0, 1, 2, 3].map fun i =>
            if i == h || digitAt t i == 0 then 0
            else
              let ut' := setDigit par i (m + 1)
              (if ut == ut' && h0 == h && i1 == 0 then p else 0) +
              (if sing then (if ut == ut' && h0 == h && i1 == i + 1 then p else 0) else 0)).sum).sum =
        match decDigit h0 (digitAt t h0) with
        | none => 0
        | some (sing, m) =>
          let par := setDigit t h0 0
          (if sing then (if ut == par && i1 == 0 then p else 0) else 0) +
          ([0, 1, 2, 3].map fun i =>
            if i == h0 || digitAt t i == 0 then 0
            else
              let ut' := setDigit par i (m + 1)
              (if ut == ut' && i1 == 0 then p else 0) +
              (if sing then (if ut == ut' && i1 == i + 1 then p else 0) else 0)).sum := by
      have hcongr : ([0, 1, 2, 3].map fun h =>
          match decDigit h (digitAt t h) with
          | none => 0
          | some (sing, m) =>
            let par := setDigit t h 0
            (if sing then (if ut == par && h0 == h && i1 == 0 then p else 0) else 0) +
            ([0, 1, 2, 3].map fun i =>
              if i == h || digitAt t i == 0 then 0
              else
                let ut' := setDigit par i (m + 1)
                (if ut == ut' && h0 == h && i1 == 0 then p else 0) +
                (if sing then (if ut == ut' && h0 == h && i1 == i + 1 then p else 0) else 0)).sum) =
          ([0, 1, 2, 3].map fun h => if h = h0 then
            match decDigit h (digitAt t h) with
            | none => 0
            | some (sing, m) =>
              let par := setDigit t h 0
              (if sing then (if ut == par && i1 == 0 then p else 0) else 0) +
              ([0, 1, 2, 3].map fun i =>
                if i == h || digitAt t i == 0 then 0
                else
                  let ut' := setDigit par i (m + 1)
                  (if ut == ut' && i1 == 0 then p else 0) +
                  (if sing then (if ut == ut' && i1 == i + 1 then p else 0) else 0)).sum
            else 0) := by
        refine List.map_congr_left fun h _ => ?_
        by_cases he : h = h0
        · subst he; simp
        · simp only [he, ↓reduceIte]
          exact h_zero h he
      rw [hcongr, sum_eq_ite_mem [0, 1, 2, 3] h0 h0mem hnd4]
    rw [hrhs]
    unfold flagCInvBound
    by_cases hi0 : i1 = 0
    · subst hi0
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hd : decDigit h0 (digitAt t h0) with
      | none => simp
      | some sm =>
        rcases sm with ⟨sing, m⟩
        dsimp only
        have hlen : ([0, 1, 2, 3].filter fun i =>
            !(i == h0) && digitAt t i != 0 && (setDigit (setDigit t h0 0) i (m + 1) == ut)).length =
            ([0, 1, 2, 3].map fun i =>
              if i == h0 || digitAt t i == 0 then 0
              else if setDigit (setDigit t h0 0) i (m + 1) == ut then 1 else 0).sum := by
          rw [list_filter_length_eq_sum]
          congr 1
          refine List.map_congr_left fun i _ => ?_
          by_cases h1 : i = h0 <;> by_cases h2 : digitAt t i = 0 <;>
            by_cases h3 : setDigit (setDigit t h0 0) i (m + 1) = ut <;>
            simp [h1, h2, h3, bne]
        rw [hlen]
        have hmul_sum : ∀ (l : List Nat) (f : Nat → Nat), p * (l.map f).sum = (l.map fun i => p * f i).sum := by
          intro l f
          induction l with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
        rw [Nat.mul_add, hmul_sum]
        congr 1
        · by_cases heq : ut = setDigit t h0 0
          · subst heq; cases sing <;> simp
          · have h1 : (setDigit t h0 0 == ut) = false := beq_eq_false_iff_ne.2 (Ne.symm heq)
            have h2 : (ut == setDigit t h0 0) = false := beq_eq_false_iff_ne.2 heq
            cases sing <;> simp [h1, h2]
        · congr 1
          refine List.map_congr_left fun i _ => ?_
          by_cases hih : (i == h0 || digitAt t i == 0) = true
          · simp [hih]
          · simp only [hih, Bool.false_eq_true, ↓reduceIte]
            by_cases heq : ut = setDigit (setDigit t h0 0) i (m + 1)
            · subst heq; cases sing <;> simp
            · have h1 : (setDigit (setDigit t h0 0) i (m + 1) == ut) = false :=
                beq_eq_false_iff_ne.2 (Ne.symm heq)
              have h2 : (ut == setDigit (setDigit t h0 0) i (m + 1)) = false :=
                beq_eq_false_iff_ne.2 heq
              cases sing <;> simp [h1, h2]
    · have hi0b : (i1 == 0) = false := beq_eq_false_iff_ne.2 hi0
      simp only [hi0b, Bool.false_eq_true, ↓reduceIte]
      let ip := i1 - 1
      have hip_lt : ip < 4 := by dsimp [ip]; omega
      have hip_mem : ip ∈ [0, 1, 2, 3] := by
        dsimp [ip]
        rcases (by omega : i1 - 1 = 0 ∨ i1 - 1 = 1 ∨ i1 - 1 = 2 ∨ i1 - 1 = 3) with h | h | h | h <;>
          simp [h]
      cases hd : decDigit h0 (digitAt t h0) with
      | none => simp
      | some sm =>
        rcases sm with ⟨sing, m⟩
        dsimp only
        have h_i_eq : ∀ i : Nat, (i1 == i + 1) = decide (i = ip) := fun i => by
          dsimp [ip]
          by_cases he : i = i1 - 1
          · subst he
            have hi1 : (i1 == i1 - 1 + 1) = true := beq_iff_eq.2 (by omega)
            simp [hi1]
          · have hne : i1 ≠ i + 1 := by omega
            rw [beq_eq_false_iff_ne.2 hne, decide_eq_false he]
        have hrhs_i : ([0, 1, 2, 3].map fun i =>
            if i == h0 || digitAt t i == 0 then 0
            else
              let ut' := setDigit (setDigit t h0 0) i (m + 1)
              (if ut == ut' && false then p else 0) +
              (if sing then (if ut == ut' && i1 == i + 1 then p else 0) else 0)).sum =
            if sing then
              (if ip == h0 || digitAt t ip == 0 then 0
               else if setDigit (setDigit t h0 0) ip (m + 1) == ut then p else 0)
            else 0 := by
          have hcongr : ([0, 1, 2, 3].map fun i =>
              if i == h0 || digitAt t i == 0 then 0
              else
                let ut' := setDigit (setDigit t h0 0) i (m + 1)
                (if ut == ut' && false then p else 0) +
                (if sing then (if ut == ut' && i1 == i + 1 then p else 0) else 0)) =
              ([0, 1, 2, 3].map fun i => if i = ip then
                if sing then
                  (if i == h0 || digitAt t i == 0 then 0
                   else if setDigit (setDigit t h0 0) i (m + 1) == ut then p else 0)
                else 0
                else 0) := by
            refine List.map_congr_left fun i _ => ?_
            rw [h_i_eq i]
            by_cases he : i = ip
            · rw [he]
              simp only [decide_true, ↓reduceIte, Bool.and_false, Bool.false_eq_true, Nat.zero_add]
              by_cases hskip : (ip == h0 || digitAt t ip == 0) = true
              · cases sing <;> simp [hskip]
              · by_cases heq : ut = setDigit (setDigit t h0 0) ip (m + 1)
                · subst heq; cases sing <;> simp [hskip]
                · have h1 : (setDigit (setDigit t h0 0) ip (m + 1) == ut) = false :=
                    beq_eq_false_iff_ne.2 (Ne.symm heq)
                  have h2 : (ut == setDigit (setDigit t h0 0) ip (m + 1)) = false :=
                    beq_eq_false_iff_ne.2 heq
                  cases sing <;> simp [hskip, h1, h2]
            · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
              cases sing <;> by_cases hskip : (i == h0 || digitAt t i == 0) = true <;> simp [hskip]
          rw [hcongr, sum_eq_ite_mem [0, 1, 2, 3] ip hip_mem hnd4]
        rw [hrhs_i]
        cases sing with
        | false => simp
        | true =>
          simp only [↓reduceIte, Bool.and_false, Bool.false_eq_true, Nat.zero_add]
          dsimp only [ip]
          by_cases h1 : i1 - 1 = h0 <;> by_cases h2 : digitAt t (i1 - 1) = 0 <;>
            by_cases h3 : setDigit (setDigit t h0 0) (i1 - 1) (m + 1) = ut <;>
            simp [h1, h2, h3, bne]
  have hcongr : (transfersRaw.map fun tr => tr.2.2.2 * flagCInvBound tr.1 tr.2.1 tr.2.2.1 t) =
      transfersRaw.map (fun tr =>
        ([0, 1, 2, 3].map fun h =>
          match decDigit h (digitAt t h) with
          | none => 0
          | some (sing, m) =>
            let par := setDigit t h 0
            (if sing then (if tr.1 == par && tr.2.1 == h && tr.2.2.1 == 0 then tr.2.2.2 else 0) else 0) +
            ([0, 1, 2, 3].map fun i =>
              if i == h || digitAt t i == 0 then 0
              else
                let ut := setDigit par i (m + 1)
                (if tr.1 == ut && tr.2.1 == h && tr.2.2.1 == 0 then tr.2.2.2 else 0) +
                (if sing then (if tr.1 == ut && tr.2.1 == h && tr.2.2.1 == i + 1 then tr.2.2.2 else 0) else 0)).sum).sum) :=
    List.map_congr_left hterm
  rw [hcongr, list_sum_map_swap]
  unfold debitRawNat
  have hfold_hom : ∀ {α : Type} (f : Nat → α → Nat) (g : α → Nat)
      (_ : ∀ acc x, f acc x = acc + g x) (xs : List α) (acc : Nat),
      xs.foldl f acc = acc + (xs.map g).sum := by
    intro α f g hf xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs' ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, hf, ih]
      omega
  generalize hp : priceLookupNat = P
  generalize hd_fn : decDigit = D
  generalize hdig : digitAt = A
  generalize hset : setDigit = S
  rw [hfold_hom _ (fun h =>
    match D h (A t h) with
    | none => 0
    | some (sing, m) =>
      let par := S t h 0
      (if sing then P par h 0 else 0) +
      ([0, 1, 2, 3].map fun i =>
        if i == h || A t i == 0 then 0
        else
          let ut := S par i (m + 1)
          P ut h 0 + (if sing then P ut h (i + 1) else 0)).sum)
    (fun acc h => by
      cases hd : D h (A t h) with
      | none => simp
      | some sm =>
        rcases sm with ⟨sing, m⟩
        dsimp only
        rw [hfold_hom _ (fun i =>
          if i == h || A t i == 0 then 0
          else
            let ut := S (S t h 0) i (m + 1)
            P ut h 0 + (if sing then P ut h (i + 1) else 0))
          (fun acc2 i => by
            by_cases hskip : (i == h || A t i == 0) = true
            · cases sing <;> simp [hskip]
            · cases sing <;> simp [hskip, Nat.add_assoc]) [0, 1, 2, 3]]
        cases sing <;> simp [Nat.add_assoc])
    [0, 1, 2, 3] 0, Nat.zero_add]
  subst hset hdig hd_fn hp
  apply congrArg List.sum
  refine List.map_congr_left fun h _ => ?_
  cases hd : decDigit h (digitAt t h) with
  | none => simp [list_map_zero_sum]
  | some sm =>
    rcases sm with ⟨sing, m⟩
    dsimp only
    rw [priceLookupNat_eq_sum]
    have hsum_i : ([0, 1, 2, 3].map fun i =>
        if i == h || digitAt t i == 0 then 0
        else
          let ut := setDigit (setDigit t h 0) i (m + 1)
          priceLookupNat ut h 0 + (if sing then priceLookupNat ut h (i + 1) else 0)).sum =
        (transfersRaw.map fun tr =>
          ([0, 1, 2, 3].map fun i =>
            if i == h || digitAt t i == 0 then 0
            else
              let ut := setDigit (setDigit t h 0) i (m + 1)
              (if tr.1 == ut && tr.2.1 == h && tr.2.2.1 == 0 then tr.2.2.2 else 0) +
              (if sing then (if tr.1 == ut && tr.2.1 == h && tr.2.2.1 == i + 1 then tr.2.2.2 else 0) else 0)).sum).sum := by
      rw [list_sum_map_swap]
      apply congrArg List.sum
      refine List.map_congr_left fun i _ => ?_
      by_cases hskip : (i == h || digitAt t i == 0) = true
      · simp [hskip, list_map_zero_sum]
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        rw [priceLookupNat_eq_sum, priceLookupNat_eq_sum]
        cases sing
        · simp
        · simp only [↓reduceIte]
          clear hskip hterm
          induction transfersRaw with
          | nil => simp
          | cons tr trs ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; omega
    rw [hsum_i]
    clear hterm hsum_i
    have h_map_add : ∀ (l : List (Nat × Nat × Nat × Nat)) (f g : Nat × Nat × Nat × Nat → Nat),
        (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    cases sing
    · simp
    · simp only [↓reduceIte]
      rw [← h_map_add]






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

private theorem setDigit_digitAt_eq {t h : Nat} (ht : t < 390625) (hh : h < 4) :
    setDigit t h (digitAt t h) = t := by
  refine setDigit_eq_of_digits (setDigit_lt ht hh (digitAt_lt_25 t h)) ht fun j hj => ?_
  by_cases hje : j = h
  · subst hje; exact digitAt_setDigit_self ht hh (digitAt_lt_25 t j)
  · exact digitAt_setDigit_ne ht hh hj hje (digitAt_lt_25 t h)

private theorem setDigit_setDigit_self {t h d₁ d₂ : Nat} (ht : t < 390625) (hh : h < 4)
    (hd₁ : d₁ < 25) (hd₂ : d₂ < 25) :
    setDigit (setDigit t h d₁) h d₂ = setDigit t h d₂ := by
  refine setDigit_eq_of_digits (setDigit_lt (setDigit_lt ht hh hd₁) hh hd₂) (setDigit_lt ht hh hd₂)
    fun j hj => ?_
  by_cases hje : j = h
  · subst hje
    rw [digitAt_setDigit_self (setDigit_lt ht hh hd₁) hh hd₂, digitAt_setDigit_self ht hh hd₂]
  · rw [digitAt_setDigit_ne (setDigit_lt ht hh hd₁) hh hj hje hd₂,
        digitAt_setDigit_ne ht hh hj hje hd₁, digitAt_setDigit_ne ht hh hj hje hd₂]

private theorem setDigit_comm {t h₁ h₂ d₁ d₂ : Nat} (ht : t < 390625) (hh₁ : h₁ < 4) (hh₂ : h₂ < 4)
    (hne : h₁ ≠ h₂) (hd₁ : d₁ < 25) (hd₂ : d₂ < 25) :
    setDigit (setDigit t h₁ d₁) h₂ d₂ = setDigit (setDigit t h₂ d₂) h₁ d₁ := by
  refine setDigit_eq_of_digits
    (setDigit_lt (setDigit_lt ht hh₁ hd₁) hh₂ hd₂)
    (setDigit_lt (setDigit_lt ht hh₂ hd₂) hh₁ hd₁) fun j hj => ?_
  by_cases hj1 : j = h₁
  · subst hj1
    rw [digitAt_setDigit_ne (setDigit_lt ht hh₁ hd₁) hh₂ hj hne hd₂,
        digitAt_setDigit_self ht hh₁ hd₁,
        digitAt_setDigit_self (setDigit_lt ht hh₂ hd₂) hh₁ hd₁]
  · by_cases hj2 : j = h₂
    · subst hj2
      rw [digitAt_setDigit_self (setDigit_lt ht hh₁ hd₁) hh₂ hd₂,
          digitAt_setDigit_ne (setDigit_lt ht hh₂ hd₂) hh₁ hj (Ne.symm hne) hd₁,
          digitAt_setDigit_self ht hh₂ hd₂]
    · rw [digitAt_setDigit_ne (setDigit_lt ht hh₁ hd₁) hh₂ hj hj2 hd₂,
          digitAt_setDigit_ne ht hh₁ hj hj1 hd₁,
          digitAt_setDigit_ne (setDigit_lt ht hh₂ hd₂) hh₁ hj hj1 hd₁,
          digitAt_setDigit_ne ht hh₂ hj hj2 hd₂]

theorem endAt_lt_17 {t h : Nat} (hh : h < 4) : endAt t h < 17 := by
  unfold endAt decDigit
  by_cases h0 : digitAt t h = 0
  · simp [h0]
  · by_cases h16 : digitAt t h ≤ 16
    · have hb0 : (digitAt t h == 0) = false := beq_eq_false_iff_ne.2 h0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16]
      omega
    · have hb0 : (digitAt t h == 0) = false := beq_eq_false_iff_ne.2 h0
      have h16f : ¬ (digitAt t h ≤ 16) := h16
      have hlt25 := digitAt_lt_25 t h
      have hs := smask_lt_16 hh (show digitAt t h - 17 < 8 by omega)
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16f]
      omega

theorem endAt_eq_zero_iff {t h : Nat} : endAt t h = 0 ↔ digitAt t h = 0 := by
  unfold endAt decDigit
  by_cases h0 : digitAt t h = 0
  · simp [h0]
  · by_cases h16 : digitAt t h ≤ 16
    · have hb0 : (digitAt t h == 0) = false := beq_eq_false_iff_ne.2 h0
      simp [hb0, h16, h0]
    · have hb0 : (digitAt t h == 0) = false := beq_eq_false_iff_ne.2 h0
      simp [hb0, h16, h0]

private theorem flagCInvBound_imp_mem_fwd {tr : Nat × Nat × Nat × Nat} (htr : tr ∈ transfersRaw)
    {t : Nat} (ht : t < 390625) (hpos : 0 < flagCInvBound tr.1 tr.2.1 tr.2.2.1 t) :
    t ∈ fwdFromTransfer tr := by
  obtain ⟨hut, hh0, hi1, _, hdig0, _, hnz⟩ := validTransfers_spec tr htr
  rcases tr with ⟨ut, h0, i1, p⟩
  dsimp only at hut hh0 hi1 hdig0 hnz hpos ⊢
  unfold flagCInvBound at hpos
  unfold fwdFromTransfer
  by_cases hi0 : i1 = 0
  · subst hi0
    simp only [beq_self_eq_true, ↓reduceIte] at hpos ⊢
    rcases Nat.pos_iff_ne_zero.1 hpos with _
    have hsplit := Nat.add_pos_iff_pos_or_pos.1 hpos
    rcases hsplit with hfirst | hrest
    · cases hd : decDigit h0 (digitAt t h0) with
      | none => simp [hd] at hfirst
      | some sm =>
        rcases sm with ⟨sing, m⟩
        cases sing with
        | false => simp [hd] at hfirst
        | true =>
          simp only [hd, beq_iff_eq] at hfirst
          by_cases hut_eq : setDigit t h0 0 = ut
          · subst hut_eq
            have hd_ge : 17 ≤ digitAt t h0 := (decDigit_some_true hd).1
            have hd_lt := digitAt_lt_25 t h0
            have hrec : setDigit (setDigit t h0 0) h0 (17 + (digitAt t h0 - 17)) = t := by
              rw [setDigit_setDigit_self ht hh0 (by decide) (by omega)]
              have heq : 17 + (digitAt t h0 - 17) = digitAt t h0 := by omega
              rw [heq]
              exact setDigit_digitAt_eq ht hh0
            refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
            rw [List.mem_map]
            exact ⟨digitAt t h0 - 17, List.mem_range.2 (by omega), hrec⟩
          · simp [hut_eq] at hfirst
    · have hfilt_ne : ([0, 1, 2, 3].filter fun i =>
          !(i == h0) && digitAt t i != 0 &&
          match decDigit h0 (digitAt t h0) with
          | some (_, m) => setDigit (setDigit t h0 0) i (m + 1) == ut
          | none => false) ≠ [] := by
        intro hemp
        rw [hemp] at hrest
        simp at hrest
      obtain ⟨i, hi_mem⟩ := List.exists_mem_of_ne_nil _ hfilt_ne
      rw [List.mem_filter] at hi_mem
      rcases hi_mem with ⟨hi_list, hi_pred⟩
      have hi_lt : i < 4 := by
        rcases (by simp at hi_list; exact hi_list : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hi_pred
      rcases hi_pred with ⟨⟨hine, hidig⟩, hmatch⟩
      have hine' : i ≠ h0 := fun h => by simp [h] at hine
      cases hd : decDigit h0 (digitAt t h0) with
      | none => simp [hd] at hmatch
      | some sm =>
        rcases sm with ⟨sing, m⟩
        rw [hd] at hmatch
        have hut_eq : setDigit (setDigit t h0 0) i (m + 1) = ut := beq_iff_eq.1 hmatch
        have hm_lt16 : m < 16 := by
          cases sing with
          | false => have h := decDigit_some_false hd; omega
          | true =>
            have h := decDigit_some_true hd
            rw [h.2]; exact smask_lt_16 hh0 (by have := digitAt_lt_25 t h0; omega)
        have hd_ut_i : digitAt ut i = m + 1 := by
          rw [← hut_eq]
          exact digitAt_setDigit_self (setDigit_lt ht hh0 (by decide)) hi_lt (by omega)
        have hdec_ut_i : decDigit i (digitAt ut i) = some (false, m) := by
          rw [hd_ut_i]
          unfold decDigit
          have hnz1 : (m + 1 == 0) = false := by simp
          have hle16 : m + 1 ≤ 16 := by omega
          simp [hnz1, hle16]
        have hhd_mem : ∃ hd_val,
            hd_val ∈ (m + 1) :: (if ((m >>> h0) &&& 1) == 1 then [17 + smaskIdx h0 m] else []) ∧
            setDigit (setDigit ut h0 hd_val) i (digitAt t i) = t := by
          have hrec_eq : ∀ hd_val, hd_val = digitAt t h0 →
              setDigit (setDigit ut h0 hd_val) i (digitAt t i) = t := by
            intro hd_val hval
            subst hval
            rw [← hut_eq]
            refine setDigit_eq_of_digits
              (setDigit_lt (setDigit_lt (setDigit_lt (setDigit_lt ht hh0 (by decide)) hi_lt (by omega)) hh0 (digitAt_lt_25 t h0)) hi_lt (digitAt_lt_25 t i))
              ht fun j hj => ?_
            by_cases hji : j = i
            · subst hji; exact digitAt_setDigit_self (setDigit_lt (setDigit_lt (setDigit_lt ht hh0 (by decide)) hi_lt (by omega)) hh0 (digitAt_lt_25 t h0)) hi_lt (digitAt_lt_25 t j)
            · rw [digitAt_setDigit_ne (setDigit_lt (setDigit_lt (setDigit_lt ht hh0 (by decide)) hi_lt (by omega)) hh0 (digitAt_lt_25 t h0)) hi_lt hj hji (digitAt_lt_25 t i)]
              by_cases hjh : j = h0
              · subst hjh; exact digitAt_setDigit_self (setDigit_lt (setDigit_lt ht hh0 (by decide)) hi_lt (by omega)) hh0 (digitAt_lt_25 t j)
              · rw [digitAt_setDigit_ne (setDigit_lt (setDigit_lt ht hh0 (by decide)) hi_lt (by omega)) hh0 hj hjh (digitAt_lt_25 t h0)]
                rw [digitAt_setDigit_ne (setDigit_lt ht hh0 (by decide)) hi_lt hj hji (by omega)]
                exact digitAt_setDigit_ne ht hh0 hj hjh (by decide)
          cases sing with
          | false =>
            have h := decDigit_some_false hd
            rw [h.2.2]
            exact ⟨digitAt t h0, List.mem_cons.2 (Or.inl (by omega)), hrec_eq _ rfl⟩
          | true =>
            have h := decDigit_some_true hd
            have hlt25 := digitAt_lt_25 t h0
            have hbit : ((smask h0 (digitAt t h0 - 17) >>> h0) &&& 1) = 1 :=
              smask_bit_self hh0 (by omega)
            have hid : 17 + smaskIdx h0 (smask h0 (digitAt t h0 - 17)) = digitAt t h0 := by
              rw [smaskIdx_smask hh0 (by omega)]; omega
            rw [h.2]
            refine ⟨digitAt t h0, List.mem_cons.2 (Or.inr ?_), hrec_eq _ rfl⟩
            simp [hbit, hid]
        obtain ⟨hd_val, hhd_in, hhd_rec⟩ := hhd_mem
        refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        rw [List.mem_flatMap]
        refine ⟨i, hi_list, ?_⟩
        have hine_b : (i == h0) = false := beq_eq_false_iff_ne.2 hine'
        simp only [hine_b, Bool.false_eq_true, ↓reduceIte, hdec_ut_i]
        rw [List.mem_flatMap]
        refine ⟨hd_val, hhd_in, ?_⟩
        rw [List.mem_map]
        have hdt_i := digitAt_lt_25 t i
        refine ⟨digitAt t i - 1, List.mem_range.2 (by omega), ?_⟩
        have hplus : (digitAt t i - 1) + 1 = digitAt t i := by omega
        rw [hplus]
        exact hhd_rec
  · have hi0b : (i1 == 0) = false := beq_eq_false_iff_ne.2 hi0
    simp only [hi0b, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
    cases hd : decDigit h0 (digitAt t h0) with
    | none => simp [hd] at hpos
    | some sm =>
      rcases sm with ⟨sing, m⟩
      cases sing with
      | false => simp [hd] at hpos
      | true =>
        simp only [hd] at hpos
        by_cases hcond : (!(i1 - 1 == h0) && digitAt t (i1 - 1) != 0 && setDigit (setDigit t h0 0) (i1 - 1) (m + 1) == ut) = true
        · simp only [hcond, ↓reduceIte] at hpos
          simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨hip_ne, hidig⟩, hut_eq⟩
          have hip_ne' : i1 - 1 ≠ h0 := fun h => by simp [h] at hip_ne
          have hip_lt : i1 - 1 < 4 := by omega
          have hd_t := decDigit_some_true hd
          have hm_lt16 : m < 16 := by
            rw [hd_t.2]; exact smask_lt_16 hh0 (by have := digitAt_lt_25 t h0; omega)
          have hbit : ((m >>> h0) &&& 1) = 1 := by
            rw [hd_t.2]; exact smask_bit_self hh0 (by have := digitAt_lt_25 t h0; omega)
          have hd_ut_ip : digitAt ut (i1 - 1) = m + 1 := by
            rw [← hut_eq]
            exact digitAt_setDigit_self (setDigit_lt ht hh0 (by decide)) hip_lt (by omega)
          have hdec_ut_ip : decDigit (i1 - 1) (digitAt ut (i1 - 1)) = some (false, m) := by
            rw [hd_ut_ip]
            unfold decDigit
            have hnz1 : (m + 1 == 0) = false := by simp
            have hle16 : m + 1 ≤ 16 := by omega
            simp [hnz1, hle16]
          have hhd_eq : 17 + smaskIdx h0 m = digitAt t h0 := by
            rw [hd_t.2, smaskIdx_smask hh0 (by have := digitAt_lt_25 t h0; omega)]
            have := digitAt_lt_25 t h0; omega
          have hrec_eq : setDigit (setDigit ut h0 (17 + smaskIdx h0 m)) (i1 - 1) (digitAt t (i1 - 1)) = t := by
            rw [hhd_eq, ← hut_eq]
            refine setDigit_eq_of_digits
              (setDigit_lt (setDigit_lt (setDigit_lt (setDigit_lt ht hh0 (by decide)) hip_lt (by omega)) hh0 (digitAt_lt_25 t h0)) hip_lt (digitAt_lt_25 t (i1 - 1)))
              ht fun j hj => ?_
            by_cases hjip : j = i1 - 1
            · subst hjip; exact digitAt_setDigit_self (setDigit_lt (setDigit_lt (setDigit_lt ht hh0 (by decide)) hip_lt (by omega)) hh0 (digitAt_lt_25 t h0)) hip_lt (digitAt_lt_25 t (i1 - 1))
            · rw [digitAt_setDigit_ne (setDigit_lt (setDigit_lt (setDigit_lt ht hh0 (by decide)) hip_lt (by omega)) hh0 (digitAt_lt_25 t h0)) hip_lt hj hjip (digitAt_lt_25 t (i1 - 1))]
              by_cases hjh : j = h0
              · subst hjh; exact digitAt_setDigit_self (setDigit_lt (setDigit_lt ht hh0 (by decide)) hip_lt (by omega)) hh0 (digitAt_lt_25 t j)
              · rw [digitAt_setDigit_ne (setDigit_lt (setDigit_lt ht hh0 (by decide)) hip_lt (by omega)) hh0 hj hjh (digitAt_lt_25 t h0)]
                rw [digitAt_setDigit_ne (setDigit_lt ht hh0 (by decide)) hip_lt hj hjip (by omega)]
                exact digitAt_setDigit_ne ht hh0 hj hjh (by decide)
          simp only [hdec_ut_ip, hbit, beq_self_eq_true, ↓reduceIte]
          refine List.mem_cons_of_mem _ ?_
          rw [List.mem_map]
          have hdt_ip := digitAt_lt_25 t (i1 - 1)
          refine ⟨digitAt t (i1 - 1) - 1, List.mem_range.2 (by omega), ?_⟩
          have hplus : (digitAt t (i1 - 1) - 1) + 1 = digitAt t (i1 - 1) := by omega
          rw [hplus]
          exact hrec_eq
        · simp [hcond] at hpos

private theorem debitRawNat_zero_of_not_inTouchedGroups {t : Nat} (ht : t < 390625)
    (hnot : inTouchedGroups (groupCode t) = false) : debitRawNat t = 0 := by
  rw [debitRawNat_eq_sum, list_sum_eq_zero_iff]
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨tr, htr, rfl⟩ := hx
  by_cases hpos : flagCInvBound tr.1 tr.2.1 tr.2.2.1 t = 0
  · simp [hpos]
  · exfalso
    have hmem := flagCInvBound_imp_mem_fwd htr ht (Nat.pos_of_ne_zero hpos)
    have hcov := List.all_eq_true.1 check_touched_cov tr htr
    have hin := List.all_eq_true.1 hcov t hmem
    rw [hin] at hnot
    cases hnot

private theorem mem_rawTypesForEndCode {t : Nat} (ht : t < 390625) :
    t ∈ rawTypesForEndCode (endCode (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3)) := by
  unfold rawTypesForEndCode
  have hcode : ∀ h < 4,
      (match h with
       | 0 => endCode (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) % 17
       | 1 => (endCode (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) / 17) % 17
       | 2 => (endCode (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) / 289) % 17
       | _ => (endCode (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) / 4913) % 17) = endAt t h := by
    have he0 := endAt_lt_17 (t := t) (by decide : 0 < 4)
    have he1 := endAt_lt_17 (t := t) (by decide : 1 < 4)
    have he2 := endAt_lt_17 (t := t) (by decide : 2 < 4)
    have he3 := endAt_lt_17 (t := t) (by decide : 3 < 4)
    intro h hh
    rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl | rfl <;>
    · simp only [endCode]; omega
  have hchoice : ∀ h < 4,
      digitAt t h ∈ (let e := endAt t h
        if e == 0 then [0]
        else if (((e - 1) >>> h) &&& 1) == 1 then [e, 17 + smaskIdx h (e - 1)]
        else [e]) := by
    intro h hh
    dsimp only
    unfold endAt decDigit
    by_cases h0 : digitAt t h = 0
    · simp [h0]
    · by_cases h16 : digitAt t h ≤ 16
      · have hb0 : (digitAt t h == 0) = false := beq_eq_false_iff_ne.2 h0
        have heq : digitAt t h - 1 + 1 = digitAt t h := by omega
        simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16, heq]
        by_cases hbit : ((digitAt t h - 1) >>> h) % 2 = 1 <;> simp [hbit]
      · have hb0 : (digitAt t h == 0) = false := beq_eq_false_iff_ne.2 h0
        have hlt25 := digitAt_lt_25 t h
        have hbit : ((smask h (digitAt t h - 17) >>> h) &&& 1) = 1 :=
          smask_bit_self hh (by omega)
        have hidx : 17 + smaskIdx h (smask h (digitAt t h - 17)) = digitAt t h := by
          rw [smaskIdx_smask hh (by omega)]; omega
        have hnz : (smask h (digitAt t h - 17) + 1 == 0) = false := by simp
        simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16, hnz, Nat.add_sub_cancel, hbit,
          beq_self_eq_true]
        exact List.mem_cons_of_mem _ (List.mem_singleton.2 hidx.symm)
  have hc0 : endCode (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) % 17 = endAt t 0 :=
    hcode 0 (by decide)
  have hc1 : (endCode (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) / 17) % 17 = endAt t 1 :=
    hcode 1 (by decide)
  have hc2 : (endCode (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) / 289) % 17 = endAt t 2 :=
    hcode 2 (by decide)
  have hc3 : (endCode (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) / 4913) % 17 = endAt t 3 :=
    hcode 3 (by decide)
  rw [hc0, hc1, hc2, hc3]
  rw [List.mem_flatMap]
  refine ⟨digitAt t 0, hchoice 0 (by decide), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨digitAt t 1, hchoice 1 (by decide), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨digitAt t 2, hchoice 2 (by decide), ?_⟩
  rw [List.mem_map]
  exact ⟨digitAt t 3, hchoice 3 (by decide), (t_eq_digits ht).symm⟩

theorem rawScore_nonneg_of_not_inTouchedGroups {t : Nat} (ht : t < 390625)
    (hnot : inTouchedGroups (groupCode t) = false) : 0 ≤ rawScore t := by
  have hdeb := debitRawNat_zero_of_not_inTouchedGroups ht hnot
  unfold rawScore
  rw [hdeb]
  have hstar : 0 ≤ starSumSpec (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) := by
    by_cases hfull : endAt t 0 ≠ 0 ∧ endAt t 1 ≠ 0 ∧ endAt t 2 ≠ 0
    · exact starSumSpec_nonneg_of_full012 hfull.1 hfull.2.1 hfull.2.2
    · have hmiss : endAt t 0 = 0 ∨ endAt t 1 = 0 ∨ endAt t 2 = 0 := by
        by_cases he0 : endAt t 0 = 0
        · exact Or.inl he0
        · by_cases he1 : endAt t 1 = 0
          · exact Or.inr (Or.inl he1)
          · by_cases he2 : endAt t 2 = 0
            · exact Or.inr (Or.inr he2)
            · exact absurd ⟨he0, he1, he2⟩ hfull
      have hnot_neg : endCode (endAt t 0) (endAt t 1) (endAt t 2) (endAt t 3) ∉ negEndsCodes := by
        intro hc
        have hcov := List.all_eq_true.1 check_neg_ends_cov _ hc
        have hin := List.all_eq_true.1 hcov t (mem_rawTypesForEndCode ht)
        rw [hin] at hnot
        cases hnot
      exact missing012_nonneg_of_not_negEnds
        (endAt_lt_17 (t := t) (by decide)) (endAt_lt_17 (t := t) (by decide))
        (endAt_lt_17 (t := t) (by decide)) (endAt_lt_17 (t := t) (by decide)) hmiss hnot_neg
  simp only [Int.natCast_zero, Int.sub_zero]
  exact Int.add_nonneg hstar (Int.natCast_nonneg _)



end OMA.Reid.Four.FlagC

namespace OMA.Reid.M2

section FinalWeightedSum

variable {U GKey : Type*} [Fintype U] [DecidableEq U] [Fintype GKey] [DecidableEq GKey]

structure TransferSpec (U : Type*) where
  parent : U
  price : ℤ
  price_nonneg : 0 ≤ price
  budget : ℕ
  invBound : U → ℕ

/-- Final adjusted score of record type `u` under initial row `C u` and transfer list `ts`. -/
def finalScore (C : U → ℤ) (ts : List (TransferSpec U)) (u : U) : ℤ :=
  C u + (ts.map fun t => if t.parent = u then t.price * (t.budget : ℤ) else 0).sum
      - (ts.map fun t => t.price * (t.invBound u : ℤ)).sum

/-- Inequality (7) core telescoping lemma: if every transfer satisfies `(6)`
(`t.budget * X t.parent ≤ ∑ w, t.invBound w * X w`), then `∑ u, X u * finalScore u ≤ ∑ u, X u * C u`. -/
theorem sum_mul_finalScore_le (X : U → ℕ) (C : U → ℤ) (ts : List (TransferSpec U))
    (h6 : ∀ t ∈ ts, (t.budget : ℤ) * (X t.parent : ℤ) ≤ ∑ w : U, (t.invBound w : ℤ) * (X w : ℤ)) :
    (∑ u : U, (X u : ℤ) * finalScore C ts u) ≤ ∑ u : U, (X u : ℤ) * C u := by
  induction ts with
  | nil => simp [finalScore]
  | cons t ts ih =>
    have hih := ih (fun s hs => h6 s (List.mem_cons_of_mem _ hs))
    have ht := h6 t List.mem_cons_self
    have hsplit : (∑ u : U, (X u : ℤ) * finalScore C (t :: ts) u) =
        (∑ u : U, (X u : ℤ) * finalScore C ts u) +
        t.price * ((t.budget : ℤ) * (X t.parent : ℤ) - ∑ w : U, (t.invBound w : ℤ) * (X w : ℤ)) := by
      conv_lhs => simp only [finalScore, List.map_cons, List.sum_cons]
      have h_add : ∀ u : U, (X u : ℤ) * (C u + ((if t.parent = u then t.price * (t.budget : ℤ) else 0) +
          (ts.map fun s => if s.parent = u then s.price * (s.budget : ℤ) else 0).sum) -
          (t.price * (t.invBound u : ℤ) + (ts.map fun s => s.price * (s.invBound u : ℤ)).sum)) =
          (X u : ℤ) * finalScore C ts u +
          (if t.parent = u then t.price * (t.budget : ℤ) * (X u : ℤ) else 0) -
          t.price * ((t.invBound u : ℤ) * (X u : ℤ)) := by
        intro u
        unfold finalScore
        split_ifs <;> ring
      simp_rw [h_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hpar : (∑ u : U, if t.parent = u then t.price * (t.budget : ℤ) * (X u : ℤ) else 0) =
          t.price * ((t.budget : ℤ) * (X t.parent : ℤ)) := by
        rw [Finset.sum_ite_eq Finset.univ t.parent]
        simp [mul_assoc]
      have hchi : (∑ u : U, t.price * ((t.invBound u : ℤ) * (X u : ℤ))) =
          t.price * ∑ w : U, (t.invBound w : ℤ) * (X w : ℤ) := by
        rw [← Finset.mul_sum]
      rw [hpar, hchi]
      ring
    rw [hsplit]
    have hnonpos : t.price * ((t.budget : ℤ) * (X t.parent : ℤ) -
        ∑ w : U, (t.invBound w : ℤ) * (X w : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos t.price_nonneg (sub_nonpos.2 ht)
    linarith

/-- Ungrouped certificate soundness (Theorem 5, 6, 7): if `finalScore ≥ 0` on all types,
`finalScore empty > 0`, and `X empty > 0`, then `0 < W · G`. -/
theorem final_certificate_sound (WG : ℤ) (X : U → ℕ) (C : U → ℤ) (ts : List (TransferSpec U))
    (emptyType : U)
    (h5 : (∑ u : U, (X u : ℤ) * C u) ≤ WG)
    (h6 : ∀ t ∈ ts, (t.budget : ℤ) * (X t.parent : ℤ) ≤ ∑ w : U, (t.invBound w : ℤ) * (X w : ℤ))
    (hnonneg : ∀ u : U, 0 ≤ finalScore C ts u)
    (hempty_pos : 0 < finalScore C ts emptyType)
    (hX_empty : 0 < X emptyType) :
    0 < WG := by
  have h7 := (sum_mul_finalScore_le X C ts h6).trans h5
  have hterm : 0 < (X emptyType : ℤ) * finalScore C ts emptyType :=
    mul_pos (Int.natCast_pos.2 hX_empty) hempty_pos
  have hrest : 0 ≤ ∑ u ∈ Finset.univ.erase emptyType, (X u : ℤ) * finalScore C ts u :=
    Finset.sum_nonneg fun u _ => mul_nonneg (Int.natCast_nonneg _) (hnonneg u)
  have hsum : (∑ u : U, (X u : ℤ) * finalScore C ts u) =
      (X emptyType : ℤ) * finalScore C ts emptyType +
        ∑ u ∈ Finset.univ.erase emptyType, (X u : ℤ) * finalScore C ts u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ emptyType)]
  linarith

/-- Grouped certificate soundness (Theorem 4 grouped-C): if `X` is constant on each group
`grp : U → GKey`, every group's summed `finalScore` is nonnegative, and the empty group's
summed `finalScore` is positive (with `X` positive on the empty group), then `0 < W · G`. -/
theorem grouped_certificate_sound (WG : ℤ) (X : U → ℕ) (C : U → ℤ) (ts : List (TransferSpec U))
    (grp : U → GKey) (emptyGrp : GKey) (Xgrp : GKey → ℕ)
    (hX_grp : ∀ u : U, X u = Xgrp (grp u))
    (h5 : (∑ u : U, (X u : ℤ) * C u) ≤ WG)
    (h6 : ∀ t ∈ ts, (t.budget : ℤ) * (X t.parent : ℤ) ≤ ∑ w : U, (t.invBound w : ℤ) * (X w : ℤ))
    (hnonneg : ∀ g : GKey, 0 ≤ ∑ u ∈ Finset.univ.filter (fun u => grp u = g), finalScore C ts u)
    (hempty_pos : 0 < ∑ u ∈ Finset.univ.filter (fun u => grp u = emptyGrp), finalScore C ts u)
    (hX_empty : 0 < Xgrp emptyGrp) :
    0 < WG := by
  have h7 := (sum_mul_finalScore_le X C ts h6).trans h5
  have hfib : (∑ u : U, (X u : ℤ) * finalScore C ts u) =
      ∑ g : GKey, (Xgrp g : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => grp u = g), finalScore C ts u := by
    rw [← Finset.sum_fiberwise Finset.univ grp (fun u => (X u : ℤ) * finalScore C ts u)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hX_grp u, (Finset.mem_filter.1 hu).2]
  rw [hfib] at h7
  have hterm : 0 < (Xgrp emptyGrp : ℤ) *
      ∑ u ∈ Finset.univ.filter (fun u => grp u = emptyGrp), finalScore C ts u :=
    mul_pos (Int.natCast_pos.2 hX_empty) hempty_pos
  have hrest : 0 ≤ ∑ g ∈ Finset.univ.erase emptyGrp, (Xgrp g : ℤ) *
      ∑ u ∈ Finset.univ.filter (fun u => grp u = g), finalScore C ts u :=
    Finset.sum_nonneg fun g _ => mul_nonneg (Int.natCast_nonneg _) (hnonneg g)
  have hsum : (∑ g : GKey, (Xgrp g : ℤ) *
      ∑ u ∈ Finset.univ.filter (fun u => grp u = g), finalScore C ts u) =
      (Xgrp emptyGrp : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => grp u = emptyGrp), finalScore C ts u +
      ∑ g ∈ Finset.univ.erase emptyGrp, (Xgrp g : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => grp u = g), finalScore C ts u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ emptyGrp)]
  linarith
end FinalWeightedSum

end OMA.Reid.M2



/-!
# Module 10: Complete Flag-C (TypeC) Replay and Heads.exact_four_reduction hC3 Proof
-/

namespace OMA.Reid.Four.FlagC

open OMA.Reid.Four.FlagCKernel OMA.Reid.M2

section KernelSoundnessBridge

/-- The `183` concrete `TransferSpec (Fin 390625)` records from `FlagCKernel.transfersRaw`. -/
def flagCTransfers : List (TransferSpec (Fin 390625)) :=
  FlagCKernel.transfersRaw.attach.map fun ⟨tr, hmem⟩ =>
    { parent := ⟨tr.1, (validTransfers_spec tr hmem).1⟩
      price := (tr.2.2.2 : ℤ)
      price_nonneg := Int.natCast_nonneg _
      budget := if tr.2.2.1 == 0 then budgetAt tr.1 tr.2.1 else 1
      invBound := fun w => flagCInvBound tr.1 tr.2.1 tr.2.2.1 w.1 }

def rawBaseScore (u : Fin 390625) : ℤ :=
  starSumSpec (endAt u.1 0) (endAt u.1 1) (endAt u.1 2) (endAt u.1 3)

theorem finalScore_flagCTransfers_eq_rawScore (u : Fin 390625) :
    finalScore rawBaseScore flagCTransfers u = rawScore u.1 := by
  unfold finalScore rawBaseScore rawScore flagCTransfers
  have hcr : ((transfersRaw.attach.map fun ⟨tr, hmem⟩ =>
      if (⟨tr.1, (validTransfers_spec tr hmem).1⟩ : Fin 390625) = u then
        (tr.2.2.2 : ℤ) * ((if tr.2.2.1 == 0 then budgetAt tr.1 tr.2.1 else 1 : ℕ) : ℤ)
      else 0).sum) = (creditRawNat u.1 : ℤ) := by
    rw [creditRawNat_eq_sum]
    have hmap : (transfersRaw.attach.map fun ⟨tr, hmem⟩ =>
        if (⟨tr.1, (validTransfers_spec tr hmem).1⟩ : Fin 390625) = u then
          (tr.2.2.2 : ℤ) * ((if tr.2.2.1 == 0 then budgetAt tr.1 tr.2.1 else 1 : ℕ) : ℤ)
        else 0) =
        transfersRaw.map (fun tr =>
          ((if tr.1 == u.1 then tr.2.2.2 * (if tr.2.2.1 == 0 then budgetAt tr.1 tr.2.1 else 1) else 0 : ℕ) : ℤ)) := by
      have h1 : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (hl : ∀ x ∈ l, x.1 < 390625),
          (l.attach.map fun ⟨tr, hm⟩ =>
            if (⟨tr.1, hl tr hm⟩ : Fin 390625) = u then
              (tr.2.2.2 : ℤ) * ((if tr.2.2.1 == 0 then budgetAt tr.1 tr.2.1 else 1 : ℕ) : ℤ)
            else 0) =
          l.map (fun tr =>
            ((if tr.1 == u.1 then tr.2.2.2 * (if tr.2.2.1 == 0 then budgetAt tr.1 tr.2.1 else 1) else 0 : ℕ) : ℤ)) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hxs
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
          congr 1
          · by_cases hx : x.1 = u.1
            · simp [hx]
            · have hfin : (⟨x.1, hxs x List.mem_cons_self⟩ : Fin 390625) ≠ u :=
                fun h => hx (congrArg Fin.val h)
              simp [beq_false_of_ne hx, hfin]
          · exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      exact h1 transfersRaw (fun tr hm => (validTransfers_spec tr hm).1)
    rw [hmap]
    clear hmap
    induction transfersRaw with
    | nil => simp
    | cons tr trs ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]
  have hdb : ((transfersRaw.attach.map fun ⟨tr, hmem⟩ =>
      (tr.2.2.2 : ℤ) * (flagCInvBound tr.1 tr.2.1 tr.2.2.1 u.1 : ℤ)).sum) = (debitRawNat u.1 : ℤ) := by
    rw [debitRawNat_eq_sum]
    have hmap : (transfersRaw.attach.map fun ⟨tr, hmem⟩ =>
        (tr.2.2.2 : ℤ) * (flagCInvBound tr.1 tr.2.1 tr.2.2.1 u.1 : ℤ)) =
        transfersRaw.map (fun tr => ((tr.2.2.2 * flagCInvBound tr.1 tr.2.1 tr.2.2.1 u.1 : ℕ) : ℤ)) := by
      clear hcr
      have h1 : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)),
          (l.attach.map fun ⟨tr, _⟩ => (tr.2.2.2 : ℤ) * (flagCInvBound tr.1 tr.2.1 tr.2.2.1 u.1 : ℤ)) =
          l.map (fun tr => ((tr.2.2.2 * flagCInvBound tr.1 tr.2.1 tr.2.2.1 u.1 : ℕ) : ℤ)) := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, Int.natCast_mul, ih]
      exact h1 transfersRaw
    rw [hmap]
    clear hmap
    induction transfersRaw with
    | nil => simp
    | cons tr trs ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]
  simp only [List.map_map, Function.comp_def] at hcr hdb ⊢
  rw [hcr, hdb]

end KernelSoundnessBridge


section GroupEnumCompleteness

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

private def singMasksList (t : ℕ) (hs : List ℕ) : List ℕ :=
  hs.filterMap fun h => if digitAt t h ≥ 17 then some (smask h (digitAt t h - 17)) else none

private theorem mem_singMasksList_iff {t : ℕ} {hs : List ℕ} {m : ℕ} :
    m ∈ singMasksList t hs ↔ ∃ h ∈ hs, digitAt t h ≥ 17 ∧ smask h (digitAt t h - 17) = m := by
  unfold singMasksList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨h, hh, hm⟩
    split_ifs at hm with hge
    simp only [Option.some.injEq] at hm
    exact ⟨h, hh, hge, hm⟩
  · rintro ⟨h, hh, hge, rfl⟩
    exact ⟨h, hh, by simp [hge]⟩

private theorem singMasksList_perm_filter {t : ℕ} :
    ∀ (hs : List ℕ), hs.Nodup → ∀ {h : ℕ}, h ∈ hs →
      List.Perm (singMasksList t (hs.filter (· != h)))
        (if digitAt t h ≥ 17 then
          (singMasksList t hs).erase (smask h (digitAt t h - 17))
         else singMasksList t hs) := by
  intro hs
  induction hs with
  | nil => intro _ _ hh; simp at hh
  | cons a as ih =>
    intro hnd h hh
    have hnd' := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 hh with rfl | h_in_as
    · have hfilt : (h :: as).filter (· != h) = as := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact List.filter_eq_self.2 fun x hx => bne_iff_ne.2 (fun he => hnd'.1 (he ▸ hx))
      rw [hfilt]
      by_cases hge : digitAt t h ≥ 17
      · simp only [hge, ↓reduceIte, singMasksList, List.filterMap_cons, List.erase_cons_head]
        exact List.Perm.refl _
      · simp only [hge, ↓reduceIte, singMasksList, List.filterMap_cons]
        exact List.Perm.refl _
    · have hne : a ≠ h := fun he => hnd'.1 (he ▸ h_in_as)
      have hne_b : (a != h) = true := bne_iff_ne.2 hne
      have hfilt : (a :: as).filter (· != h) = a :: as.filter (· != h) := by
        simp only [List.filter_cons, hne_b, ↓reduceIte]
      rw [hfilt]
      have ih' := ih hnd'.2 h_in_as
      by_cases hge_a : digitAt t a ≥ 17
      · simp only [singMasksList, List.filterMap_cons, hge_a, ↓reduceIte] at ih' ⊢
        by_cases hge_h : digitAt t h ≥ 17
        · simp only [hge_h, ↓reduceIte] at ih' ⊢
          by_cases heq_m : smask a (digitAt t a - 17) = smask h (digitAt t h - 17)
          · have hmem_m : smask h (digitAt t h - 17) ∈ singMasksList t as := by
              rw [mem_singMasksList_iff]
              exact ⟨h, h_in_as, hge_h, rfl⟩
            rw [List.erase_cons, if_pos (beq_iff_eq.2 heq_m)]
            exact (List.Perm.cons _ ih').trans (by rw [heq_m]; exact (List.perm_cons_erase hmem_m).symm)
          · have hneq_b : (smask a (digitAt t a - 17) == smask h (digitAt t h - 17)) = false :=
              beq_false_of_ne heq_m
            rw [List.erase_cons, if_neg (by simp [hneq_b])]
            exact List.Perm.cons _ ih'
        · simp only [hge_h, ↓reduceIte] at ih' ⊢
          exact List.Perm.cons _ ih'
      · simp only [singMasksList, List.filterMap_cons, hge_a, ↓reduceIte] at ih' ⊢
        exact ih'

private theorem enumSingAux_props :
    ∀ (ms : List ℕ) (prevM prevH : ℕ) (freeHeads : List ℕ) (baseT : ℕ),
      freeHeads.Nodup → (∀ h ∈ freeHeads, h < 4) → baseT < 390625 →
      (∀ h ∈ freeHeads, digitAt baseT h = 0) →
      (∀ m ∈ ms, m < 16) → ms.Pairwise (· ≤ ·) →
      (prevM = 16 ∨ ∀ m ∈ ms, prevM ≤ m) →
      ∀ {t' : ℕ}, t' ∈ enumSingAux ms prevM prevH freeHeads baseT →
        t' < 390625 ∧
        (∀ j < 4, j ∉ freeHeads → digitAt t' j = digitAt baseT j) ∧
        (∀ j ∈ freeHeads, digitAt t' j = 0 ∨
          (17 ≤ digitAt t' j ∧
           (∀ m₀, ms.head? = some m₀ → m₀ ≤ smask j (digitAt t' j - 17)) ∧
           (smask j (digitAt t' j - 17) = prevM → prevH < j))) ∧
        (singMasksList t' freeHeads).Perm ms := by
  intro ms
  induction ms with
  | nil =>
    intro prevM prevH freeHeads baseT _ _ hbase_lt hbase0 _ _ _ t' ht'
    simp only [enumSingAux, List.mem_singleton] at ht'
    subst t'
    refine ⟨hbase_lt, fun j _ _ => rfl, fun j hj => Or.inl (hbase0 j hj), ?_⟩
    unfold singMasksList
    have hnone : freeHeads.filterMap (fun h =>
        if digitAt baseT h ≥ 17 then some (smask h (digitAt baseT h - 17)) else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro h hh
      have h0 := hbase0 h hh
      simp [h0]
    rw [hnone]
  | cons m ms' ih =>
    intro prevM prevH freeHeads baseT hnd hlt hbase_lt hbase0 hms_lt hms_pw hprev t' ht'
    simp only [enumSingAux, List.mem_flatMap] at ht'
    obtain ⟨h, hh_free, ht'_branch⟩ := ht'
    by_cases hcond : (h >= (if m == prevM then prevH + 1 else 0) && (((m >>> h) &&& 1) == 1)) = true
    · simp only [hcond, ↓reduceIte] at ht'_branch
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨hminH, hbit⟩
      have hh_lt : h < 4 := hlt h hh_free
      have hm_lt : m < 16 := hms_lt m List.mem_cons_self
      have hidx_lt : smaskIdx h m < 8 := smaskIdx_lt_8 hh_lt hm_lt
      let t₁ := setDigit baseT h (17 + smaskIdx h m)
      have ht1_lt : t₁ < 390625 := setDigit_lt hbase_lt hh_lt (by omega)
      have hfree'_nd : (freeHeads.filter (· != h)).Nodup := hnd.filter _
      have hfree'_lt : ∀ j ∈ freeHeads.filter (· != h), j < 4 := fun j hj =>
        hlt j (List.mem_filter.1 hj).1
      have hbase'_0 : ∀ j ∈ freeHeads.filter (· != h), digitAt t₁ j = 0 := fun j hj => by
        rw [List.mem_filter] at hj
        have hj_ne : j ≠ h := bne_iff_ne.1 hj.2
        rw [digitAt_setDigit_ne hbase_lt hh_lt (hlt j hj.1) hj_ne (by omega)]
        exact hbase0 j hj.1
      have hms'_lt : ∀ x ∈ ms', x < 16 := fun x hx => hms_lt x (List.mem_cons_of_mem _ hx)
      have hms'_pw : ms'.Pairwise (· ≤ ·) := (List.pairwise_cons.1 hms_pw).2
      have hms_le : ∀ x ∈ ms', m ≤ x := (List.pairwise_cons.1 hms_pw).1
      have hprev' : m = 16 ∨ ∀ x ∈ ms', m ≤ x := Or.inr hms_le
      obtain ⟨ht'_lt, ht'_out, ht'_in, ht'_perm⟩ :=
        ih m h (freeHeads.filter (· != h)) t₁ hfree'_nd hfree'_lt ht1_lt hbase'_0 hms'_lt hms'_pw hprev' ht'_branch
      have hh_notin : h ∉ freeHeads.filter (· != h) := by simp
      have hdig_h : digitAt t' h = 17 + smaskIdx h m := by
        rw [ht'_out h hh_lt hh_notin]
        exact digitAt_setDigit_self hbase_lt hh_lt (by omega)
      have hsm_h : smask h (digitAt t' h - 17) = m := by
        rw [hdig_h, Nat.add_sub_cancel_left]
        exact smask_smaskIdx hh_lt hm_lt hbit
      refine ⟨ht'_lt, ?_, ?_, ?_⟩
      · intro j hj hj_notin
        have hj_ne : j ≠ h := fun he => hj_notin (he ▸ hh_free)
        have hj_notin' : j ∉ freeHeads.filter (· != h) := fun hmem => hj_notin (List.mem_filter.1 hmem).1
        rw [ht'_out j hj hj_notin']
        exact digitAt_setDigit_ne hbase_lt hh_lt hj hj_ne (by omega)
      · intro j hj
        by_cases hjh : j = h
        · subst hjh
          right
          refine ⟨by omega, fun m₀ hm0 => ?_, fun hmp => ?_⟩
          · simp only [List.head?_cons, Option.some.injEq] at hm0
            subst hm0; rw [hsm_h]
          · rw [hsm_h] at hmp
            simp only [hmp, ↓reduceIte] at hminH
            omega
        · have hj' : j ∈ freeHeads.filter (· != h) :=
            List.mem_filter.2 ⟨hj, bne_iff_ne.2 hjh⟩
          rcases ht'_in j hj' with hj0 | ⟨hj17, _, hj_prev⟩
          · exact Or.inl hj0
          · right
            have hsm_mem : smask j (digitAt t' j - 17) ∈ ms' := by
              rw [← ht'_perm.mem_iff, mem_singMasksList_iff]
              exact ⟨j, hj', hj17, rfl⟩
            have hm_le_sm : m ≤ smask j (digitAt t' j - 17) := hms_le _ hsm_mem
            refine ⟨hj17, fun m₀ hm0 => ?_, fun hmp => ?_⟩
            · simp only [List.head?_cons, Option.some.injEq] at hm0
              subst hm0; exact hm_le_sm
            · rcases hprev with rfl | hprev_le
              · have hlt25 := digitAt_lt_25 t' j
                have hlt16 := smask_lt_16 (hlt j hj) (by omega : digitAt t' j - 17 < 8)
                omega
              · have hpm : prevM ≤ m := hprev_le m List.mem_cons_self
                have hm_eq : m = prevM := by omega
                have hlt_h := hj_prev (by rw [hmp, hm_eq])
                simp only [hm_eq, ↓reduceIte] at hminH
                omega
      · have hperm_f := singMasksList_perm_filter freeHeads hnd hh_free (t := t')
        have hge17 : digitAt t' h ≥ 17 := by omega
        simp only [hge17, ↓reduceIte, hsm_h] at hperm_f
        have hmem_m : m ∈ singMasksList t' freeHeads := by
          rw [mem_singMasksList_iff]
          exact ⟨h, hh_free, hge17, hsm_h⟩
        exact (List.perm_cons_erase hmem_m).trans (List.Perm.cons m (hperm_f.symm.trans ht'_perm))
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.mem_nil_iff] at ht'_branch

private theorem enumSingAux_nodup :
    ∀ (ms : List ℕ) (prevM prevH : ℕ) (freeHeads : List ℕ) (baseT : ℕ),
      freeHeads.Nodup → (∀ h ∈ freeHeads, h < 4) → baseT < 390625 →
      (∀ h ∈ freeHeads, digitAt baseT h = 0) →
      (∀ m ∈ ms, m < 16) → ms.Pairwise (· ≤ ·) →
      (prevM = 16 ∨ ∀ m ∈ ms, prevM ≤ m) →
      (enumSingAux ms prevM prevH freeHeads baseT).Nodup := by
  intro ms
  induction ms with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _; simp [enumSingAux]
  | cons m ms' ih =>
    intro prevM prevH freeHeads baseT hnd hlt hbase_lt hbase0 hms_lt hms_pw hprev
    unfold enumSingAux
    rw [List.nodup_flatMap]
    constructor
    · intro h hh
      dsimp only
      by_cases hcond : (h >= (if m == prevM then prevH + 1 else 0) && (((m >>> h) &&& 1) == 1)) = true
      · simp only [hcond, ↓reduceIte]
        have hh_lt := hlt h hh
        have hm_lt := hms_lt m List.mem_cons_self
        have hidx_lt := smaskIdx_lt_8 hh_lt hm_lt
        let t₁ := setDigit baseT h (17 + smaskIdx h m)
        refine ih m h (freeHeads.filter (· != h)) t₁ (hnd.filter _)
          (fun j hj => hlt j (List.mem_filter.1 hj).1)
          (setDigit_lt hbase_lt hh_lt (by omega)) ?_
          (fun x hx => hms_lt x (List.mem_cons_of_mem _ hx))
          (List.pairwise_cons.1 hms_pw).2
          (Or.inr (List.pairwise_cons.1 hms_pw).1)
        intro j hj
        rw [List.mem_filter] at hj
        rw [digitAt_setDigit_ne hbase_lt hh_lt (hlt j hj.1) (bne_iff_ne.1 hj.2) (by omega)]
        exact hbase0 j hj.1
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.nodup_nil]
    · refine hnd.pairwise_of_forall_ne fun h₁ hh₁ h₂ hh₂ hne => ?_
      intro t' ht1 ht2
      dsimp only at ht1 ht2
      by_cases hc1 : (h₁ >= (if m == prevM then prevH + 1 else 0) && (((m >>> h₁) &&& 1) == 1)) = true
      · simp only [hc1, ↓reduceIte] at ht1
        by_cases hc2 : (h₂ >= (if m == prevM then prevH + 1 else 0) && (((m >>> h₂) &&& 1) == 1)) = true
        · simp only [hc2, ↓reduceIte] at ht2
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc1 hc2
          have hlt1 := hlt h₁ hh₁
          have hlt2 := hlt h₂ hh₂
          have hm_lt := hms_lt m List.mem_cons_self
          have hidx1 := smaskIdx_lt_8 hlt1 hm_lt
          have hidx2 := smaskIdx_lt_8 hlt2 hm_lt
          let t₁ := setDigit baseT h₁ (17 + smaskIdx h₁ m)
          let t₂ := setDigit baseT h₂ (17 + smaskIdx h₂ m)
          have hms'_lt : ∀ x ∈ ms', x < 16 := fun x hx => hms_lt x (List.mem_cons_of_mem _ hx)
          have hms'_pw : ms'.Pairwise (· ≤ ·) := (List.pairwise_cons.1 hms_pw).2
          have hms_le : ∀ x ∈ ms', m ≤ x := (List.pairwise_cons.1 hms_pw).1
          have hp1 := enumSingAux_props ms' m h₁ (freeHeads.filter (· != h₁)) t₁ (hnd.filter _)
            (fun j hj => hlt j (List.mem_filter.1 hj).1) (setDigit_lt hbase_lt hlt1 (by omega))
            (fun j hj => by
              rw [List.mem_filter] at hj
              rw [digitAt_setDigit_ne hbase_lt hlt1 (hlt j hj.1) (bne_iff_ne.1 hj.2) (by omega)]
              exact hbase0 j hj.1)
            hms'_lt hms'_pw (Or.inr hms_le) ht1
          have hp2 := enumSingAux_props ms' m h₂ (freeHeads.filter (· != h₂)) t₂ (hnd.filter _)
            (fun j hj => hlt j (List.mem_filter.1 hj).1) (setDigit_lt hbase_lt hlt2 (by omega))
            (fun j hj => by
              rw [List.mem_filter] at hj
              rw [digitAt_setDigit_ne hbase_lt hlt2 (hlt j hj.1) (bne_iff_ne.1 hj.2) (by omega)]
              exact hbase0 j hj.1)
            hms'_lt hms'_pw (Or.inr hms_le) ht2
          have h1_notin : h₁ ∉ freeHeads.filter (· != h₁) := by simp
          have h2_notin : h₂ ∉ freeHeads.filter (· != h₂) := by simp
          have hd1 : digitAt t' h₁ = 17 + smaskIdx h₁ m := by
            rw [hp1.2.1 h₁ hlt1 h1_notin]; exact digitAt_setDigit_self hbase_lt hlt1 (by omega)
          have hd2 : digitAt t' h₂ = 17 + smaskIdx h₂ m := by
            rw [hp2.2.1 h₂ hlt2 h2_notin]; exact digitAt_setDigit_self hbase_lt hlt2 (by omega)
          have hsm1 : smask h₁ (digitAt t' h₁ - 17) = m := by
            rw [hd1, Nat.add_sub_cancel_left]; exact smask_smaskIdx hlt1 hm_lt hc1.2
          have hsm2 : smask h₂ (digitAt t' h₂ - 17) = m := by
            rw [hd2, Nat.add_sub_cancel_left]; exact smask_smaskIdx hlt2 hm_lt hc2.2
          have h2_in1 : h₂ ∈ freeHeads.filter (· != h₁) := List.mem_filter.2 ⟨hh₂, bne_iff_ne.2 hne.symm⟩
          have h1_in2 : h₁ ∈ freeHeads.filter (· != h₂) := List.mem_filter.2 ⟨hh₁, bne_iff_ne.2 hne⟩
          rcases hp1.2.2.1 h₂ h2_in1 with h2z | ⟨_, _, h12⟩
          · omega
          · rcases hp2.2.2.1 h₁ h1_in2 with h1z | ⟨_, _, h21⟩
            · omega
            · have a := h12 hsm2
              have b := h21 hsm1
              omega
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte, List.mem_nil_iff] at ht2
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte, List.mem_nil_iff] at ht1

private theorem list_min_of_ne_nil : ∀ (l : List ℕ), l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, x ≤ y
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton.2 rfl, fun y hy => by rw [List.mem_singleton.1 hy]⟩
  | x :: y :: rest, _ => by
    obtain ⟨m, hm_in, hm_le⟩ := list_min_of_ne_nil (y :: rest) (List.cons_ne_nil _ _)
    by_cases hxm : x ≤ m
    · refine ⟨x, List.mem_cons_self, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact le_refl _
      · exact hxm.trans (hm_le z hz')
    · refine ⟨m, List.mem_cons_of_mem _ hm_in, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · omega
      · exact hm_le z hz'

private theorem enumSingAux_complete :
    ∀ (ms : List ℕ) (prevM prevH : ℕ) (freeHeads : List ℕ) (baseT t : ℕ),
      freeHeads.Nodup → (∀ h ∈ freeHeads, h < 4) → baseT < 390625 → t < 390625 →
      (∀ h ∈ freeHeads, digitAt baseT h = 0) →
      (∀ j < 4, j ∉ freeHeads → digitAt t j = digitAt baseT j) →
      (∀ h ∈ freeHeads, digitAt t h = 0 ∨ 17 ≤ digitAt t h) →
      (∀ m ∈ ms, m < 16) → ms.Pairwise (· ≤ ·) →
      (prevM = 16 ∨ ∀ m ∈ ms, prevM ≤ m) →
      (∀ h ∈ freeHeads, 17 ≤ digitAt t h → smask h (digitAt t h - 17) = prevM → prevH < h) →
      (singMasksList t freeHeads).Perm ms →
      t ∈ enumSingAux ms prevM prevH freeHeads baseT := by
  intro ms
  induction ms with
  | nil =>
    intro prevM prevH freeHeads baseT t _ hlt hbase_lt ht_lt hbase0 hout hin _ _ _ _ hperm
    simp only [enumSingAux, List.mem_singleton]
    have hnil : singMasksList t freeHeads = [] := (List.Perm.nil_eq hperm.symm).symm
    refine setDigit_eq_of_digits ht_lt hbase_lt fun j hj => ?_
    by_cases hjf : j ∈ freeHeads
    · rw [hbase0 j hjf]
      rcases hin j hjf with h0 | h17
      · exact h0
      · exfalso
        have hmem : smask j (digitAt t j - 17) ∈ singMasksList t freeHeads := by
          rw [mem_singMasksList_iff]; exact ⟨j, hjf, h17, rfl⟩
        rw [hnil] at hmem; simp at hmem
    · exact hout j hj hjf
  | cons m ms' ih =>
    intro prevM prevH freeHeads baseT t hnd hlt hbase_lt ht_lt hbase0 hout hin hms_lt hms_pw hprev hstrict hperm
    have hm_in : m ∈ singMasksList t freeHeads := hperm.symm.subset List.mem_cons_self
    let cands := freeHeads.filter fun h => decide (digitAt t h ≥ 17 ∧ smask h (digitAt t h - 17) = m)
    have hcands_ne : cands ≠ [] := by
      rw [mem_singMasksList_iff] at hm_in
      obtain ⟨h0, hh0, h17, hsm⟩ := hm_in
      intro hemp
      have hmem : h0 ∈ cands := List.mem_filter.2 ⟨hh0, decide_eq_true ⟨h17, hsm⟩⟩
      rw [hemp] at hmem; simp at hmem
    obtain ⟨h, hh_cands, hh_min⟩ := list_min_of_ne_nil cands hcands_ne
    rw [List.mem_filter, decide_eq_true_eq] at hh_cands
    rcases hh_cands with ⟨hh_free, hh17, hh_sm⟩
    have hh_lt := hlt h hh_free
    have hdt_lt := digitAt_lt_25 t h
    have hm_lt : m < 16 := hms_lt m List.mem_cons_self
    have hidx_lt := smaskIdx_lt_8 hh_lt hm_lt
    have hbit : ((m >>> h) &&& 1) = 1 := by
      rw [← hh_sm]; exact smask_bit_self hh_lt (by omega)
    have hminH : h ≥ (if m == prevM then prevH + 1 else 0) := by
      split_ifs with hmp
      · have hlt' := hstrict h hh_free hh17 (by rw [hh_sm, beq_iff_eq.1 hmp])
        omega
      · omega
    have hdig_rec : 17 + smaskIdx h m = digitAt t h := by
      rw [← hh_sm, smaskIdx_smask hh_lt (by omega)]; omega
    let t₁ := setDigit baseT h (17 + smaskIdx h m)
    have ht1_lt : t₁ < 390625 := setDigit_lt hbase_lt hh_lt (by omega)
    have hms'_lt : ∀ x ∈ ms', x < 16 := fun x hx => hms_lt x (List.mem_cons_of_mem _ hx)
    have hms'_pw : ms'.Pairwise (· ≤ ·) := (List.pairwise_cons.1 hms_pw).2
    have hms_le : ∀ x ∈ ms', m ≤ x := (List.pairwise_cons.1 hms_pw).1
    have ht_in_rec : t ∈ enumSingAux ms' m h (freeHeads.filter (· != h)) t₁ := by
      refine ih m h (freeHeads.filter (· != h)) t₁ t (hnd.filter _)
        (fun j hj => hlt j (List.mem_filter.1 hj).1) ht1_lt ht_lt ?_ ?_ ?_
        hms'_lt hms'_pw (Or.inr hms_le) ?_ ?_
      · intro j hj
        rw [List.mem_filter] at hj
        rw [digitAt_setDigit_ne hbase_lt hh_lt (hlt j hj.1) (bne_iff_ne.1 hj.2) (by omega)]
        exact hbase0 j hj.1
      · intro j hj hj_notin
        by_cases hjh : j = h
        · subst hjh
          rw [digitAt_setDigit_self hbase_lt hh_lt (by omega), hdig_rec]
        · have hj_notin' : j ∉ freeHeads := fun hmem =>
            hj_notin (List.mem_filter.2 ⟨hmem, bne_iff_ne.2 hjh⟩)
          rw [digitAt_setDigit_ne hbase_lt hh_lt hj hjh (by omega)]
          exact hout j hj hj_notin'
      · intro j hj; exact hin j (List.mem_filter.1 hj).1
      · intro j hj hj17 hjsm
        rw [List.mem_filter] at hj
        have hj_ne : j ≠ h := bne_iff_ne.1 hj.2
        have hj_cands : j ∈ cands := List.mem_filter.2 ⟨hj.1, decide_eq_true ⟨hj17, hjsm⟩⟩
        have hle := hh_min j hj_cands
        omega
      · have hpf := singMasksList_perm_filter freeHeads hnd hh_free (t := t)
        simp only [hh17, ↓reduceIte, hh_sm] at hpf
        have hperm' : (m :: singMasksList t (freeHeads.filter (· != h))).Perm (m :: ms') := by
          have hm_mem : m ∈ singMasksList t freeHeads := by
            rw [mem_singMasksList_iff]; exact ⟨h, hh_free, hh17, hh_sm⟩
          exact (List.Perm.cons m hpf).trans ((List.perm_cons_erase hm_mem).symm.trans hperm)
        exact List.Perm.cons_inv hperm'
    unfold enumSingAux
    rw [List.mem_flatMap]
    refine ⟨h, hh_free, ?_⟩
    have hcond : (h >= (if m == prevM then prevH + 1 else 0) && (((m >>> h) &&& 1) == 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨by simpa [beq_iff_eq] using hminH, hbit⟩
    simp only [hcond, ↓reduceIte]
    exact ht_in_rec

private theorem baseT_digitAt (n0 n1 n2 n3 : ℕ) (h0 : n0 < 17) (h1 : n1 < 17) (h2 : n2 < 17) (h3 : n3 < 17) :
    let b := n0 + 25 * (n1 + 25 * (n2 + 25 * n3))
    digitAt b 0 = n0 ∧ digitAt b 1 = n1 ∧ digitAt b 2 = n2 ∧ digitAt b 3 = n3 := by
  dsimp only
  simp only [digitAt, pow25]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem enumGroupCode_spec {t : ℕ} (ht : t < 390625) :
    t ∈ enumGroupCode (groupCode t) ∧
    (enumGroupCode (groupCode t)).Nodup ∧
    ∀ t' ∈ enumGroupCode (groupCode t), t' < 390625 ∧ groupCode t' = groupCode t := by
  let d0 := digitAt t 0
  let d1 := digitAt t 1
  let d2 := digitAt t 2
  let d3 := digitAt t 3
  have hd0 := digitAt_lt_25 t 0
  have hd1 := digitAt_lt_25 t 1
  have hd2 := digitAt_lt_25 t 2
  have hd3 := digitAt_lt_25 t 3
  let ns0 := if 1 ≤ d0 && d0 ≤ 16 then d0 else 0
  let ns1 := if 1 ≤ d1 && d1 ≤ 16 then d1 else 0
  let ns2 := if 1 ≤ d2 && d2 ≤ 16 then d2 else 0
  let ns3 := if 1 ≤ d3 && d3 ≤ 16 then d3 else 0
  let s0 := if d0 ≥ 17 then smask 0 (d0 - 17) + 1 else 17
  let s1 := if d1 ≥ 17 then smask 1 (d1 - 17) + 1 else 17
  let s2 := if d2 ≥ 17 then smask 2 (d2 - 17) + 1 else 17
  let s3 := if d3 ≥ 17 then smask 3 (d3 - 17) + 1 else 17
  have hns0 : ns0 < 17 := by
    dsimp [ns0]; split_ifs with h <;> [ (simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega); omega ]
  have hns1 : ns1 < 17 := by
    dsimp [ns1]; split_ifs with h <;> [ (simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega); omega ]
  have hns2 : ns2 < 17 := by
    dsimp [ns2]; split_ifs with h <;> [ (simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega); omega ]
  have hns3 : ns3 < 17 := by
    dsimp [ns3]; split_ifs with h <;> [ (simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega); omega ]
  have hs0_bd : 1 ≤ s0 ∧ s0 ≤ 17 := by
    dsimp [s0]; split_ifs
    · have hsm := smask_lt_16 (by decide : 0 < 4) (by omega : d0 - 17 < 8); omega
    · omega
  have hs1_bd : 1 ≤ s1 ∧ s1 ≤ 17 := by
    dsimp [s1]; split_ifs
    · have hsm := smask_lt_16 (by decide : 1 < 4) (by omega : d1 - 17 < 8); omega
    · omega
  have hs2_bd : 1 ≤ s2 ∧ s2 ≤ 17 := by
    dsimp [s2]; split_ifs
    · have hsm := smask_lt_16 (by decide : 2 < 4) (by omega : d2 - 17 < 8); omega
    · omega
  have hs3_bd : 1 ≤ s3 ∧ s3 ≤ 17 := by
    dsimp [s3]; split_ifs
    · have hsm := smask_lt_16 (by decide : 3 < 4) (by omega : d3 - 17 < 8); omega
    · omega
  let r := sort4 s0 s1 s2 s3
  have hr_perm := sort4_perm s0 s1 s2 s3
  have hr_sort := sort4_sorted s0 s1 s2 s3
  have hr_lt18 : r.1 ≤ 17 ∧ r.2.1 ≤ 17 ∧ r.2.2.1 ≤ 17 ∧ r.2.2.2 ≤ 17 := by
    have hmem : ∀ z ∈ [r.1, r.2.1, r.2.2.1, r.2.2.2], z ≤ 17 := fun z hz => by
      rw [hr_perm.mem_iff] at hz
      rcases (by simp at hz; exact hz : z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3) with rfl | rfl | rfl | rfl <;> omega
    exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  let p0 := if r.1 == 17 then 0 else r.1
  let p1 := if r.2.1 == 17 then 0 else r.2.1
  let p2 := if r.2.2.1 == 17 then 0 else r.2.2.1
  let p3 := if r.2.2.2 == 17 then 0 else r.2.2.2
  have hp0 : p0 < 17 := by dsimp [p0]; by_cases h : r.1 = 17 <;> simp [h]; omega
  have hp1 : p1 < 17 := by dsimp [p1]; by_cases h : r.2.1 = 17 <;> simp [h]; omega
  have hp2 : p2 < 17 := by dsimp [p2]; by_cases h : r.2.2.1 = 17 <;> simp [h]; omega
  have hp3 : p3 < 17 := by dsimp [p3]; by_cases h : r.2.2.2 = 17 <;> simp [h]; omega
  let nsCode := ns0 + 17 * (ns1 + 17 * (ns2 + 17 * ns3))
  let ssCode := p0 + 17 * (p1 + 17 * (p2 + 17 * p3))
  have hnsCode_lt : nsCode < 83521 := by dsimp [nsCode]; omega
  have hunpack :
      let g := groupCode t
      g % 83521 = nsCode ∧ g / 83521 = ssCode ∧
      nsCode % 17 = ns0 ∧ (nsCode / 17) % 17 = ns1 ∧
      (nsCode / 289) % 17 = ns2 ∧ (nsCode / 4913) % 17 = ns3 ∧
      ssCode % 17 = p0 ∧ (ssCode / 17) % 17 = p1 ∧
      (ssCode / 289) % 17 = p2 ∧ (ssCode / 4913) % 17 = p3 := by
    have hg_eq : groupCode t = nsCode + 83521 * ssCode := rfl
    rw [hg_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [nsCode, ssCode] <;> omega
  let baseT := ns0 + 25 * (ns1 + 25 * (ns2 + 25 * ns3))
  let freeHeads := [0, 1, 2, 3].filter fun h =>
    (match h with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) == 0
  let ss := ([p0, p1, p2, p3].filter (· > 0)).map (· - 1)
  have henum_eq : enumGroupCode (groupCode t) = enumSingAux ss 16 0 freeHeads baseT := by
    simp only [enumGroupCode, hunpack.1, hunpack.2.1, hunpack.2.2.1, hunpack.2.2.2.1,
      hunpack.2.2.2.2.1, hunpack.2.2.2.2.2.1, hunpack.2.2.2.2.2.2.1, hunpack.2.2.2.2.2.2.2.1,
      hunpack.2.2.2.2.2.2.2.2.1, hunpack.2.2.2.2.2.2.2.2.2]
    rfl
  have hbase_lt : baseT < 390625 := by dsimp [baseT]; omega
  have hbase_dig : ∀ h < 4, digitAt baseT h =
      (match h with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) := by
    have hbd := baseT_digitAt ns0 ns1 ns2 ns3 hns0 hns1 hns2 hns3
    intro h hh
    rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl | rfl
    · exact hbd.1
    · exact hbd.2.1
    · exact hbd.2.2.1
    · exact hbd.2.2.2
  have hfree_nd : freeHeads.Nodup := (by decide : ([0, 1, 2, 3] : List ℕ).Nodup).filter _
  have hfree_lt : ∀ h ∈ freeHeads, h < 4 := fun h hh => by
    have hm := (List.mem_filter.1 hh).1
    rcases (by simp at hm; exact hm : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl | rfl <;> decide
  have hbase0 : ∀ h ∈ freeHeads, digitAt baseT h = 0 := fun h hh => by
    rw [hbase_dig h (hfree_lt h hh)]
    exact beq_iff_eq.1 (List.mem_filter.1 hh).2
  have hss_perm : ss.Perm (singMasksList t freeHeads) := by
    have hp_filt : (([p0, p1, p2, p3].filter (· > 0)).map (· - 1)).Perm
        (([s0, s1, s2, s3].filter (· < 17)).map (· - 1)) := by
      have h1 : [p0, p1, p2, p3].filter (· > 0) = [r.1, r.2.1, r.2.2.1, r.2.2.2].filter (· < 17) := by
        have hmem : ∀ z ∈ [r.1, r.2.1, r.2.2.1, r.2.2.2], 1 ≤ z ∧ z ≤ 17 := fun z hz => by
          rw [hr_perm.mem_iff] at hz
          rcases (by simp at hz; exact hz : z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3) with rfl | rfl | rfl | rfl <;> omega
        have hb0 := hmem r.1 (by simp)
        have hb1 := hmem r.2.1 (by simp)
        have hb2 := hmem r.2.2.1 (by simp)
        have hb3 := hmem r.2.2.2 (by simp)
        dsimp [p0, p1, p2, p3]
        have hf_cons : ∀ (x : ℕ) (xs ys : List ℕ), 1 ≤ x → x ≤ 17 →
            xs.filter (· > 0) = ys.filter (· < 17) →
            ((if x == 17 then 0 else x) :: xs).filter (· > 0) = (x :: ys).filter (· < 17) := by
          intro x xs ys hx1 hx17 hxy
          by_cases hx : x = 17
          · simp [hx, hxy]
          · have hgt : 0 < x := by omega
            have hlt : x < 17 := by omega
            simp [hx, hgt, hlt, hxy]
        exact hf_cons _ _ _ hb0.1 hb0.2 (hf_cons _ _ _ hb1.1 hb1.2
          (hf_cons _ _ _ hb2.1 hb2.2 (hf_cons _ _ _ hb3.1 hb3.2 rfl)))
      rw [h1]
      exact (hr_perm.filter _).map _
    have hs_eq : ([s0, s1, s2, s3].filter (· < 17)).map (· - 1) = singMasksList t freeHeads := by
      have head_sing_item : ∀ (h : ℕ) (hh : h < 4),
          let d := digitAt t h
          let ns := if 1 ≤ d && d ≤ 16 then d else 0
          let s := if d ≥ 17 then smask h (d - 17) + 1 else 17
          ([s].filter (· < 17)).map (· - 1) =
            (if ns == 0 then (if d ≥ 17 then [smask h (d - 17)] else []) else []) := by
        intro h hh
        dsimp only
        have hdlt := digitAt_lt_25 t h
        by_cases h17 : digitAt t h ≥ 17
        · have hsm := smask_lt_16 hh (by omega : digitAt t h - 17 < 8)
          have hns_false : (1 ≤ digitAt t h && digitAt t h ≤ 16) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
          have hlt17 : smask h (digitAt t h - 17) + 1 < 17 := by omega
          simp only [h17, ↓reduceIte]
          rw [List.filter_cons, if_pos (decide_eq_true hlt17), List.filter_nil, List.map_singleton,
            Nat.add_sub_cancel]
          simp [hns_false]
        · by_cases h0 : digitAt t h = 0 <;> simp [h17, h0]
      have c0 := head_sing_item 0 (by decide)
      have c1 := head_sing_item 1 (by decide)
      have c2 := head_sing_item 2 (by decide)
      have c3 := head_sing_item 3 (by decide)
      dsimp only at c0 c1 c2 c3
      have h_lhs : ([s0, s1, s2, s3].filter (· < 17)).map (· - 1) =
          ([s0].filter (· < 17)).map (· - 1) ++
          (([s1].filter (· < 17)).map (· - 1) ++
          (([s2].filter (· < 17)).map (· - 1) ++
          ([s3].filter (· < 17)).map (· - 1))) := by
        rw [show [s0, s1, s2, s3] = [s0] ++ ([s1] ++ ([s2] ++ [s3])) from rfl,
          List.filter_append, List.filter_append, List.filter_append,
          List.map_append, List.map_append, List.map_append]
      have h_rhs : singMasksList t freeHeads =
          (if ns0 == 0 then (if d0 ≥ 17 then [smask 0 (d0 - 17)] else []) else []) ++
          ((if ns1 == 0 then (if d1 ≥ 17 then [smask 1 (d1 - 17)] else []) else []) ++
          ((if ns2 == 0 then (if d2 ≥ 17 then [smask 2 (d2 - 17)] else []) else []) ++
          (if ns3 == 0 then (if d3 ≥ 17 then [smask 3 (d3 - 17)] else []) else []))) := by
        have hsm_app : ∀ xs ys : List ℕ, singMasksList t (xs ++ ys) = singMasksList t xs ++ singMasksList t ys :=
          fun xs ys => List.filterMap_append
        have h1 : ∀ (h : ℕ),
            singMasksList t ([h].filter fun i =>
              (match i with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) == 0) =
            (if (match h with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) == 0 then
              (if digitAt t h ≥ 17 then [smask h (digitAt t h - 17)] else []) else []) := by
          intro h
          by_cases h0 : ((match h with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) == 0) = true
          · simp only [h0, ↓reduceIte, List.filter_cons, List.filter_nil]
            by_cases h17 : digitAt t h ≥ 17 <;> simp [singMasksList, h17]
          · simp [h0, singMasksList]
        dsimp [freeHeads]
        rw [show [0, 1, 2, 3] = [0] ++ ([1] ++ ([2] ++ [3])) from rfl,
          List.filter_append, List.filter_append, List.filter_append,
          hsm_app, hsm_app, hsm_app]
        rw [h1 0, h1 1, h1 2, h1 3]
        rfl
      rw [h_lhs, c0, c1, c2, c3, ← h_rhs]
    exact List.Perm.trans hp_filt (List.Perm.of_eq hs_eq)
  have hss_lt : ∀ m ∈ ss, m < 16 := fun m hm => by
    have hm' := hss_perm.subset hm
    rw [mem_singMasksList_iff] at hm'
    obtain ⟨h, hh, h17, rfl⟩ := hm'
    exact smask_lt_16 (hfree_lt h hh) (by have := digitAt_lt_25 t h; omega)
  have hss_pw : ss.Pairwise (· ≤ ·) := by
    dsimp [ss]
    have hfilt_pw : ([p0, p1, p2, p3].filter (· > 0)).Pairwise (· ≤ ·) := by
      have hp_le : ∀ x y : ℕ, x ≤ y → y ≤ 17 →
          decide ((if x == 17 then 0 else x) > 0) = true →
          decide ((if y == 17 then 0 else y) > 0) = true →
          (if x == 17 then 0 else x) ≤ (if y == 17 then 0 else y) := by
        intro x y hxy _ h1 h2
        by_cases hx17 : x = 17
        · simp [hx17] at h1
        · by_cases hy17 : y = 17
          · simp [hy17] at h2
          · simp [hx17, hy17]; omega
      have hsub_pw : ∀ (l : List ℕ),
          l.Pairwise (fun x y => decide (x > 0) = true → decide (y > 0) = true → x ≤ y) →
          (l.filter (· > 0)).Pairwise (· ≤ ·) := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          have hcons := List.pairwise_cons.1 hl
          rw [List.filter_cons]
          by_cases hx : decide (x > 0) = true
          · simp only [hx, ↓reduceIte, List.pairwise_cons]
            exact ⟨fun y hy => hcons.1 y (List.mem_filter.1 hy).1 hx (List.mem_filter.1 hy).2, ih hcons.2⟩
          · simp only [hx, Bool.false_eq_true, ↓reduceIte]
            exact ih hcons.2
      refine hsub_pw [p0, p1, p2, p3] ?_
      dsimp [p0, p1, p2, p3]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨?_, ?_, ?_, fun _ h => h.elim, List.Pairwise.nil⟩
      · intro z hz
        rcases hz with rfl | rfl | rfl
        · exact hp_le _ _ hr_sort.1 (by omega)
        · exact hp_le _ _ (hr_sort.1.trans hr_sort.2.1) (by omega)
        · exact hp_le _ _ (hr_sort.1.trans (hr_sort.2.1.trans hr_sort.2.2)) (by omega)
      · intro z hz
        rcases hz with rfl | rfl
        · exact hp_le _ _ hr_sort.2.1 (by omega)
        · exact hp_le _ _ (hr_sort.2.1.trans hr_sort.2.2) (by omega)
      · intro z hz
        rcases hz with rfl
        exact hp_le _ _ hr_sort.2.2 (by omega)
    exact hfilt_pw.map _ fun a b hab => Nat.sub_le_sub_right hab 1
  have hns_match : ∀ (d : ℕ), d < 25 →
      let ns := if 1 ≤ d && d ≤ 16 then d else 0
      (ns ≠ 0 → d = ns) ∧ (ns = 0 → d = 0 ∨ 17 ≤ d) := by
    intro d hd
    dsimp only
    by_cases h1 : 1 ≤ d <;> by_cases h2 : d ≤ 16 <;> simp [h1, h2] <;> omega
  rw [henum_eq]
  refine ⟨?_, ?_, ?_⟩
  · refine enumSingAux_complete ss 16 0 freeHeads baseT t hfree_nd hfree_lt hbase_lt ht hbase0
      ?_ ?_ hss_lt hss_pw (Or.inl rfl) ?_ hss_perm.symm
    · intro j hj hj_notin
      rw [hbase_dig j hj]
      have hne0 : (match j with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) ≠ 0 := fun h0 =>
        hj_notin (List.mem_filter.2 ⟨by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp, beq_iff_eq.2 h0⟩)
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact (hns_match d0 hd0).1 hne0
      · exact (hns_match d1 hd1).1 hne0
      · exact (hns_match d2 hd2).1 hne0
      · exact (hns_match d3 hd3).1 hne0
    · intro j hj
      have hm0 : (match j with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) = 0 :=
        beq_iff_eq.1 (List.mem_filter.1 hj).2
      have hj_lt := hfree_lt j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact (hns_match d0 hd0).2 hm0
      · exact (hns_match d1 hd1).2 hm0
      · exact (hns_match d2 hd2).2 hm0
      · exact (hns_match d3 hd3).2 hm0
    · intro j hj hj17 h16
      exfalso
      have hi : digitAt t j - 17 < 8 := by have := digitAt_lt_25 t j; omega
      have hlt16 := smask_lt_16 (hfree_lt j hj) hi
      omega
  · exact enumSingAux_nodup ss 16 0 freeHeads baseT hfree_nd hfree_lt hbase_lt hbase0 hss_lt hss_pw (Or.inl rfl)
  · intro t' ht'
    obtain ⟨ht'_lt, ht'_out, ht'_in, ht'_perm⟩ :=
      enumSingAux_props ss 16 0 freeHeads baseT hfree_nd hfree_lt hbase_lt hbase0 hss_lt hss_pw (Or.inl rfl) ht'
    refine ⟨ht'_lt, ?_⟩
    have hns_eq : ∀ j < 4,
        (if 1 ≤ digitAt t' j && digitAt t' j ≤ 16 then digitAt t' j else 0) =
        (match j with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) := by
      intro j hj
      by_cases hjf : j ∈ freeHeads
      · have hm0 : (match j with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) = 0 :=
          beq_iff_eq.1 (List.mem_filter.1 hjf).2
        rw [hm0]
        rcases ht'_in j hjf with h0 | ⟨h17, _, _⟩
        · simp [h0]
        · split_ifs with hc
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
          · rfl
      · rw [ht'_out j hj hjf, hbase_dig j hj]
        have hne0 : (match j with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) ≠ 0 := fun h0 =>
          hjf (List.mem_filter.2 ⟨by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp, beq_iff_eq.2 h0⟩)
        have hns_id : ∀ x, x ≠ 0 → x < 17 → (if 1 ≤ x && x ≤ 16 then x else 0) = x := by
          intro x hx1 hx2
          have : (1 ≤ x && x ≤ 16) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          rw [this]; rfl
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · exact hns_id ns0 hne0 hns0
        · exact hns_id ns1 hne0 hns1
        · exact hns_id ns2 hne0 hns2
        · exact hns_id ns3 hne0 hns3
    have hsing_perm : (singMasksList t' freeHeads).Perm (singMasksList t freeHeads) := ht'_perm.trans hss_perm
    have hall_sing_perm : (singMasksList t' [0, 1, 2, 3]).Perm (singMasksList t [0, 1, 2, 3]) := by
      have hsub : ∀ u : ℕ, (∀ j < 4, j ∉ freeHeads → digitAt u j < 17) →
          singMasksList u [0, 1, 2, 3] = singMasksList u freeHeads := by
        intro u hu
        have hstep : ∀ (xs : List ℕ), (∀ j ∈ xs, j < 4) →
            (∀ j ∈ xs, j ∉ freeHeads → digitAt u j < 17) →
            singMasksList u xs =
              singMasksList u (xs.filter fun h =>
                (match h with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) == 0) := by
          intro xs
          induction xs with
          | nil => intro _ _; rfl
          | cons j js ih =>
            intro hjlt hju
            simp only [singMasksList, List.filter_cons]
            by_cases hcond : ((match j with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) == 0) = true
            · simp only [hcond, ↓reduceIte, List.filterMap_cons]
              have ih' := ih (fun x hx => hjlt x (List.mem_cons_of_mem _ hx))
                (fun x hx => hju x (List.mem_cons_of_mem _ hx))
              unfold singMasksList at ih'
              split_ifs <;> simp [ih']
            · have hj_not : j ∉ freeHeads := fun hf => by
                have hc := (List.mem_filter.1 hf).2
                exact absurd hc hcond
              have hlt17 := hju j List.mem_cons_self hj_not
              have hnge : ¬ (digitAt u j ≥ 17) := by omega
              simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, hnge]
              exact ih (fun x hx => hjlt x (List.mem_cons_of_mem _ hx))
                (fun x hx => hju x (List.mem_cons_of_mem _ hx))
        exact hstep [0, 1, 2, 3] (fun j hj => by
          rcases (by simp at hj; exact hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide)
          (fun j hj_mem hj => hu j (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_mem
            rcases hj_mem with rfl | rfl | rfl | rfl <;> decide) hj)
      rw [hsub t' (fun j hj hjn => by
        rw [ht'_out j hj hjn, hbase_dig j hj]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · exact hns0
        · exact hns1
        · exact hns2
        · exact hns3),
        hsub t (fun j hj hjn => by
        have hne0 : (match j with | 0 => ns0 | 1 => ns1 | 2 => ns2 | _ => ns3) ≠ 0 := fun h0 =>
          hjn (List.mem_filter.2 ⟨by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp, beq_iff_eq.2 h0⟩)
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · change d0 < 17; rw [(hns_match d0 hd0).1 hne0]; exact hns0
        · change d1 < 17; rw [(hns_match d1 hd1).1 hne0]; exact hns1
        · change d2 < 17; rw [(hns_match d2 hd2).1 hne0]; exact hns2
        · change d3 < 17; rw [(hns_match d3 hd3).1 hne0]; exact hns3)]
      exact hsing_perm
    have hsort_eq : sort4
        (if digitAt t' 0 ≥ 17 then smask 0 (digitAt t' 0 - 17) + 1 else 17)
        (if digitAt t' 1 ≥ 17 then smask 1 (digitAt t' 1 - 17) + 1 else 17)
        (if digitAt t' 2 ≥ 17 then smask 2 (digitAt t' 2 - 17) + 1 else 17)
        (if digitAt t' 3 ≥ 17 then smask 3 (digitAt t' 3 - 17) + 1 else 17) = r := by
      let r' := sort4
        (if digitAt t' 0 ≥ 17 then smask 0 (digitAt t' 0 - 17) + 1 else 17)
        (if digitAt t' 1 ≥ 17 then smask 1 (digitAt t' 1 - 17) + 1 else 17)
        (if digitAt t' 2 ≥ 17 then smask 2 (digitAt t' 2 - 17) + 1 else 17)
        (if digitAt t' 3 ≥ 17 then smask 3 (digitAt t' 3 - 17) + 1 else 17)
      have hp_r' := sort4_perm
        (if digitAt t' 0 ≥ 17 then smask 0 (digitAt t' 0 - 17) + 1 else 17)
        (if digitAt t' 1 ≥ 17 then smask 1 (digitAt t' 1 - 17) + 1 else 17)
        (if digitAt t' 2 ≥ 17 then smask 2 (digitAt t' 2 - 17) + 1 else 17)
        (if digitAt t' 3 ≥ 17 then smask 3 (digitAt t' 3 - 17) + 1 else 17)
      have hs_r' := sort4_sorted
        (if digitAt t' 0 ≥ 17 then smask 0 (digitAt t' 0 - 17) + 1 else 17)
        (if digitAt t' 1 ≥ 17 then smask 1 (digitAt t' 1 - 17) + 1 else 17)
        (if digitAt t' 2 ≥ 17 then smask 2 (digitAt t' 2 - 17) + 1 else 17)
        (if digitAt t' 3 ≥ 17 then smask 3 (digitAt t' 3 - 17) + 1 else 17)
      have hlen_sm : (singMasksList t' [0, 1, 2, 3]).length = (singMasksList t [0, 1, 2, 3]).length :=
        hall_sing_perm.length_eq
      have hpad_perm : List.Perm [r'.1, r'.2.1, r'.2.2.1, r'.2.2.2] [r.1, r.2.1, r.2.2.1, r.2.2.2] := by
        have h4 : ∀ (u : ℕ) (xs : List ℕ),
            List.Perm (xs.map fun j => if digitAt u j ≥ 17 then smask j (digitAt u j - 17) + 1 else 17)
              ((singMasksList u xs).map (· + 1) ++
                List.replicate (xs.length - (singMasksList u xs).length) 17) := by
          intro u xs
          induction xs with
          | nil => simp [singMasksList]
          | cons j js ih =>
            simp only [List.map_cons, List.length_cons] at ih ⊢
            by_cases gj : digitAt u j ≥ 17
            · simp only [singMasksList, List.filterMap_cons, gj, ↓reduceIte, List.map_cons] at ih ⊢
              have hlen_le : (List.filterMap (fun h => if digitAt u h ≥ 17 then some (smask h (digitAt u h - 17)) else none) js).length ≤ js.length :=
                List.length_filterMap_le _ _
              have hsub1 : js.length + 1 - ((List.filterMap (fun h => if digitAt u h ≥ 17 then some (smask h (digitAt u h - 17)) else none) js).length + 1) =
                  js.length - (List.filterMap (fun h => if digitAt u h ≥ 17 then some (smask h (digitAt u h - 17)) else none) js).length := by omega
              rw [show List.length (smask j (digitAt u j - 17) :: List.filterMap (fun h => if digitAt u h ≥ 17 then some (smask h (digitAt u h - 17)) else none) js) =
                  (List.filterMap (fun h => if digitAt u h ≥ 17 then some (smask h (digitAt u h - 17)) else none) js).length + 1 from rfl]
              rw [hsub1]
              exact List.Perm.cons _ ih
            · simp only [singMasksList, List.filterMap_cons, gj, ↓reduceIte] at ih ⊢
              have hlen_le : (List.filterMap (fun h => if digitAt u h ≥ 17 then some (smask h (digitAt u h - 17)) else none) js).length ≤ js.length :=
                List.length_filterMap_le _ _
              have hsub1' : js.length + 1 - (List.filterMap (fun h => if digitAt u h ≥ 17 then some (smask h (digitAt u h - 17)) else none) js).length =
                  (js.length - (List.filterMap (fun h => if digitAt u h ≥ 17 then some (smask h (digitAt u h - 17)) else none) js).length) + 1 := by omega
              rw [hsub1', List.replicate_succ]
              exact (List.Perm.cons _ ih).trans
                (List.Perm.trans List.perm_middle.symm (List.Perm.refl _))
        have ha := (h4 t' [0, 1, 2, 3]).trans ((hall_sing_perm.map (· + 1)).append (by rw [hlen_sm]))
        exact hp_r'.trans (ha.trans ((h4 t [0, 1, 2, 3]).symm.trans hr_perm.symm))
      have heq_list : [r'.1, r'.2.1, r'.2.2.1, r'.2.2.2] = [r.1, r.2.1, r.2.2.1, r.2.2.2] := by
        refine perm_sorted_eq hpad_perm ?_ ?_
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun z hz => by rcases hz with rfl | rfl | rfl <;> [exact hs_r'.1; exact hs_r'.1.trans hs_r'.2.1; exact hs_r'.1.trans (hs_r'.2.1.trans hs_r'.2.2)],
            fun z hz => by rcases hz with rfl | rfl <;> [exact hs_r'.2.1; exact hs_r'.2.1.trans hs_r'.2.2],
            fun z hz => by rcases hz with rfl; exact hs_r'.2.2, fun _ h => h.elim, List.Pairwise.nil⟩
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun z hz => by rcases hz with rfl | rfl | rfl <;> [exact hr_sort.1; exact hr_sort.1.trans hr_sort.2.1; exact hr_sort.1.trans (hr_sort.2.1.trans hr_sort.2.2)],
            fun z hz => by rcases hz with rfl | rfl <;> [exact hr_sort.2.1; exact hr_sort.2.1.trans hr_sort.2.2],
            fun z hz => by rcases hz with rfl; exact hr_sort.2.2, fun _ h => h.elim, List.Pairwise.nil⟩
      simp only [List.cons.injEq, and_true] at heq_list
      rcases heq_list with ⟨e1, e2, e3, e4⟩
      ext <;> [exact e1; exact e2; exact e3; exact e4]
    unfold groupCode
    dsimp only
    rw [hns_eq 0 (by decide), hns_eq 1 (by decide), hns_eq 2 (by decide), hns_eq 3 (by decide)]
    dsimp only [r] at hsort_eq
    change nsCode + 83521 * _ = nsCode + 83521 * _
    rw [hsort_eq]

theorem flagC_all_groups_nonneg (g : ℕ) :
    0 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin 390625 => groupCode u.1 = g),
      finalScore rawBaseScore flagCTransfers u := by
  have hrw : (∑ u ∈ Finset.univ.filter (fun u : Fin 390625 => groupCode u.1 = g),
      finalScore rawBaseScore flagCTransfers u) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin 390625 => groupCode u.1 = g), rawScore u.1 :=
    Finset.sum_congr rfl fun u _ => finalScore_flagCTransfers_eq_rawScore u
  rw [hrw]
  by_cases hne : (Finset.univ.filter (fun u : Fin 390625 => groupCode u.1 = g)).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hg : groupCode u₀.1 = g := (Finset.mem_filter.1 hu₀).2
    subst hg
    by_cases htouch : inTouchedGroups (groupCode u₀.1) = true
    · obtain ⟨_, hnd, hmem_prop⟩ := enumGroupCode_spec u₀.2
      have hbij2 : (∑ u ∈ Finset.univ.filter (fun u : Fin 390625 => groupCode u.1 = groupCode u₀.1),
          rawScore u.1) = groupScore (groupCode u₀.1) := by
        unfold groupScore
        rw [← List.sum_toFinset _ hnd]
        refine (Finset.sum_bij (fun t ht => (⟨t, (hmem_prop t (List.mem_toFinset.1 ht)).1⟩ : Fin 390625))
          (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem_prop t (List.mem_toFinset.1 ht)).2⟩)
          (fun t₁ _ t₂ _ heq => congrArg Fin.val heq)
          (fun u hu => by
            rw [Finset.mem_filter] at hu
            obtain ⟨hmem_all, _, _⟩ := enumGroupCode_spec u.2
            exact ⟨u.1, List.mem_toFinset.2 (by have h := hmem_all; rw [hu.2] at h; exact h), Fin.ext rfl⟩)
          (fun _ _ => rfl)).symm
      rw [hbij2]
      exact groupScore_nonneg_of_inTouchedGroups htouch
    · have htouchF : inTouchedGroups (groupCode u₀.1) = false := Bool.eq_false_iff.mpr htouch
      refine Finset.sum_nonneg fun u hu => ?_
      have heq := (Finset.mem_filter.1 hu).2
      exact rawScore_nonneg_of_not_inTouchedGroups u.2 (by rw [heq]; exact htouchF)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]

theorem flagC_empty_group_pos :
    0 < ∑ u ∈ Finset.univ.filter (fun u : Fin 390625 => groupCode u.1 = 0),
      finalScore rawBaseScore flagCTransfers u := by
  have h0_eq : Finset.univ.filter (fun u : Fin 390625 => groupCode u.1 = 0) = {0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hg
      have hspec := (enumGroupCode_spec u.2).1
      rw [hg] at hspec
      have he0 : enumGroupCode 0 = [0] := by decide
      rw [he0, List.mem_singleton] at hspec
      exact Fin.ext hspec
    · rintro rfl; decide
  rw [h0_eq, Finset.sum_singleton]
  simp only [Fin.val_zero, finalScore_flagCTransfers_eq_rawScore]
  have hraw0 : rawScore 0 = groupScore 0 := by
    have he0 : enumGroupCode 0 = [0] := by decide
    simp [groupScore, he0]
  rw [hraw0, flagC_empty_group_score]
  decide

end GroupEnumCompleteness

section WalkBridgeHelpers

private theorem allPerms4_nodup : allPerms4.Nodup := by decide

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


end WalkBridgeHelpers


section FlagCH2Solution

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
  | none => dsimp [encOpt]; omega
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
  fin_cases i
  · change (encodeU u).1 / 1 % 25 = encOpt 0 (u 0); dsimp [encodeU]; omega
  · change (encodeU u).1 / 25 % 25 = encOpt 1 (u 1); dsimp [encodeU]; omega
  · change (encodeU u).1 / 625 % 25 = encOpt 2 (u 2); dsimp [encodeU]; omega
  · change (encodeU u).1 / 15625 % 25 = encOpt 3 (u 3); dsimp [encodeU]; omega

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
  have ht := t.2
  change t.1 / 1 % 25 + 25 * (t.1 / 25 % 25 + 25 * (t.1 / 625 % 25 + 25 * (t.1 / 15625 % 25))) = t.1
  omega

private theorem decodeU_inj : Function.Injective decodeU :=
  Function.LeftInverse.injective encodeU_decodeU

private theorem decodeU_encodeU (u : U4)
    (hvalid : ∀ i m, u i = some (true, m) → btF m i = 1) :
    decodeU (encodeU u) = u := by
  funext i
  dsimp only [decodeU, decOpt]
  have hd := decDigit_encOpt i (u i) (fun m hm => hvalid i m hm)
  split
  · rename_i hdec
    rw [digitAt_encodeU, hd] at hdec
    cases hu : u i with
    | none => rfl
    | some bm => rw [hu] at hdec; simp at hdec
  · rename_i b m hdec
    rw [digitAt_encodeU, hd] at hdec
    cases hu : u i with
    | none => rw [hu] at hdec; simp at hdec
    | some bm =>
      rcases bm with ⟨b', m'⟩
      rw [hu] at hdec
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, hm'⟩
      exact congrArg some (Prod.ext rfl (Fin.ext hm'.symm))

theorem decodeU_zero : decodeU 0 = fun _ => none := by
  funext i
  dsimp only [decodeU, decOpt]
  have hd : digitAt (0 : Fin 390625).1 i.1 = 0 := by fin_cases i <;> decide
  split
  · rfl
  · rename_i b m hdec
    rw [hd] at hdec; simp [decDigit] at hdec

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

private theorem setDigit_lt_390625 {t h d : ℕ} (ht : t < 390625) (hh : h < 4) (hd : d < 25) :
    setDigit t h d < 390625 := by
  unfold setDigit digitAt
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 by omega) with rfl | rfl | rfl | rfl <;>
    (simp only [pow25]; omega)

private theorem digitAt_setDigit_self' {t h d : ℕ} (ht : t < 390625) (hh : h < 4) (hd : d < 25) :
    digitAt (setDigit t h d) h = d := by
  unfold setDigit digitAt
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 by omega) with rfl | rfl | rfl | rfl <;>
    (simp only [pow25]; omega)

private theorem digitAt_setDigit_ne' {t h j d : ℕ} (ht : t < 390625) (hh : h < 4) (hj : j < 4)
    (hne : j ≠ h) (hd : d < 25) :
    digitAt (setDigit t h d) j = digitAt t j := by
  unfold setDigit digitAt
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hne) <;> (simp only [pow25]; omega)

private theorem decOpt_congr (i : Fin 4) {a b : ℕ} {ha : a < 25} {hb : b < 25}
    (h : a = b) : decOpt i a ha = decOpt i b hb := by subst h; rfl

private theorem decodeU_setDigit (t : Fin 390625) (r : Fin 4) (d : ℕ) (hd : d < 25) :
    decodeU ⟨setDigit t.1 r.1 d, setDigit_lt_390625 t.2 r.2 hd⟩ =
      update (decodeU t) r (decOpt r d hd) := by
  funext j
  by_cases hj : j = r
  · subst hj
    simp only [decodeU, update_self]
    have hdig := digitAt_setDigit_self' t.2 j.2 hd
    exact decOpt_congr j hdig
  · simp only [decodeU, update_of_ne hj]
    have hne : j.1 ≠ r.1 := fun e => hj (Fin.ext e)
    have hdig := digitAt_setDigit_ne' t.2 r.2 j.2 hne hd
    exact decOpt_congr j hdig

private theorem decodeU_setDigit_zero (t : Fin 390625) (r : Fin 4) :
    decodeU ⟨setDigit t.1 r.1 0, setDigit_lt_390625 t.2 r.2 (by decide)⟩ =
      update (decodeU t) r none := by
  rw [decodeU_setDigit t r 0 (by decide)]
  congr 1

private theorem decodeU_setDigit_ns (t : Fin 390625) (r : Fin 4) (m : Fin 16) :
    decodeU ⟨setDigit t.1 r.1 (m.1 + 1), setDigit_lt_390625 t.2 r.2 (by omega)⟩ =
      update (decodeU t) r (some (false, m)) := by
  rw [decodeU_setDigit t r (m.1 + 1) (by omega)]
  congr 1
  rw [decOpt_eq_some_iff]
  unfold decDigit
  have hb0 : (m.1 + 1 == 0) = false := beq_eq_false_iff_ne.2 (by omega)
  have hle : m.1 + 1 ≤ 16 := by omega
  simp [hb0, hle]

private theorem decodeU_valid (t : Fin 390625) :
    ∀ i m, decodeU t i = some (true, m) → btF m i = 1 := by
  intro i m hm
  rw [decodeU_eq_some_iff] at hm
  unfold decDigit at hm
  by_cases h0 : digitAt t.1 i.1 = 0
  · simp [h0] at hm
  · have hb0 : (digitAt t.1 i.1 == 0) = false := beq_eq_false_iff_ne.2 h0
    by_cases h16 : digitAt t.1 i.1 ≤ 16
    · simp [hb0, h16] at hm
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16, Option.some.injEq, Prod.mk.injEq] at hm
      have hd := digitAt_lt_25 t.1 i.1
      have hb := smask_bit_self i.2 (by omega : digitAt t.1 i.1 - 17 < 8)
      rw [hm.2] at hb
      dsimp [btF]
      rwa [← Nat.and_one_is_mod]

private theorem base17_inj {a b c e a' b' c' e' : ℕ}
    (ha : a < 17) (hb : b < 17) (hc : c < 17) (he : e < 17)
    (ha' : a' < 17) (hb' : b' < 17) (hc' : c' < 17) (he' : e' < 17)
    (h : a + 17 * (b + 17 * (c + 17 * e)) = a' + 17 * (b' + 17 * (c' + 17 * e'))) :
    a = a' ∧ b = b' ∧ c = c' ∧ e = e' := by omega

private theorem slot_range {k d : ℕ} (hk : k < 4) (hd : d < 25) :
    1 ≤ (if d ≥ 17 then smask k (d - 17) + 1 else 17) ∧
      (if d ≥ 17 then smask k (d - 17) + 1 else 17) ≤ 17 := by
  by_cases h : d ≥ 17
  · have h16 := smask_lt_16 hk (show d - 17 < 8 by omega)
    rw [if_pos h]; omega
  · rw [if_neg h]; omega

private theorem c4F_eq_count (P : Fin 4 → Prop) (s0 s1 s2 s3 v : ℕ)
    (h0 : P 0 ↔ s0 = v) (h1 : P 1 ↔ s1 = v) (h2 : P 2 ↔ s2 = v) (h3 : P 3 ↔ s3 = v) :
    c4F P = [s0, s1, s2, s3].count v := by
  unfold c4F
  rw [Finset.card_filter, Fin.sum_univ_four]
  simp only [List.count_cons, List.count_nil, beq_iff_eq, h0, h1, h2, h3]
  split_ifs <;> rfl

private theorem c4F_eq_bool (P : Fin 4 → Prop) (b0 b1 b2 b3 : Bool)
    (h0 : P 0 ↔ b0 = true) (h1 : P 1 ↔ b1 = true) (h2 : P 2 ↔ b2 = true) (h3 : P 3 ↔ b3 = true) :
    c4F P = (if b0 = true then 1 else 0) + (if b1 = true then 1 else 0) +
      (if b2 = true then 1 else 0) + (if b3 = true then 1 else 0) := by
  unfold c4F
  rw [Finset.card_filter, Fin.sum_univ_four]
  simp only [h0, h1, h2, h3]

theorem Xf_group_eq (X : U4 → ℕ)
    (hgrp : ∀ u v, (∀ i m, u i = some (true, m) → btF m i = 1) →
      (∀ i m, v i = some (true, m) → btF m i = 1) →
      (∀ i m, u i = some (false, m) ↔ v i = some (false, m)) →
      (∀ m, c4F (fun i => u i = some (true, m)) = c4F (fun i => v i = some (true, m))) → X u = X v)
    {t₁ t₂ : Fin 390625} (hg : groupCode t₁.1 = groupCode t₂.1) :
    X (decodeU t₁) = X (decodeU t₂) := by
  unfold groupCode at hg
  dsimp only at hg
  let d₁ := fun k => digitAt t₁.1 k
  let d₂ := fun k => digitAt t₂.1 k
  let ns₁ := fun k => if (1 ≤ d₁ k && d₁ k ≤ 16) = true then d₁ k else 0
  let ns₂ := fun k => if (1 ≤ d₂ k && d₂ k ≤ 16) = true then d₂ k else 0
  let s₁ := fun k => if d₁ k ≥ 17 then smask k (d₁ k - 17) + 1 else 17
  let s₂ := fun k => if d₂ k ≥ 17 then smask k (d₂ k - 17) + 1 else 17
  have hg' : ns₁ 0 + 17 * (ns₁ 1 + 17 * (ns₁ 2 + 17 * ns₁ 3)) + 83521 *
      (let (a, b, c, d) := sort4 (s₁ 0) (s₁ 1) (s₁ 2) (s₁ 3)
       (if a == 17 then 0 else a) + 17 * ((if b == 17 then 0 else b) +
         17 * ((if c == 17 then 0 else c) + 17 * (if d == 17 then 0 else d)))) =
      ns₂ 0 + 17 * (ns₂ 1 + 17 * (ns₂ 2 + 17 * ns₂ 3)) + 83521 *
      (let (a, b, c, d) := sort4 (s₂ 0) (s₂ 1) (s₂ 2) (s₂ 3)
       (if a == 17 then 0 else a) + 17 * ((if b == 17 then 0 else b) +
         17 * ((if c == 17 then 0 else c) + 17 * (if d == 17 then 0 else d)))) := hg
  have hns_lt : ∀ k, ns₁ k < 17 ∧ ns₂ k < 17 := fun k => by
    constructor <;> dsimp [ns₁, ns₂] <;> split_ifs with h <;>
      (try simp only [Bool.and_eq_true, decide_eq_true_eq] at h) <;> omega
  have hnsCode_lt : ns₁ 0 + 17 * (ns₁ 1 + 17 * (ns₁ 2 + 17 * ns₁ 3)) < 83521 ∧
      ns₂ 0 + 17 * (ns₂ 1 + 17 * (ns₂ 2 + 17 * ns₂ 3)) < 83521 := by
    have h0 := hns_lt 0; have h1 := hns_lt 1; have h2 := hns_lt 2; have h3 := hns_lt 3
    omega
  have hns_eq_all : ns₁ 0 + 17 * (ns₁ 1 + 17 * (ns₁ 2 + 17 * ns₁ 3)) =
      ns₂ 0 + 17 * (ns₂ 1 + 17 * (ns₂ 2 + 17 * ns₂ 3)) := by omega
  have hns_q := base17_inj (hns_lt 0).1 (hns_lt 1).1 (hns_lt 2).1 (hns_lt 3).1
    (hns_lt 0).2 (hns_lt 1).2 (hns_lt 2).2 (hns_lt 3).2 hns_eq_all
  have hns_i : ∀ i : Fin 4, ns₁ i.1 = ns₂ i.1 := by
    intro i; fin_cases i
    · exact hns_q.1
    · exact hns_q.2.1
    · exact hns_q.2.2.1
    · exact hns_q.2.2.2
  have hs_range : ∀ k < 4, (1 ≤ s₁ k ∧ s₁ k ≤ 17) ∧ (1 ≤ s₂ k ∧ s₂ k ≤ 17) := fun k hk =>
    ⟨slot_range hk (digitAt_lt_25 t₁.1 k), slot_range hk (digitAt_lt_25 t₂.1 k)⟩
  have hss_eq : (let (a, b, c, d) := sort4 (s₁ 0) (s₁ 1) (s₁ 2) (s₁ 3)
      (if a == 17 then 0 else a) + 17 * ((if b == 17 then 0 else b) +
        17 * ((if c == 17 then 0 else c) + 17 * (if d == 17 then 0 else d)))) =
      (let (a, b, c, d) := sort4 (s₂ 0) (s₂ 1) (s₂ 2) (s₂ 3)
      (if a == 17 then 0 else a) + 17 * ((if b == 17 then 0 else b) +
        17 * ((if c == 17 then 0 else c) + 17 * (if d == 17 then 0 else d)))) := by
    omega
  rcases hso1 : sort4 (s₁ 0) (s₁ 1) (s₁ 2) (s₁ 3) with ⟨a1, b1, c1, e1⟩
  rcases hso2 : sort4 (s₂ 0) (s₂ 1) (s₂ 2) (s₂ 3) with ⟨a2, b2, c2, e2⟩
  rw [hso1, hso2] at hss_eq
  dsimp only at hss_eq
  have hp1 := sort4_perm (s₁ 0) (s₁ 1) (s₁ 2) (s₁ 3)
  have hp2 := sort4_perm (s₂ 0) (s₂ 1) (s₂ 2) (s₂ 3)
  rw [hso1] at hp1; rw [hso2] at hp2
  have hbd1 : ∀ x ∈ [a1, b1, c1, e1], 1 ≤ x ∧ x ≤ 17 := fun x hx => by
    have hmem := hp1.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact (hs_range 0 (by decide)).1
    · exact (hs_range 1 (by decide)).1
    · exact (hs_range 2 (by decide)).1
    · exact (hs_range 3 (by decide)).1
  have hbd2 : ∀ x ∈ [a2, b2, c2, e2], 1 ≤ x ∧ x ≤ 17 := fun x hx => by
    have hmem := hp2.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact (hs_range 0 (by decide)).2
    · exact (hs_range 1 (by decide)).2
    · exact (hs_range 2 (by decide)).2
    · exact (hs_range 3 (by decide)).2
  have hpi : ∀ x y, 1 ≤ x → x ≤ 17 → 1 ≤ y → y ≤ 17 →
      (if x == 17 then 0 else x) = (if y == 17 then 0 else y) → x = y := by
    intro x y hx1 hx2 hy1 hy2 h
    by_cases hx17 : x = 17 <;> by_cases hy17 : y = 17 <;> simp [hx17, hy17] at h <;> omega
  have hlt17 : ∀ x, x ≤ 17 → (if x == 17 then 0 else x) < 17 := by
    intro x hx; by_cases hx17 : x = 17 <;> simp [hx17] <;> omega
  have ha1 := hbd1 a1 (by simp); have hb1 := hbd1 b1 (by simp)
  have hc1 := hbd1 c1 (by simp); have he1 := hbd1 e1 (by simp)
  have ha2 := hbd2 a2 (by simp); have hb2 := hbd2 b2 (by simp)
  have hc2 := hbd2 c2 (by simp); have he2 := hbd2 e2 (by simp)
  have hq : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ e1 = e2 := by
    obtain ⟨hA, hB, hC, hE⟩ := base17_inj (hlt17 a1 ha1.2) (hlt17 b1 hb1.2) (hlt17 c1 hc1.2)
      (hlt17 e1 he1.2) (hlt17 a2 ha2.2) (hlt17 b2 hb2.2) (hlt17 c2 hc2.2) (hlt17 e2 he2.2) hss_eq
    exact ⟨hpi a1 a2 ha1.1 ha1.2 ha2.1 ha2.2 hA, hpi b1 b2 hb1.1 hb1.2 hb2.1 hb2.2 hB,
      hpi c1 c2 hc1.1 hc1.2 hc2.1 hc2.2 hC, hpi e1 e2 he1.1 he1.2 he2.1 he2.2 hE⟩
  rcases hq with ⟨rfl, rfl, rfl, rfl⟩
  have hperm_s : [s₁ 0, s₁ 1, s₁ 2, s₁ 3].Perm [s₂ 0, s₂ 1, s₂ 2, s₂ 3] :=
    hp1.symm.trans hp2
  apply hgrp _ _ (decodeU_valid t₁) (decodeU_valid t₂)
  · intro i m
    rw [decodeU_eq_some_iff, decodeU_eq_some_iff]
    have hi := hns_i i
    dsimp only [ns₁, ns₂, d₁, d₂] at hi
    unfold decDigit
    have hm := m.2
    constructor <;> intro h
    · by_cases h0 : digitAt t₁.1 i.1 = 0
      · simp [h0] at h
      · have hb0 : (digitAt t₁.1 i.1 == 0) = false := beq_eq_false_iff_ne.2 h0
        by_cases h16 : digitAt t₁.1 i.1 ≤ 16
        · simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16, Option.some.injEq, Prod.mk.injEq] at h
          have h1 : (1 ≤ digitAt t₁.1 i.1 && digitAt t₁.1 i.1 ≤ 16) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          rw [if_pos h1] at hi
          by_cases h2 : (1 ≤ digitAt t₂.1 i.1 && digitAt t₂.1 i.1 ≤ 16) = true
          · rw [if_pos h2] at hi
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            have hb2 : (digitAt t₂.1 i.1 == 0) = false := beq_eq_false_iff_ne.2 (by omega)
            rw [← hi]
            simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16]
            rw [h.2]
          · rw [if_neg h2] at hi; omega
        · simp [hb0, h16] at h
    · by_cases h0 : digitAt t₂.1 i.1 = 0
      · simp [h0] at h
      · have hb0 : (digitAt t₂.1 i.1 == 0) = false := beq_eq_false_iff_ne.2 h0
        by_cases h16 : digitAt t₂.1 i.1 ≤ 16
        · simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16, Option.some.injEq, Prod.mk.injEq] at h
          have h2 : (1 ≤ digitAt t₂.1 i.1 && digitAt t₂.1 i.1 ≤ 16) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          rw [if_pos h2] at hi
          by_cases h1 : (1 ≤ digitAt t₁.1 i.1 && digitAt t₁.1 i.1 ≤ 16) = true
          · rw [if_pos h1] at hi
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            have hb1 : (digitAt t₁.1 i.1 == 0) = false := beq_eq_false_iff_ne.2 (by omega)
            rw [hi]
            simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16]
            rw [h.2]
          · rw [if_neg h1] at hi; omega
        · simp [hb0, h16] at h
  · intro m
    have hcount_eq : ∀ (t : Fin 390625),
        c4F (fun i => decodeU t i = some (true, m)) =
        [if digitAt t.1 0 ≥ 17 then smask 0 (digitAt t.1 0 - 17) + 1 else 17,
         if digitAt t.1 1 ≥ 17 then smask 1 (digitAt t.1 1 - 17) + 1 else 17,
         if digitAt t.1 2 ≥ 17 then smask 2 (digitAt t.1 2 - 17) + 1 else 17,
         if digitAt t.1 3 ≥ 17 then smask 3 (digitAt t.1 3 - 17) + 1 else 17].count (m.1 + 1) := by
      intro t
      have hiff : ∀ i : Fin 4, decodeU t i = some (true, m) ↔
          (if digitAt t.1 i.1 ≥ 17 then smask i.1 (digitAt t.1 i.1 - 17) + 1 else 17) = m.1 + 1 := by
        intro i
        rw [decodeU_eq_some_iff]
        have hm := m.2
        unfold decDigit
        by_cases h0 : digitAt t.1 i.1 = 0
        · simp [h0]; omega
        · have hb0 : (digitAt t.1 i.1 == 0) = false := beq_eq_false_iff_ne.2 h0
          by_cases h16 : digitAt t.1 i.1 ≤ 16
          · have hng : ¬ (digitAt t.1 i.1 ≥ 17) := by omega
            simp [hb0, h16, hng]; omega
          · have hg17 : digitAt t.1 i.1 ≥ 17 := by omega
            simp only [hb0, Bool.false_eq_true, ↓reduceIte, h16, hg17, Option.some.injEq,
              Prod.mk.injEq, true_and]
            omega
      exact c4F_eq_count _ _ _ _ _ _ (hiff 0) (hiff 1) (hiff 2) (hiff 3)
    rw [hcount_eq t₁, hcount_eq t₂]
    exact hperm_s.count_eq _

private def useB (r : ℕ) (o : Option (Bool × ℕ)) : Bool :=
  match o with
  | none => false
  | some (false, _) => true
  | some (true, m) => ((m >>> r) &&& 1) == 1

private def useF (r acc : ℕ) (o : Option (Bool × ℕ)) : ℕ :=
  match o with
  | none => acc
  | some (false, _) => acc + 1
  | some (true, m) => if ((m >>> r) &&& 1) == 1 then acc + 1 else acc

private theorem useF_eq (r acc : ℕ) (o : Option (Bool × ℕ)) :
    useF r acc o = acc + (if useB r o = true then 1 else 0) := by
  rcases o with _ | ⟨_ | _, m⟩
  · rfl
  · rfl
  · by_cases h : (((m >>> r) &&& 1) == 1) = true <;> simp only [useF, useB, h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem decOpt_any (i r : Fin 4) (d : ℕ) (hd : d < 25) :
    ((decOpt i d hd).any fun p => !p.1 || btF p.2 r == 1) = useB r.1 (decDigit i.1 d) := by
  cases h : decOpt i d hd with
  | none =>
    have h0 := (decOpt_eq_none_iff i d hd).1 h
    subst h0; rfl
  | some p =>
    rcases p with ⟨b, m⟩
    rw [(decOpt_eq_some_iff i d hd b m).1 h]
    cases b
    · rfl
    · simp only [Option.any_some, Bool.not_true, Bool.false_or, btF, useB, Nat.and_one_is_mod]

private theorem budgetAt_eq_c4 (t : Fin 390625) (r : Fin 4) :
    budgetAt t.1 r.1 =
      (if r = 3 then 4 else 3) -
        c4F (fun j => (decodeU t j).any fun p => !p.1 || btF p.2 r == 1) := by
  have hmin : minReq r.1 = if r = 3 then 4 else 3 := by fin_cases r <;> decide
  have hpred : ∀ j : Fin 4, (((decodeU t j).any fun p => !p.1 || btF p.2 r == 1) = true) ↔
      useB r.1 (decDigit j.1 (digitAt t.1 j.1)) = true := fun j =>
    Iff.of_eq (congrArg (· = true) (decOpt_any j r (digitAt t.1 j.1) (digitAt_lt_25 t.1 j.1)))
  rw [c4F_eq_bool _ _ _ _ _ (hpred 0) (hpred 1) (hpred 2) (hpred 3), ← hmin]
  change minReq r.1 - useF r.1 (useF r.1 (useF r.1 (useF r.1 0 (decDigit 0 (digitAt t.1 0)))
    (decDigit 1 (digitAt t.1 1))) (decDigit 2 (digitAt t.1 2))) (decDigit 3 (digitAt t.1 3)) = _
  rw [useF_eq, useF_eq, useF_eq, useF_eq, Nat.zero_add]
  rfl

theorem Xf_h6 (X : U4 → ℕ)
    (hsupp : ∀ u, (∃ i m, u i = some (true, m) ∧ btF m i = 0) → X u = 0)
    (ht0 : ∀ u (r : Fin 4), u r = none →
      let b := (if r = 3 then 4 else 3) - c4F fun j => (u j).any fun p => !p.1 || btF p.2 r == 1
      0 < b → b * X u ≤ ∑ w : U4, ((if ∃ m, w r = some (true, m) ∧ update w r none = u then 1 else 0) +
        c4F fun i => i ≠ r ∧ (w i).isSome ∧ ∃ q m, w r = some (q, m) ∧ update (update w r none) i (some (false, m)) = u) * X w)
    (ht1 : ∀ u (r p : Fin 4) (m : Fin 16), u r = none → p ≠ r → u p = some (false, m) → btF m r = 1 →
      X u ≤ ∑ w : U4, (if (w p).isSome ∧ ∃ m', w r = some (true, m') ∧ update (update w r none) p (some (false, m')) = u then 1 else 0) * X w) :
    ∀ tr ∈ flagCTransfers,
      (tr.budget : ℤ) * (X (decodeU tr.parent) : ℤ) ≤
        ∑ w : Fin 390625, (tr.invBound w : ℤ) * (X (decodeU w) : ℤ) := by
  intro tr htr
  simp only [flagCTransfers, List.mem_map, List.mem_attach, true_and, Subtype.exists] at htr
  obtain ⟨⟨t, h0, i1, pr⟩, htr_mem, rfl⟩ := htr
  obtain ⟨ht, hh0, hi1, _, hdig0, hbd0, hbd_nz⟩ := validTransfers_spec (t, h0, i1, pr) htr_mem
  dsimp only at ht hh0 hi1 hdig0 hbd0 hbd_nz ⊢
  let tf : Fin 390625 := ⟨t, ht⟩
  let rf : Fin 4 := ⟨h0, hh0⟩
  have hur : decodeU tf rf = none := (decodeU_eq_none_iff tf rf).2 hdig0
  by_cases hi0 : i1 = 0
  · subst hi0
    simp only [beq_self_eq_true, ↓reduceIte]
    have hb_eq : budgetAt t h0 =
        (if rf = 3 then 4 else 3) - c4F fun j => (decodeU tf j).any fun p => !p.1 || btF p.2 rf == 1 :=
      budgetAt_eq_c4 tf rf
    have hb_pos : 0 < (if rf = 3 then 4 else 3) -
        c4F fun j => (decodeU tf j).any fun p => !p.1 || btF p.2 rf == 1 := by
      rw [← hb_eq]; exact hbd0 rfl
    have hnat := ht0 (decodeU tf) rf hur hb_pos
    rw [← hb_eq] at hnat
    rw [sum_U_eq_sum_fin _ (fun u hu => by rw [hsupp u hu, Nat.mul_zero])] at hnat
    have hcoeff : ∀ w : Fin 390625,
        ((if ∃ m, decodeU w rf = some (true, m) ∧ update (decodeU w) rf none = decodeU tf then 1 else 0) +
          c4F fun i => i ≠ rf ∧ (decodeU w i).isSome ∧ ∃ q m, decodeU w rf = some (q, m) ∧
            update (update (decodeU w) rf none) i (some (false, m)) = decodeU tf) =
        flagCInvBound t h0 0 w.1 := by
      intro w
      unfold flagCInvBound
      simp only [beq_self_eq_true, ↓reduceIte]
      congr 1
      · cases hdec : decDigit h0 (digitAt w.1 h0) with
        | none =>
          have hno : ¬ ∃ m, decodeU w rf = some (true, m) ∧ update (decodeU w) rf none = decodeU tf := by
            rintro ⟨m, hm, _⟩; rw [decodeU_eq_some_iff, hdec] at hm; cases hm
          simp [hno]
        | some qm =>
          rcases qm with ⟨q, m⟩
          cases q with
          | false =>
            have hno : ¬ ∃ m', decodeU w rf = some (true, m') ∧ update (decodeU w) rf none = decodeU tf := by
              rintro ⟨m', hm', _⟩; rw [decodeU_eq_some_iff, hdec] at hm'; simp at hm'
            simp [hno]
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
                congr 1; exact Fin.ext heq
            simp only [beq_iff_eq, hiff]
      · have hfilt_i : ∀ i : Fin 4,
            (i ≠ rf ∧ (decodeU w i).isSome ∧ ∃ q m, decodeU w rf = some (q, m) ∧
              update (update (decodeU w) rf none) i (some (false, m)) = decodeU tf) ↔
            ((!(i.1 == h0) && digitAt w.1 i.1 != 0 &&
              match decDigit h0 (digitAt w.1 h0) with
              | some (_, m) => setDigit (setDigit w.1 h0 0) i.1 (m + 1) == t
              | none => false) = true) := by
          intro i
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, ne_eq]
          have hne_iff : ¬i = rf ↔ ¬i.1 = h0 := ⟨fun h e => h (Fin.ext e), fun h e => h (congrArg Fin.val e)⟩
          rw [hne_iff, decodeU_isSome_iff]
          cases hdec : decDigit h0 (digitAt w.1 h0) with
          | none =>
            simp only [Bool.false_eq_true, and_false, iff_false, not_and, not_exists]
            intro _ _ q m hm _; rw [decodeU_eq_some_iff, hdec] at hm; cases hm
          | some qm =>
            rcases qm with ⟨q, m⟩
            have hm16 : m < 16 := decDigit_snd_lt_16 hh0 (digitAt_lt_25 w.1 h0) hdec
            simp only [beq_iff_eq]
            constructor
            · rintro ⟨hne, hdig, q', m', hm', hupd⟩
              rw [decodeU_eq_some_iff, hdec] at hm'
              simp only [Option.some.injEq, Prod.mk.injEq] at hm'
              rcases hm' with ⟨rfl, hm_eq⟩
              have hm_fin : m' = ⟨m, hm16⟩ := Fin.ext hm_eq.symm
              subst hm_fin
              rw [← decodeU_setDigit_zero w rf, ← decodeU_setDigit_ns _ i ⟨m, hm16⟩] at hupd
              exact ⟨⟨hne, hdig⟩, congrArg Fin.val (decodeU_inj hupd)⟩
            · rintro ⟨⟨hne, hdig⟩, hset⟩
              refine ⟨hne, hdig, q, ⟨m, hm16⟩, (decodeU_eq_some_iff w rf q ⟨m, hm16⟩).2 hdec, ?_⟩
              rw [← decodeU_setDigit_zero w rf, ← decodeU_setDigit_ns _ i ⟨m, hm16⟩]
              congr 1; exact Fin.ext hset
        unfold c4F
        rw [Finset.card_filter, Fin.sum_univ_four]
        have len4 (p : ℕ → Bool) :
            ([0, 1, 2, 3].filter p).length =
              (if p 0 then 1 else 0) + (if p 1 then 1 else 0) +
              (if p 2 then 1 else 0) + (if p 3 then 1 else 0) := by
          simp only [List.filter_cons, List.filter_nil]
          cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> rfl
        rw [len4]
        simp only [hfilt_i, Nat.add_assoc]
        rfl
    have hnat' : budgetAt t h0 * X (decodeU tf) ≤
        ∑ w : Fin 390625, flagCInvBound t h0 0 w.1 * X (decodeU w) := by
      simpa only [hcoeff] using hnat
    have hz := Int.ofNat_le.2 hnat'
    push_cast at hz ⊢
    exact hz
  · have hb_i1 : (i1 == 0) = false := beq_eq_false_iff_ne.2 hi0
    simp only [hb_i1, Bool.false_eq_true, ↓reduceIte]
    have hspec := hbd_nz hi0
    obtain ⟨hne_ip, m, hdec_ip, hbit_m⟩ := hspec
    have hip_lt : i1 - 1 < 4 := by omega
    let pf : Fin 4 := ⟨i1 - 1, hip_lt⟩
    have hpf_ne : pf ≠ rf := fun e => hne_ip (congrArg Fin.val e)
    have hm16 : m < 16 := decDigit_snd_lt_16 hip_lt (digitAt_lt_25 t (i1 - 1)) hdec_ip
    let mf : Fin 16 := ⟨m, hm16⟩
    have hup : decodeU tf pf = some (false, mf) := (decodeU_eq_some_iff tf pf false mf).2 hdec_ip
    have hbt : btF mf rf = 1 := by dsimp [btF, mf, rf]; rw [← Nat.and_one_is_mod]; exact hbit_m
    have hnat := ht1 (decodeU tf) rf pf mf hur hpf_ne hup hbt
    rw [sum_U_eq_sum_fin _ (fun u hu => by rw [hsupp u hu, Nat.mul_zero])] at hnat
    have hcoeff : ∀ w : Fin 390625,
        (if (decodeU w pf).isSome ∧ ∃ m', decodeU w rf = some (true, m') ∧
            update (update (decodeU w) rf none) pf (some (false, m')) = decodeU tf then 1 else 0) =
        flagCInvBound t h0 i1 w.1 := by
      intro w
      unfold flagCInvBound
      simp only [hb_i1, Bool.false_eq_true, ↓reduceIte]
      have hne_b : (!(i1 - 1 == h0)) = true := by simp [hne_ip]
      cases hdec : decDigit h0 (digitAt w.1 h0) with
      | none =>
        have hno : ¬ ((decodeU w pf).isSome ∧ ∃ m', decodeU w rf = some (true, m') ∧
            update (update (decodeU w) rf none) pf (some (false, m')) = decodeU tf) := by
          rintro ⟨_, m', hm', _⟩; rw [decodeU_eq_some_iff, hdec] at hm'; cases hm'
        simp [hno]
      | some qm =>
        rcases qm with ⟨q, m'⟩
        cases q with
        | false =>
          have hno : ¬ ((decodeU w pf).isSome ∧ ∃ m'', decodeU w rf = some (true, m'') ∧
              update (update (decodeU w) rf none) pf (some (false, m'')) = decodeU tf) := by
            rintro ⟨_, m'', hm'', _⟩; rw [decodeU_eq_some_iff, hdec] at hm''; simp at hm''
          simp [hno]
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
              rw [decodeU_eq_some_iff, hdec] at hm''
              simp only [Option.some.injEq, Prod.mk.injEq] at hm''
              have hm_fin : m'' = ⟨m', hm'16⟩ := Fin.ext hm''.2.symm
              subst hm_fin
              rw [← decodeU_setDigit_zero w rf, ← decodeU_setDigit_ns _ pf ⟨m', hm'16⟩] at hupd
              exact ⟨hdig, congrArg Fin.val (decodeU_inj hupd)⟩
            · rintro ⟨hdig, hset⟩
              refine ⟨hdig, ⟨m', hm'16⟩, (decodeU_eq_some_iff w rf true ⟨m', hm'16⟩).2 hdec, ?_⟩
              rw [← decodeU_setDigit_zero w rf, ← decodeU_setDigit_ns _ pf ⟨m', hm'16⟩]
              congr 1; exact Fin.ext hset
          simp only [hiff]
    have hnat' : 1 * X (decodeU tf) ≤
        ∑ w : Fin 390625, flagCInvBound t h0 i1 w.1 * X (decodeU w) := by
      simpa only [Nat.one_mul, hcoeff] using hnat
    have hz := Int.ofNat_le.2 hnat'
    push_cast at hz ⊢
    exact hz

private theorem hasEdgeC_iff_eCF (a b : Fin 4) : hasEdgeC a.1 b.1 = true ↔ eCF a b := by
  unfold eCF; fin_cases a <;> fin_cases b <;> decide

private theorem list_map_fin_val_inj : Function.Injective (List.map (Fin.val : Fin 4 → ℕ)) :=
  List.map_injective_iff.2 Fin.val_injective

private theorem map_pmap_val : ∀ (s : List ℕ) (h : ∀ x ∈ s, x < 4), (s.pmap Fin.mk h).map Fin.val = s
  | [], _ => rfl
  | a :: s, h => congrArg (a :: ·) (map_pmap_val s fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem isChain_map_fin_iff (P : Fin 4 → Fin 4 → Prop) :
    ∀ l : List (Fin 4),
      l.IsChain P ↔ (l.map Fin.val).IsChain (fun a b => ∃ ha hb, P ⟨a, ha⟩ ⟨b, hb⟩)
  | [] => by simp
  | [x] => by simp
  | x :: y :: t => by
    simp only [List.map_cons, List.isChain_cons_cons]
    rw [isChain_map_fin_iff P (y :: t)]
    simp [Fin.ext_iff]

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
    change (endAt t.1 i.1 != 0) = (decodeU t i).isSome
    unfold endAt
    cases h : decodeU t i with
    | none => rw [(decodeU_eq_none_iff t i).1 h]; rfl
    | some p =>
      rcases p with ⟨b, m⟩
      rw [(decodeU_eq_some_iff t i b m).1 h]; simp
  have hcheck_step : ∀ (a b : Fin 4),
      (if eAt a.1 != 0 then (((eAt a.1 - 1) >>> b.1) &&& 1) == 0 else hasEdgeC a.1 b.1) = true ↔
      (match u a with | some (_, m) => btF m b = 0 | none => eCF a b) := by
    intro a b
    rw [heAt_eq a]
    change _ ↔ (match decodeU t a with | some (_, m) => btF m b = 0 | none => eCF a b)
    unfold endAt
    cases h : decodeU t a with
    | none => rw [(decodeU_eq_none_iff t a).1 h]; exact hasEdgeC_iff_eCF a b
    | some p =>
      rcases p with ⟨q, m⟩
      rw [(decodeU_eq_some_iff t a q m).1 h]
      have h1 : (m.1 + 1 != 0) = true := by simp
      dsimp only
      rw [if_pos h1, Nat.add_sub_cancel, beq_iff_eq, Nat.and_one_is_mod]
      rfl
  have hvalid_iff : ∀ l : List (Fin 4), l.Nodup → l ≠ [] →
      (l ∈ W ↔ seqValid eAt (l.map Fin.val) = true) := by
    intro l hnd hne
    unfold seqValid
    dsimp only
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
        · exact (hmem_i 0).1 (h0.resolve_left fun hf => Bool.noConfusion (hf.symm.trans hnz))
        · exact (hmem_i 1).1 (h1.resolve_left fun hf => Bool.noConfusion (hf.symm.trans hnz))
        · exact (hmem_i 2).1 (h2.resolve_left fun hf => Bool.noConfusion (hf.symm.trans hnz))
        · exact (hmem_i 3).1 (h3.resolve_left fun hf => Bool.noConfusion (hf.symm.trans hnz))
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
          simp only [List.map_cons, List.isChain_cons_cons, seqValid.checkPairs]
          rw [← hcheck_step a b, ih]
          cases (if eAt a.1 != 0 then (((eAt a.1 - 1) >>> b.1) &&& 1) == 0 else hasEdgeC a.1 b.1) <;>
            simp
    exact ⟨fun h => Bool.and_eq_true_iff.2 ⟨hcov.2 h.2.2.1, (hch l).1 h.2.2.2⟩,
      fun h => ⟨hnd, hne, hcov.1 (Bool.and_eq_true_iff.1 h).1, (hch l).2 (Bool.and_eq_true_iff.1 h).2⟩⟩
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
    rw [List.getLastD_eq_getLast?, hm]; rfl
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
      have hmap : l.map Fin.val = s := map_pmap_val s hs_lt
      have hl_nd : l.Nodup := List.Nodup.of_map Fin.val (hmap ▸ hs_nd)
      have hl_ne : l ≠ [] := fun e => hs_ne (by rw [← hmap, e]; rfl)
      have hlW : l ∈ W := (hvalid_iff l hl_nd hl_ne).2 (hmap ▸ hval)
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
      have hmap : l.map Fin.val = s := map_pmap_val s hs_lt
      have hl_nd : l.Nodup := List.Nodup.of_map Fin.val (hmap ▸ hs_nd)
      have hl_ne : l ≠ [] := fun e => hs_ne (by rw [← hmap, e]; rfl)
      have hlW : l ∈ W := (hvalid_iff l hl_nd hl_ne).2 (hmap ▸ hval)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2 hl_ne)
      have hb3 : b ≠ 3 := by
        intro e; subst e; have := hlastD hb; rw [hmap] at this; omega
      have hub : u b = none := by
        have hnz : (u b).isSome = false := by rw [← heAt_nz b, ← hlastD hb, hmap]; exact hlast_z
        cases h : u b with | none => rfl | some _ => rw [h] at hnz; cases hnz
      have hlen_l : 2 ≤ l.length := by simpa [← hmap] using hlen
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
          have : ∀ l : List ℕ, (∀ x ∈ l, x < 4) → l.getLastD 0 < 4 := by
            intro l; induction l with
            | nil => intro _; decide
            | cons a as ihl =>
              cases as with
              | nil => intro h; exact h a (by simp)
              | cons b bs => intro h; exact ihl (fun x hx => h x (by simp [hx]))
          exact this s hs4
        unfold P_pos P_neg seqStep
        dsimp only
        cases hval : seqValid eAt s
        · simp
        · cases hocc : (eAt (s.getLastD 0) != 0)
          · simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_sub]
            by_cases hlen : 2 ≤ s.length
            · have hlenT : decide (s.length ≥ 2) = true := decide_eq_true hlen
              simp only [hlen, hlenT, ↓reduceIte, Bool.true_and]
              rcases (show s.getLastD 0 = 0 ∨ s.getLastD 0 = 1 ∨ s.getLastD 0 = 2 ∨ s.getLastD 0 = 3 by omega)
                with h | h | h | h <;> rw [h] <;> decide
            · have hlenF : decide (s.length ≥ 2) = false := decide_eq_false hlen
              simp [hlen]
          · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Nat.cast_zero, sub_zero]
            rcases (show s.headD 0 = 0 ∨ s.headD 0 = 1 ∨ s.headD 0 = 2 ∨ s.headD 0 = 3 by omega)
              with h | h | h | h <;> rw [h] <;> decide
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : P_pos s <;> cases hn : P_neg s <;>
        simp only [hp, hn, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, Nat.cast_add, Nat.cast_one] at hterm ⊢ <;> omega
  rw [hsum_step allPerms4 (fun s hs => (mem_allPerms4_props hs).2.2)]

end FlagCH2Solution

end OMA.Reid.Four.FlagC

section OMASolution

open Classical Finset Function
open OMA.Reid.M2 OMA.Reid.Four.FlagCKernel OMA.Reid.Four.FlagC

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H1_R1.H2 := by
  intro X hsupp h0 hgrp ht0 ht1
  let Xf : Fin 390625 → ℕ := fun t => X (decodeU t)
  let Im := Finset.univ.image (fun u : Fin 390625 => groupCode u.1)
  have hempty_mem : (0 : ℕ) ∈ Im :=
    Finset.mem_image.2 ⟨0, Finset.mem_univ _, by decide⟩
  let Xgrp : Im → ℕ := fun g =>
    if h : ∃ u : Fin 390625, groupCode u.1 = g.1 then Xf (Classical.choose h) else 0
  have hX_grp : ∀ u : Fin 390625,
      Xf u = Xgrp ⟨groupCode u.1, Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩⟩ := by
    intro u
    dsimp only [Xgrp]
    have hex : ∃ v : Fin 390625, groupCode v.1 = groupCode u.1 := ⟨u, rfl⟩
    rw [dif_pos hex]
    exact Xf_group_eq X (fun u v hu hv hn hs => hgrp u v hu hv hn (fun m => by
      convert hs m using 1 <;> (unfold c4F; congr 1; ext i; simp))) (Classical.choose_spec hex).symm
  have hX_empty : 0 < Xgrp ⟨0, hempty_mem⟩ := by
    have h0g : groupCode (0 : Fin 390625).1 = 0 := by decide
    have hge := hX_grp 0
    have hsub : (⟨groupCode (0 : Fin 390625).1, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩ : Im) =
        ⟨0, hempty_mem⟩ := Subtype.ext h0g
    rw [hsub] at hge
    rw [← hge]
    dsimp only [Xf]
    rw [decodeU_zero]
    exact h0
  let Wsum : ℤ := ∑ u : Fin 4 → Option (Bool × Fin 16), (X u : ℤ) * (
    let W : Set (List (Fin 4)) := {l | l.Nodup ∧ l ≠ [] ∧ (∀ i, (u i).isSome → i ∈ l) ∧
      l.IsChain fun a b => match u a with | some (_, m) => (m.1 >>> b.1) % 2 = 0 | none => a.1 < 3 ∧ (b = 3 ∨ (a.1 + 1) % 3 = b.1)}
    ({l ∈ W | ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ a ≠ 3 ∧ (u b).isSome}.ncard : ℤ) -
      {l ∈ W | ∃ b, l.getLast? = some b ∧ 2 ≤ l.length ∧ b ≠ 3 ∧ u b = none}.ncard)
  have h5 : (∑ u : Fin 390625, (Xf u : ℤ) * rawBaseScore u) ≤ 36 * Wsum := by
    apply le_of_eq
    dsimp only [Wsum]
    rw [Finset.mul_sum]
    rw [sum_U_eq_sum_fin _ (fun u hu => by rw [hsupp u hu]; simp)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hw := walkScore_eq_rawBaseScore t
    exact (congrArg (fun z : ℤ => (X (decodeU t) : ℤ) * z) hw.symm).trans (mul_left_comm _ 36 _)
  have hWG : 0 < 36 * Wsum :=
    grouped_certificate_sound (36 * Wsum) Xf rawBaseScore flagCTransfers
      (fun u : Fin 390625 => (⟨groupCode u.1, Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩⟩ : Im))
      ⟨0, hempty_mem⟩
      Xgrp hX_grp h5 (Xf_h6 X hsupp
        (fun u r hur hb => by
          have hb' : 0 < (if r = 3 then 4 else 3) - #{j | Option.any (fun p => !p.1 || (fun (m : Fin 16) (i : Fin 4) => m.1 >>> i.1 % 2) p.2 r == 1) (u j) = true} := by
            convert hb using 2; unfold c4F btF; congr 1; ext j; simp
          have h1 := ht0 u r hur hb'
          convert h1 using 1
          · congr 2; unfold c4F btF; congr 1; ext j; simp
          · refine Finset.sum_congr rfl fun w _ => ?_
            congr 2; unfold c4F; congr 1; ext i; simp)
        ht1)
      (fun g : Im => by
        convert flagC_all_groups_nonneg g.1 using 2
        ext u; simp [Subtype.ext_iff])
      (by
        convert flagC_empty_group_pos using 2
        ext u; simp [Subtype.ext_iff])
      hX_empty
  change 0 < Wsum
  omega

end OMASolution
