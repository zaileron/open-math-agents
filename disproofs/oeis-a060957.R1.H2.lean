import OMAReductions.R_oeis_a060957_R1

namespace DeletionExample

abbrev Pt := ℕ × ℕ × ℕ
abbrev V := ℕ →₀ ℕ

noncomputable def vec (p : Pt) : V :=
  Finsupp.single 0 p.1 + Finsupp.single 1 p.2.1 + Finsupp.single 2 p.2.2

@[simp] theorem at0 (p : Pt) : vec p 0 = p.1 := by simp [vec]
@[simp] theorem at1 (p : Pt) : vec p 1 = p.2.1 := by simp [vec]
@[simp] theorem at2 (p : Pt) : vec p 2 = p.2.2 := by simp [vec]
@[simp] theorem atTail (p : Pt) (n : ℕ) : vec p (n+3) = 0 := by
  simp [vec]

theorem vec_inj : Function.Injective vec := by
  intro p q h
  have a := congrArg (fun u : V => u 0) h
  have b := congrArg (fun u : V => u 1) h
  have c := congrArg (fun u : V => u 2) h
  exact Prod.ext (by simpa using a) (Prod.ext (by simpa using b) (by simpa using c))

theorem vec_add (p q : Pt) : vec (p + q) = vec p + vec q := by
  ext k
  rcases k with _ | _ | _ | k <;> simp [Finsupp.add_apply]

@[simp] theorem vec_zero : vec (0 : Pt) = 0 := by simp [vec]

def flat : List Pt :=
  [(1,0,0), (2,0,0), (3,0,0), (4,0,0), (0,1,0), (1,1,0), (2,1,0), (0,2,0), (0,3,0)]
def ones : List Pt :=
  [(0,0,1), (1,0,1), (2,0,1), (3,0,1), (4,0,1), (0,1,1), (1,1,1), (0,2,1), (0,3,1)]
def twos : List Pt :=
  [(0,0,2), (0,1,2), (0,2,2), (0,3,2)]
def rest := flat ++ (ones ++ twos)
def pivot : Pt := (2, 1, 1)
def gens := pivot :: rest

noncomputable def ideal (l : List Pt) : Finset V := (l.map vec).toFinset
def P (I : Finset V) (x : V) := ∃ S ⊆ I, ∑ u ∈ S, u = x

def rep : List Pt → Pt → Prop
  | [], p => p = 0
  | t :: l, p => rep l p ∨ ∃ q, rep l q ∧ p = t + q

theorem ideal_cons (t : Pt) (l : List Pt) :
    ideal (t :: l) = insert (vec t) (ideal l) := by simp [ideal]

theorem bridge {l : List Pt} (hn : l.Nodup) (x : V) :
    P (ideal l) x ↔ ∃ p, rep l p ∧ x = vec p := by
  induction l generalizing x with
  | nil => simp [P, ideal, rep, eq_comm]
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.nodup_cons.mp hn
    have hf : vec t ∉ ideal l := by simpa [ideal, vec_inj.eq_iff] using ht
    unfold P
    rw [ideal_cons, OMA.R_oeis_a060957_R1.subset_sum_insert_iff _ _ _ hf]
    constructor
    · rintro (h | ⟨S, hs, rfl⟩)
      · obtain ⟨p, hp, rfl⟩ := (ih hl _).mp h
        exact ⟨p, Or.inl hp, rfl⟩
      · obtain ⟨p, hp, he⟩ := (ih hl _).mp ⟨S, hs, rfl⟩
        exact ⟨t+p, Or.inr ⟨p, hp, rfl⟩, by rw [he, vec_add]⟩
    · rintro ⟨p, hp | ⟨q, hq, rfl⟩, rfl⟩
      · exact Or.inl ((ih hl _).mpr ⟨p, hp, rfl⟩)
      · obtain ⟨S, hs, he⟩ := (ih hl _).mpr ⟨q, hq, rfl⟩
        exact Or.inr ⟨S, hs, by rw [he, vec_add]⟩

-- The bit at i + 64*j + 4096*k records the triple (i,j,k).
def code (p : Pt) := p.1 + 64*p.2.1 + 4096*p.2.2
theorem code_add (p q : Pt) : code (p+q) = code p + code q := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨d,e,f⟩
  change (a+d) + 64*(b+e) + 4096*(c+f) = _
  unfold code
  dsimp
  omega

def bits : List Pt → ℕ
  | [] => 1
  | t :: l => let b := bits l; b ||| (b <<< code t)

theorem bits_spec (l : List Pt) (n : ℕ) :
    (bits l).testBit n = true ↔ ∃ p, rep l p ∧ code p = n := by
  induction l generalizing n with
  | nil =>
    change (1 : ℕ).testBit n = true ↔ ∃ p : Pt, p = 0 ∧ code p = n
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; exact ⟨0,rfl,rfl⟩
    · rintro ⟨_,rfl,he⟩; exact he.symm
  | cons t l ih =>
    simp only [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨p, hp, he⟩ | ⟨hle, q, hq, he⟩)
      · exact ⟨p, Or.inl hp, he⟩
      · exact ⟨t+q, Or.inr ⟨q,hq,rfl⟩, by rw [code_add, he]; omega⟩
    · rintro ⟨p, hp | ⟨q,hq,rfl⟩, he⟩
      · exact Or.inl ⟨p,hp,he⟩
      · rw [code_add] at he
        exact Or.inr ⟨by omega, q, hq, by omega⟩

theorem rep_bound {l : List Pt} {p : Pt} (h : rep l p) : p ≤ l.sum := by
  induction l generalizing p with
  | nil => obtain rfl := h; rfl
  | cons t l ih =>
    rw [List.sum_cons]
    rcases h with hp | ⟨q,hq,rfl⟩
    · exact (ih hp).trans (le_add_self)
    · exact add_le_add_right (ih hq) _

def Small (p : Pt) := p.1 < 64 ∧ p.2.1 < 64
theorem decode {p q : Pt} (hp : Small p) (hq : Small q) (e : code p = code q) : p = q := by
  rcases hp with ⟨ha,hb⟩
  rcases hq with ⟨hc,hd⟩
  unfold code at e
  apply Prod.ext _ (Prod.ext _ _) <;> omega

def full := bits gens
theorem bounds {p : Pt} (hp : rep gens p) : p ≤ (26,22,18) := by
  exact rep_bound hp

theorem full_spec {p : Pt} (hs : Small p) : full.testBit (code p) = true ↔ rep gens p := by
  rw [full, bits_spec]
  constructor
  · rintro ⟨q,hq,he⟩
    have h := bounds hq
    have h₀ := h.1
    have h₁ : q.2.1 ≤ 22 := h.2.1
    obtain rfl := decode (p := q) (q := p) (by constructor <;> omega) hs he
    exact hq
  · exact fun h => ⟨p,h,rfl⟩

inductive Dir where
  | same | up | down
  deriving DecidableEq

def dir (a b : ℕ) : Dir := if a < b then .up else if b < a then .down else .same

-- Pull a target mask back to the possible origins of a directed step.
def shift (d : Dir) (s m : ℕ) := match d with
  | .same => 0
  | .up => m >>> s
  | .down => m <<< s

def ray (d : Dir) (s m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ray d s m n ||| shift d ((n+1)*s) m

def sweep (d : Dir) (s n m : ℕ) := if d = .same then m else ray d s m n

theorem ray_mem {d : Dir} {s m i j n : ℕ} (hj : j ≤ n) (hpos : 0 < j)
    (h : (shift d (j*s) m).testBit i = true) : (ray d s m n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [ray, Nat.testBit_or, Bool.or_eq_true]
    by_cases he : j = n+1
    · exact Or.inr (he ▸ h)
    · exact Or.inl (ih (by omega))

theorem sweep_mem (a b s base n m : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (h : m.testBit (base+b*s) = true) :
    (sweep (dir a b) s n m).testBit (base+a*s) = true := by
  unfold dir
  split_ifs with hlt hgt
  · simp only [sweep, reduceCtorEq, if_false]
    apply ray_mem (j := b-a) (by omega) (by omega)
    simp only [shift, Nat.testBit_shiftRight]
    rwa [Nat.sub_mul, show b*s - a*s + (base+a*s) = base+b*s by
      have := Nat.mul_le_mul_right s hlt.le; omega]
  · simp only [sweep, reduceCtorEq, if_false]
    apply ray_mem (j := a-b) (by omega) (by omega)
    simp only [shift, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.sub_mul]
    have := Nat.mul_le_mul_right s hgt.le
    exact ⟨by omega, by rwa [show base+a*s-(a*s-b*s) = base+b*s by omega]⟩
  · have : a = b := by omega
    simpa [this, sweep] using h

def orthant (a b c : Dir) :=
  sweep a 1 26 (sweep b 64 22 (sweep c 4096 18 full))

def neighbors (a b c : Dir) :=
  shift a 1 full ||| shift b 64 full ||| shift c 4096 full

-- Each of the 26 strict direction patterns has a neighbor at every
-- reachable origin. The equality checks all origins simultaneously.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cover (a b c : Dir) (hne : ¬ (a = .same ∧ b = .same ∧ c = .same)) :
    (full &&& orthant a b c) ||| neighbors a b c = neighbors a b c := by
  cases a <;> cases b <;> cases c <;> first
    | exact (hne ⟨rfl,rfl,rfl⟩).elim
    | rfl

theorem nodup_gens : gens.Nodup := by decide
theorem realized {p : Pt} (hp : rep gens p) : P (ideal gens) (vec p) :=
  (bridge nodup_gens _).mpr ⟨p,hp,rfl⟩

def Improve (x y : V) :=
  ∃ k : ℕ, (x k < y k ∧ P (ideal gens) (x + Finsupp.single k 1)) ∨
           (y k < x k ∧ P (ideal gens) (x - Finsupp.single k 1))

theorem along (f : ℕ → Pt) (y : V) (k s base i : ℕ)
    (hc : ∀ t, code (f t) = base+t*s)
    (hk : vec (f i) k = i)
    (hs : ∀ t, t ≤ i+1 → Small (f t))
    (hu : ∀ t, vec (f (t+1)) = vec (f t) + Finsupp.single k 1)
    (h : (shift (dir i (y k)) s full).testBit (code (f i)) = true) :
    Improve (vec (f i)) y := by
  rw [hc] at h
  unfold dir at h
  split_ifs at h with hlt hgt
  · refine ⟨k, Or.inl ⟨by rwa [hk], ?_⟩⟩
    rw [← hu]
    apply realized ((full_spec (hs _ (by omega))).mp _)
    simp only [shift, Nat.testBit_shiftRight] at h
    rwa [hc, Nat.add_mul, one_mul, show base+(i*s+s) = s+(base+i*s) by omega]
  · refine ⟨k, Or.inr ⟨by rwa [hk], ?_⟩⟩
    have he := hu (i-1)
    rw [show i-1+1 = i by omega] at he
    rw [he, add_tsub_cancel_right]
    apply realized ((full_spec (hs _ (by omega))).mp _)
    simp only [shift, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have his := Nat.mul_le_mul_right s (show 1 ≤ i by omega)
    simp only [one_mul] at his
    rw [hc, Nat.sub_mul, one_mul, show base+(i*s-s) = base+i*s-s by omega]
    exact h.2
  · simp [shift] at h

theorem dir_same {a b : ℕ} (h : dir a b = .same) : a = b := by
  unfold dir at h
  split_ifs at h
  simp_all
  omega

theorem gen1 (x y : V) (hx : P (ideal gens) x) (hy : P (ideal gens) y) (hne : x ≠ y) :
    Improve x y := by
  obtain ⟨⟨a,b,c⟩,hp,rfl⟩ := (bridge nodup_gens x).mp hx
  obtain ⟨⟨d,e,f⟩,hq,rfl⟩ := (bridge nodup_gens y).mp hy
  obtain ⟨ha,hb,hc⟩ := bounds hp
  obtain ⟨hd,he,hf⟩ := bounds hq
  change a ≤ 26 at ha
  change b ≤ 22 at hb
  change c ≤ 18 at hc
  change d ≤ 26 at hd
  change e ≤ 22 at he
  change f ≤ 18 at hf
  have small_pair (i j k : ℕ) (hi : i < 64) (hj : j < 64) : Small (i,j,k) := ⟨hi,hj⟩
  have h₁ := (full_spec (small_pair a b c (by omega) (by omega))).mpr hp
  have h₂ := (full_spec (small_pair d e f (by omega) (by omega))).mpr hq
  have z := sweep_mem c f 4096 (d+64*e) 18 full hc hf (by
    rw [show d+64*e+f*4096 = code (d,e,f) by unfold code; dsimp; omega]
    exact h₂)
  have v := sweep_mem b e 64 (d+4096*c) 22 _ hb he (by
    convert z using 1
    congr 1
    omega)
  have u := sweep_mem a d 1 (64*b+4096*c) 26 _ ha hd (by
    convert v using 1
    congr 1
    omega)
  have ho : (orthant (dir a d) (dir b e) (dir c f)).testBit (code (a,b,c)) = true := by
    change Nat.testBit _ (a+64*b+4096*c) = true
    rwa [show a+64*b+4096*c = 64*b+4096*c+a*1 by omega]
  have mask := cover (dir a d) (dir b e) (dir c f) (by
    rintro ⟨h0,h1,h2⟩
    exact hne (by rw [dir_same h0, dir_same h1, dir_same h2]))
  have h := congrArg (fun m : ℕ => m.testBit (code (a,b,c))) mask
  simp only [Nat.testBit_or, Nat.testBit_and, ho, h₁, Bool.true_and, Bool.true_or] at h
  have hit := h.symm
  simp only [neighbors, Nat.testBit_or, Bool.or_eq_true] at hit
  rcases hit with (hh | hh) | hh
  · apply along (fun t => (t,b,c)) (vec (d,e,f)) 0 1 (64*b+4096*c) a
    · intro t; unfold code; dsimp; omega
    · simp
    · intro t ht; apply small_pair <;> omega
    · intro t; ext n
      rcases n with _ | _ | _ | n <;> simp [Finsupp.add_apply]
    · simpa using hh
  · apply along (fun t => (a,t,c)) (vec (d,e,f)) 1 64 (a+4096*c) b
    · intro t; unfold code; dsimp; omega
    · simp
    · intro t ht; apply small_pair <;> omega
    · intro t; ext n
      rcases n with _ | _ | _ | n <;> simp [Finsupp.add_apply]
    · simpa using hh
  · apply along (fun t => (a,b,t)) (vec (d,e,f)) 2 4096 (a+64*b) c
    · intro t; unfold code; dsimp; omega
    · simp
    · intro t ht; apply small_pair <;> omega
    · intro t; ext n
      rcases n with _ | _ | _ | n <;> simp [Finsupp.add_apply]
    · simpa using hh

theorem ideal_mem {l : List Pt} {u : V} :
    u ∈ ideal l ↔ ∃ p ∈ l, vec p = u := by simp [ideal]

theorem ideal_closed :
    (0 : V) ∉ ideal gens ∧ ∀ u w, w ∈ ideal gens → u ≤ w → u ≠ 0 → u ∈ ideal gens := by
  have hz : (0 : Pt) ∉ gens := by decide
  have hb : ∀ p ∈ gens, p ≤ ((4,3,2) : Pt) := by decide
  have down : ∀ i : Fin 5, ∀ j : Fin 4, ∀ k : Fin 3, ∀ p ∈ gens,
      ((i.val,j.val,k.val) : Pt) ≤ p → ((i.val,j.val,k.val) : Pt) ≠ 0 →
      (i.val,j.val,k.val) ∈ gens := by decide
  constructor
  · rintro h
    obtain ⟨p,hp,he⟩ := ideal_mem.mp h
    exact hz (vec_inj (he.trans vec_zero.symm) ▸ hp)
  · intro u w hw hle hne
    obtain ⟨p,hp,rfl⟩ := ideal_mem.mp hw
    have h0 : u 0 ≤ p.1 := by simpa using hle 0
    have h1 : u 1 ≤ p.2.1 := by simpa using hle 1
    have h2 : u 2 ≤ p.2.2 := by simpa using hle 2
    have hvec : vec (u 0,u 1,u 2) = u := by
      ext n
      rcases n with _ | _ | _ | n
      · simp
      · simp
      · simp
      · have h := hle (n+3)
        rw [atTail]
        exact (Nat.eq_zero_of_le_zero (by simpa using h)).symm
    obtain ⟨b0,b1,b2⟩ := hb p hp
    change p.1 ≤ 4 at b0
    change p.2.1 ≤ 3 at b1
    change p.2.2 ≤ 2 at b2
    apply ideal_mem.mpr ⟨_,_,hvec⟩
    apply down ⟨_,by omega⟩ ⟨_,by omega⟩ ⟨_,by omega⟩ p hp ⟨h0,h1,h2⟩
    intro he
    exact hne (hvec.symm.trans ((congrArg vec he).trans vec_zero))

theorem erased : (ideal gens).erase (vec pivot) = ideal rest := by
  have h : pivot ∉ rest := by decide
  have h' : vec pivot ∉ ideal rest := by simpa [ideal, vec_inj.eq_iff] using h
  exact (by rw [gens, ideal_cons, Finset.erase_insert h'])

theorem rep_sum (l : List Pt) : rep l l.sum := by
  induction l with
  | nil => rfl
  | cons t l ih => exact Or.inr ⟨_,ih,rfl⟩

theorem witness (l : List Pt) (hn : l.Nodup) (hs : l ⊆ rest) :
    P (ideal rest) (vec l.sum) := by
  obtain ⟨S,hS,he⟩ := (bridge hn _).mpr ⟨_,rep_sum l,rfl⟩
  refine ⟨S,?_,he⟩
  intro u hu
  obtain ⟨p,hp,rfl⟩ := ideal_mem.mp (hS hu)
  exact ideal_mem.mpr ⟨p,hs hp,rfl⟩

def wa : List Pt :=
  [(0,0,1), (0,0,2), (0,1,1), (0,1,2), (0,2,2), (1,0,1), (1,1,1), (2,0,1), (3,0,1)]
def wx : List Pt :=
  [(0,0,1), (0,0,2), (0,1,1), (0,1,2), (0,2,2), (0,3,2), (1,0,1), (2,0,1), (3,0,1), (4,0,1)]

theorem split_rep (l m : List Pt) {p : Pt} (h : rep (l ++ m) p) :
    ∃ a b, rep l a ∧ rep m b ∧ p = a+b := by
  induction l generalizing p with
  | nil => exact ⟨0,p,rfl,h,(zero_add _).symm⟩
  | cons t l ih =>
    rcases h with h | ⟨q,hq,rfl⟩
    · obtain ⟨a,b,ha,hb,rfl⟩ := ih h
      exact ⟨a,b,Or.inl ha,hb,rfl⟩
    · obtain ⟨a,b,ha,hb,rfl⟩ := ih hq
      exact ⟨t+a,b,Or.inr ⟨a,ha,rfl⟩,hb,(add_assoc _ _ _).symm⟩

theorem sublist_rep {l : List Pt} {p : Pt} (h : rep l p) :
    ∃ s ∈ l.sublists, s.sum = p := by
  induction l generalizing p with
  | nil => exact ⟨[],by simp,h.symm⟩
  | cons t l ih =>
    rcases h with h | ⟨q,hq,rfl⟩
    · obtain ⟨s,hs,rfl⟩ := ih h
      exact ⟨s,List.mem_sublists.mpr ((List.mem_sublists.mp hs).cons t),rfl⟩
    · obtain ⟨s,hs,rfl⟩ := ih hq
      exact ⟨t::s,List.mem_sublists.mpr ((List.mem_sublists.mp hs).cons_cons t),rfl⟩

-- In each layer the last coordinate counts the selected generators,
-- with weight two in the top layer. The bounds below give exactly the
-- coordinate tradeoffs needed for counts (4,5), (3,7), and (2,9).
set_option maxRecDepth 10000 in
theorem flat_sum : ∀ s ∈ flat.sublists, s.sum.2.2 = 0 := by decide
set_option maxRecDepth 10000 in
theorem one_sum : ∀ s ∈ ones.sublists,
    s.sum.2.2 = s.length ∧ s.length ≤ 9 ∧
    (s.length = 5 → s.sum.2.1 = 0 → 10 ≤ s.sum.1) ∧
    (s.length = 7 → s.sum.1 ≤ 9 → 4 ≤ s.sum.2.1) ∧
    (s.length = 9 → 7 ≤ s.sum.2.1) := by decide
theorem two_sum : ∀ s ∈ twos.sublists,
    s.sum.2.2 = 2*s.length ∧ s.length ≤ 4 ∧
    (s.length = 4 → s.sum.2.1 = 6) ∧
    (s.length = 3 → 3 ≤ s.sum.2.1) := by decide

theorem hole (p : Pt) (hx : p.1 ≤ 9) (hy : p.2.1 ≤ 6) (hz : p.2.2 = 13) :
    ¬ P (ideal rest) (vec p) := by
  intro hP
  obtain ⟨q,hq,he⟩ := (bridge (List.nodup_cons.mp nodup_gens).2 _).mp hP
  obtain rfl := vec_inj he
  obtain ⟨a,r,ha,hr,rfl⟩ := split_rep flat (ones ++ twos) hq
  obtain ⟨b,c,hb,hc,rfl⟩ := split_rep ones twos hr
  obtain ⟨s,hs,rfl⟩ := sublist_rep ha
  obtain ⟨t,ht,rfl⟩ := sublist_rep hb
  obtain ⟨u,hu,rfl⟩ := sublist_rep hc
  have h0 := flat_sum s hs
  obtain ⟨h1,nt,five,seven,nine⟩ := one_sum t ht
  obtain ⟨h2,nu,four,three⟩ := two_sum u hu
  change s.sum.1 + (t.sum.1 + u.sum.1) ≤ 9 at hx
  change s.sum.2.1 + (t.sum.2.1 + u.sum.2.1) ≤ 6 at hy
  change s.sum.2.2 + (t.sum.2.2 + u.sum.2.2) = 13 at hz
  have cases' : u.length = 4 ∨ u.length = 3 ∨ u.length = 2 := by omega
  rcases cases' with h | h | h
  · have := four h
    have := five (by omega) (by omega)
    omega
  · have := three h
    have := seven (by omega) (by omega)
    omega
  · have := nine (by omega)
    omega

theorem vec_sub (p q : Pt) : vec (p-q) = vec p - vec q := by
  ext k
  rcases k with _ | _ | _ | k <;> simp [Finsupp.tsub_apply]

end DeletionExample

open DeletionExample in
theorem disproof_H2 : ¬ OMA.R_oeis_a060957_R1.H2 := by
  intro h
  let a : Pt := (7,5,12)
  let x : Pt := (10,7,14)
  have hv : vec pivot ∈ ideal gens := ideal_mem.mpr ⟨pivot,by simp [gens],rfl⟩
  have ha : P (ideal rest) (vec a) := witness wa (by decide) (by decide)
  have hx : P (ideal rest) (vec x) := witness wx (by decide) (by decide)
  have lo : vec a + vec pivot ≤ vec x := by
    intro k
    rcases k with _ | _ | _ | k <;> simp [Finsupp.add_apply, a, x, pivot]
  have hi : vec x ≤ vec a + vec pivot + vec pivot := by
    intro k
    rcases k with _ | _ | _ | k <;> simp [Finsupp.add_apply, a, x, pivot]
  have ne : vec x ≠ vec a + vec pivot + vec pivot := by
    intro he
    have := congrArg (fun u : V => u 0) he
    simp [Finsupp.add_apply, a, x, pivot] at this
  have hh := h _ _ ideal_closed hv gen1 _ _ (erased ▸ ha) (erased ▸ hx) lo hi ne
  rw [erased, ← vec_add, ← vec_sub] at hh
  exact hh.elim (hole (a+pivot) (by decide) (by decide) (by rfl))
    (hole (x-pivot) (by decide) (by decide) (by rfl))
