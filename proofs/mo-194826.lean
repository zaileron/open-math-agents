import OMAStatements.S_mo_194826

/-!
Counterexample. The category of finite-dimensional rational representations of the quiver
0 → 1 (modelled on coordinate spaces, in every pair of universes) is a mixed category with
weight filtration 0 ⊆ (0 → V1) ⊆ (V0 → V1). The functor (V0 → V1, f) ↦ (ker f → V1, 0) is
additive and pure, but it sends the short exact sequence 0 → (0 → ℚ) → (ℚ → ℚ) → (ℚ → 0) → 0
to a sequence whose last map is not an epimorphism.
-/

namespace OMA.S_mo_194826.Aux

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

/-- A representation of the quiver 0 → 1 on standard coordinate spaces. -/
structure Obj0 where
  m : ℕ
  n : ℕ
  A : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)

/-- Commuting pairs of linear maps. -/
def homSub (X Y : Obj0) :
    Submodule ℚ (((Fin X.m → ℚ) →ₗ[ℚ] (Fin Y.m → ℚ)) × ((Fin X.n → ℚ) →ₗ[ℚ] (Fin Y.n → ℚ))) where
  carrier := {p | Y.A ∘ₗ p.1 = p.2 ∘ₗ X.A}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Prod.fst_zero, Prod.snd_zero, LinearMap.comp_zero,
      LinearMap.zero_comp]
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at *
    rw [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul, LinearMap.smul_comp, ha]

lemma mem_homSub {X Y : Obj0} (p) : p ∈ homSub X Y ↔ Y.A ∘ₗ p.1 = p.2 ∘ₗ X.A := Iff.rfl

/-- The model category, objects in universe u and morphisms in universe v. -/
structure Q : Type u where
  down : Obj0
  phantom : PUnit.{v + 1} = PUnit.{v + 1} := rfl

/-- Morphisms of the model category. -/
def QHom (X Y : Q.{u, v}) : Type v := ULift.{v} (homSub X.down Y.down)

instance : Category.{v} Q.{u, v} where
  Hom := QHom
  id X := ULift.up ⟨(LinearMap.id, LinearMap.id), by
    rw [mem_homSub]; rfl⟩
  comp f g := ULift.up ⟨(g.down.1.1 ∘ₗ f.down.1.1, g.down.1.2 ∘ₗ f.down.1.2), by
    rw [mem_homSub]
    have hf := f.down.2
    have hg := g.down.2
    rw [mem_homSub] at hf hg
    simp only
    rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, LinearMap.comp_assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

section Basics

variable {X Y Z : Q.{u, v}}

/-- vertex 0 component -/
def p0 (f : X ⟶ Y) : (Fin X.down.m → ℚ) →ₗ[ℚ] (Fin Y.down.m → ℚ) := (ULift.down f).1.1

/-- vertex 1 component -/
def p1 (f : X ⟶ Y) : (Fin X.down.n → ℚ) →ₗ[ℚ] (Fin Y.down.n → ℚ) := (ULift.down f).1.2

lemma hw (f : X ⟶ Y) : Y.down.A ∘ₗ p0 f = p1 f ∘ₗ X.down.A := (ULift.down f).2

lemma hw' (f : X ⟶ Y) (x) : Y.down.A (p0 f x) = p1 f (X.down.A x) :=
  LinearMap.congr_fun (hw f) x

/-- make a morphism -/
def mkHom (a : (Fin X.down.m → ℚ) →ₗ[ℚ] (Fin Y.down.m → ℚ))
    (b : (Fin X.down.n → ℚ) →ₗ[ℚ] (Fin Y.down.n → ℚ)) (h : Y.down.A ∘ₗ a = b ∘ₗ X.down.A) :
    X ⟶ Y := ULift.up ⟨(a, b), h⟩

@[simp] lemma p0_mkHom (a b h) : p0 (mkHom (X := X) (Y := Y) a b h) = a := rfl
@[simp] lemma p1_mkHom (a b h) : p1 (mkHom (X := X) (Y := Y) a b h) = b := rfl

lemma hom_ext {f g : X ⟶ Y} (h0 : p0 f = p0 g) (h1 : p1 f = p1 g) : f = g := by
  obtain ⟨⟨⟨a, b⟩, hf⟩⟩ := f
  obtain ⟨⟨⟨c, d⟩, hg⟩⟩ := g
  simp only [p0, p1] at h0 h1
  subst h0 h1
  rfl

@[simp] lemma p0_comp (f : X ⟶ Y) (g : Y ⟶ Z) : p0 (f ≫ g) = p0 g ∘ₗ p0 f := rfl
@[simp] lemma p1_comp (f : X ⟶ Y) (g : Y ⟶ Z) : p1 (f ≫ g) = p1 g ∘ₗ p1 f := rfl
@[simp] lemma p0_id (X : Q.{u, v}) : p0 (𝟙 X) = LinearMap.id := rfl
@[simp] lemma p1_id (X : Q.{u, v}) : p1 (𝟙 X) = LinearMap.id := rfl

end Basics

instance : Preadditive Q.{u, v} where
  homGroup X Y := inferInstanceAs (AddCommGroup (ULift.{v} (homSub X.down Y.down)))
  add_comp X Y Z f f' g := by
    apply hom_ext
    · show p0 g ∘ₗ (p0 f + p0 f') = p0 g ∘ₗ p0 f + p0 g ∘ₗ p0 f'
      rw [LinearMap.comp_add]
    · show p1 g ∘ₗ (p1 f + p1 f') = p1 g ∘ₗ p1 f + p1 g ∘ₗ p1 f'
      rw [LinearMap.comp_add]
  comp_add X Y Z f g g' := by
    apply hom_ext
    · show (p0 g + p0 g') ∘ₗ p0 f = p0 g ∘ₗ p0 f + p0 g' ∘ₗ p0 f
      rw [LinearMap.add_comp]
    · show (p1 g + p1 g') ∘ₗ p1 f = p1 g ∘ₗ p1 f + p1 g' ∘ₗ p1 f
      rw [LinearMap.add_comp]

instance : Linear ℚ Q.{u, v} where
  homModule X Y := inferInstanceAs (Module ℚ (ULift.{v} (homSub X.down Y.down)))
  smul_comp X Y Z r f g := by
    apply hom_ext
    · show p0 g ∘ₗ (r • p0 f) = r • (p0 g ∘ₗ p0 f)
      rw [LinearMap.comp_smul]
    · show p1 g ∘ₗ (r • p1 f) = r • (p1 g ∘ₗ p1 f)
      rw [LinearMap.comp_smul]
  comp_smul X Y Z f r g := by
    apply hom_ext
    · show (r • p0 g) ∘ₗ p0 f = r • (p0 g ∘ₗ p0 f)
      rw [LinearMap.smul_comp]
    · show (r • p1 g) ∘ₗ p1 f = r • (p1 g ∘ₗ p1 f)
      rw [LinearMap.smul_comp]

section Basics2

variable {X Y Z : Q.{u, v}}

@[simp] lemma p0_add (f g : X ⟶ Y) : p0 (f + g) = p0 f + p0 g := rfl
@[simp] lemma p1_add (f g : X ⟶ Y) : p1 (f + g) = p1 f + p1 g := rfl
@[simp] lemma p0_zero : p0 (0 : X ⟶ Y) = 0 := rfl
@[simp] lemma p1_zero : p1 (0 : X ⟶ Y) = 0 := rfl

/-- vertex 1 component as an additive map -/
def p1Add : (X ⟶ Y) →+ ((Fin X.down.n → ℚ) →ₗ[ℚ] (Fin Y.down.n → ℚ)) where
  toFun := p1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- vertex 0 component as an additive map -/
def p0Add : (X ⟶ Y) →+ ((Fin X.down.m → ℚ) →ₗ[ℚ] (Fin Y.down.m → ℚ)) where
  toFun := p0
  map_zero' := rfl
  map_add' _ _ := rfl

lemma p1_sum {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    p1 (∑ i ∈ s, f i) = ∑ i ∈ s, p1 (f i) := map_sum (p1Add (X := X) (Y := Y)) f s

lemma p0_sum {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    p0 (∑ i ∈ s, f i) = ∑ i ∈ s, p0 (f i) := map_sum (p0Add (X := X) (Y := Y)) f s

instance finiteDimensional_hom (X Y : Q.{u, v}) : FiniteDimensional ℚ (X ⟶ Y) :=
  Module.Finite.equiv (ULift.moduleEquiv (R := ℚ) (M := homSub X.down Y.down)).symm

end Basics2

/-- Target of the comparison functor. -/
abbrev B := ComposableArrows (FGModuleCat.{0} ℚ) 1

/-- The comparison functor to representations in FGModuleCat. -/
noncomputable def E : Q.{u, v} ⥤ B where
  obj X := ComposableArrows.mk₁ (FGModuleCat.ofHom X.down.A)
  map {X Y} f := ComposableArrows.homMk₁ (FGModuleCat.ofHom (p0 f)) (FGModuleCat.ofHom (p1 f))
    (by
      apply FGModuleCat.hom_ext
      exact (hw f).symm)
  map_id X := by
    apply ComposableArrows.hom_ext₁ <;> rfl
  map_comp f g := by
    apply ComposableArrows.hom_ext₁ <;> rfl

instance : (E.{u, v}).Faithful where
  map_injective {X Y} f g h := by
    apply hom_ext
    · have := congrArg (fun φ : E.obj X ⟶ E.obj Y => (φ.app 0).hom.hom) h
      exact this
    · have := congrArg (fun φ : E.obj X ⟶ E.obj Y => (φ.app 1).hom.hom) h
      exact this

instance : (E.{u, v}).Full where
  map_surjective {X Y} τ := by
    refine ⟨mkHom (τ.app 0).hom.hom (τ.app 1).hom.hom ?_, ?_⟩
    · have := ComposableArrows.naturality' τ 0 1
      have := congrArg (fun φ => φ.hom.hom) this
      exact this.symm
    · apply ComposableArrows.hom_ext₁ <;> rfl

instance : (E.{u, v}).EssSurj where
  mem_essImage G := by
    let e0 := (Module.finBasis ℚ (G.obj' 0)).equivFun
    let e1 := (Module.finBasis ℚ (G.obj' 1)).equivFun
    let X : Q.{u, v} :=
      ⟨⟨_, _, e1.toLinearMap ∘ₗ (G.map' 0 1).hom.hom ∘ₗ e0.symm.toLinearMap⟩, rfl⟩
    refine ⟨X, ⟨ComposableArrows.isoMk₁ e0.symm.toFGModuleCatIso e1.symm.toFGModuleCatIso ?_⟩⟩
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show e1.symm (e1 ((G.map' 0 1).hom.hom (e0.symm x))) = (G.map' 0 1).hom.hom (e0.symm x)
    exact e1.symm_apply_apply _

instance : (E.{u, v}).IsEquivalence where

instance : HasFiniteProducts Q.{u, v} :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence E.{u, v}⟩

noncomputable instance : Abelian Q.{u, v} := abelianOfEquivalence E.{u, v}

/-- the object with spaces Fin a → ℚ, Fin b → ℚ and map f -/
abbrev obj (a b : ℕ) (f : (Fin a → ℚ) →ₗ[ℚ] (Fin b → ℚ)) : Q.{u, v} := ⟨⟨a, b, f⟩, rfl⟩

/-- the linear map from Fin 1 → ℚ sending the constant 1 to y -/
def gen {V : Type} [AddCommGroup V] [Module ℚ V] (y : V) : (Fin 1 → ℚ) →ₗ[ℚ] V :=
  (LinearMap.toSpanSingleton ℚ V y) ∘ₗ (LinearMap.proj 0)

@[simp] lemma gen_apply {V : Type} [AddCommGroup V] [Module ℚ V] (y : V) (c : Fin 1 → ℚ) :
    gen y c = c 0 • y := rfl

lemma ext_fin0 {V : Type} [AddCommGroup V] [Module ℚ V] (f g : (Fin 0 → ℚ) →ₗ[ℚ] V) :
    f = g :=
  LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]

lemma ext_to_fin0 {V : Type} [AddCommGroup V] [Module ℚ V] (f g : V →ₗ[ℚ] (Fin 0 → ℚ)) :
    f = g :=
  LinearMap.ext fun _ => Subsingleton.elim _ _

section MonoEpi

variable {X Y W : Q.{u, v}}

lemma injective_p1_of_mono (f : X ⟶ Y) [Mono f] : Function.Injective (p1 f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  let t : obj.{u, v} 0 1 0 ⟶ X := mkHom 0 (gen y) (ext_fin0 _ _)
  have ht : t ≫ f = 0 := by
    apply hom_ext
    · exact ext_fin0 _ _
    · apply LinearMap.ext
      intro c
      show p1 f (gen y c) = 0
      rw [gen_apply, map_smul, hy, smul_zero]
  have ht' : t = 0 := (cancel_mono f).1 (by rw [ht, zero_comp])
  have h := congrArg (fun g => p1 g (fun _ => 1)) ht'
  change gen y (fun _ => 1) = 0 at h
  simpa using h

lemma injective_p0_of_mono (f : X ⟶ Y) [Mono f] : Function.Injective (p0 f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  let t : obj.{u, v} 1 1 LinearMap.id ⟶ X :=
    mkHom (gen x) (gen (X.down.A x)) (LinearMap.ext fun c => by
      show X.down.A (c 0 • x) = c 0 • X.down.A x
      rw [map_smul])
  have ht : t ≫ f = 0 := by
    apply hom_ext
    · apply LinearMap.ext
      intro c
      show p0 f (gen x c) = 0
      rw [gen_apply, map_smul, hx, smul_zero]
    · apply LinearMap.ext
      intro c
      show p1 f (gen (X.down.A x) c) = 0
      rw [gen_apply, map_smul, ← hw', hx, map_zero, smul_zero]
  have ht' : t = 0 := (cancel_mono f).1 (by rw [ht, zero_comp])
  have h := congrArg (fun g => p0 g (fun _ => 1)) ht'
  change gen x (fun _ => 1) = 0 at h
  simpa using h

lemma mono_of_injective (f : X ⟶ Y) (h0 : Function.Injective (p0 f))
    (h1 : Function.Injective (p1 f)) : Mono f := by
  constructor
  intro Z g h e
  apply hom_ext
  · apply LinearMap.ext
    intro x
    apply h0
    exact LinearMap.congr_fun (congrArg p0 e) x
  · apply LinearMap.ext
    intro x
    apply h1
    exact LinearMap.congr_fun (congrArg p1 e) x

lemma epi_of_surjective (f : X ⟶ Y) (h0 : Function.Surjective (p0 f))
    (h1 : Function.Surjective (p1 f)) : Epi f := by
  constructor
  intro Z g h e
  apply hom_ext
  · apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := h0 y
    exact LinearMap.congr_fun (congrArg p0 e) x
  · apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := h1 y
    exact LinearMap.congr_fun (congrArg p1 e) x

lemma surjective_p0_of_epi (f : X ⟶ Y) [Epi f] : Function.Surjective (p0 f) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.2 hne) inferInstance
  let s : Y ⟶ obj.{u, v} 1 0 0 := mkHom (LinearMap.pi (fun _ => φ)) 0 (ext_to_fin0 _ _)
  have hs : f ≫ s = 0 := by
    apply hom_ext
    · apply LinearMap.ext
      intro x
      have : φ (p0 f x) ∈ (LinearMap.range (p0 f)).map φ := ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [hmap, Submodule.mem_bot] at this
      funext i
      exact this
    · exact ext_to_fin0 _ _
  have hs' : s = 0 := (cancel_epi f).1 (by rw [hs, comp_zero])
  apply hφ
  apply LinearMap.ext
  intro y
  exact congrFun (LinearMap.congr_fun (congrArg p0 hs') y) 0

lemma surjective_p1_of_epi (f : X ⟶ Y) [Epi f] : Function.Surjective (p1 f) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.2 hne) inferInstance
  have hz : ∀ x, φ (p1 f x) = 0 := by
    intro x
    have : φ (p1 f x) ∈ (LinearMap.range (p1 f)).map φ := ⟨_, ⟨x, rfl⟩, rfl⟩
    rwa [hmap, Submodule.mem_bot] at this
  let s : Y ⟶ obj.{u, v} 1 1 LinearMap.id :=
    mkHom (LinearMap.pi (fun _ => φ) ∘ₗ Y.down.A) (LinearMap.pi (fun _ => φ)) (by rfl)
  have hs : f ≫ s = 0 := by
    apply hom_ext
    · apply LinearMap.ext
      intro x
      funext i
      show φ (Y.down.A (p0 f x)) = 0
      rw [hw']
      exact hz _
    · apply LinearMap.ext
      intro x
      funext i
      exact hz x
  have hs' : s = 0 := (cancel_epi f).1 (by rw [hs, comp_zero])
  apply hφ
  apply LinearMap.ext
  intro y
  exact congrFun (LinearMap.congr_fun (congrArg p1 hs') y) 0

lemma isIso_of_bijective (f : X ⟶ Y) (h0 : Function.Bijective (p0 f))
    (h1 : Function.Bijective (p1 f)) : IsIso f := by
  have := mono_of_injective f h0.1 h1.1
  have := epi_of_surjective f h0.2 h1.2
  exact isIso_of_mono_of_epi f

lemma range_p0_epi_comp (e : W ⟶ X) [Epi e] (g : X ⟶ Y) :
    LinearMap.range (p0 (e ≫ g)) = LinearMap.range (p0 g) := by
  rw [p0_comp, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2 (surjective_p0_of_epi e)

lemma range_p1_epi_comp (e : W ⟶ X) [Epi e] (g : X ⟶ Y) :
    LinearMap.range (p1 (e ≫ g)) = LinearMap.range (p1 g) := by
  rw [p1_comp, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2 (surjective_p1_of_epi e)

lemma exists_factor (a : W ⟶ Y) (b : X ⟶ Y) [Mono b]
    (h0 : LinearMap.range (p0 a) ≤ LinearMap.range (p0 b))
    (h1 : LinearMap.range (p1 a) ≤ LinearMap.range (p1 b)) : ∃ h : W ⟶ X, h ≫ b = a := by
  obtain ⟨g0, hg0⟩ := LinearMap.exists_leftInverse_of_injective (p0 b)
    (LinearMap.ker_eq_bot.2 (injective_p0_of_mono b))
  obtain ⟨g1, hg1⟩ := LinearMap.exists_leftInverse_of_injective (p1 b)
    (LinearMap.ker_eq_bot.2 (injective_p1_of_mono b))
  have k0 : ∀ w, p0 b (g0 (p0 a w)) = p0 a w := by
    intro w
    obtain ⟨y, hy⟩ := h0 ⟨w, rfl⟩
    rw [← hy]
    exact congrArg (p0 b) (LinearMap.congr_fun hg0 y)
  have k1 : ∀ w, p1 b (g1 (p1 a w)) = p1 a w := by
    intro w
    obtain ⟨y, hy⟩ := h1 ⟨w, rfl⟩
    rw [← hy]
    exact congrArg (p1 b) (LinearMap.congr_fun hg1 y)
  refine ⟨mkHom (g0 ∘ₗ p0 a) (g1 ∘ₗ p1 a) ?_, ?_⟩
  · apply LinearMap.ext
    intro w
    apply injective_p1_of_mono b
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [← hw', k0, hw', k1]
  · apply hom_ext
    · exact LinearMap.ext k0
    · exact LinearMap.ext k1

end MonoEpi

section Ranges

variable {X Y : Q.{u, v}}

/-- vertex 0 range of a subobject -/
noncomputable def R0 (A : Subobject X) : Submodule ℚ (Fin X.down.m → ℚ) := LinearMap.range (p0 A.arrow)

/-- vertex 1 range of a subobject -/
noncomputable def R1 (A : Subobject X) : Submodule ℚ (Fin X.down.n → ℚ) := LinearMap.range (p1 A.arrow)

lemma le_iff_R {A B : Subobject X} : A ≤ B ↔ R0 A ≤ R0 B ∧ R1 A ≤ R1 B := by
  constructor
  · intro h
    rw [R0, R0, R1, R1, ← Subobject.ofLE_arrow h, p0_comp, p1_comp]
    exact ⟨LinearMap.range_comp_le_range _ _, LinearMap.range_comp_le_range _ _⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨h, hh⟩ := exists_factor A.arrow B.arrow h0 h1
    exact Subobject.le_of_comm h hh

lemma R0_mk {Z : Q.{u, v}} (f : Z ⟶ X) [Mono f] :
    R0 (Subobject.mk f) = LinearMap.range (p0 f) := by
  rw [R0, ← Subobject.underlyingIso_hom_comp_eq_mk, range_p0_epi_comp]

lemma R1_mk {Z : Q.{u, v}} (f : Z ⟶ X) [Mono f] :
    R1 (Subobject.mk f) = LinearMap.range (p1 f) := by
  rw [R1, ← Subobject.underlyingIso_hom_comp_eq_mk, range_p1_epi_comp]

lemma R0_bot : R0 (⊥ : Subobject X) = ⊥ := by
  rw [R0, Subobject.bot_arrow, p0_zero, LinearMap.range_zero]

lemma R1_bot : R1 (⊥ : Subobject X) = ⊥ := by
  rw [R1, Subobject.bot_arrow, p1_zero, LinearMap.range_zero]

lemma R0_top : R0 (⊤ : Subobject X) = ⊤ := by
  rw [R0, ← Category.comp_id (⊤ : Subobject X).arrow, range_p0_epi_comp, p0_id,
    LinearMap.range_id]

lemma R1_top : R1 (⊤ : Subobject X) = ⊤ := by
  rw [R1, ← Category.comp_id (⊤ : Subobject X).arrow, range_p1_epi_comp, p1_id,
    LinearMap.range_id]

lemma range_p0_imageι (f : X ⟶ Y) :
    LinearMap.range (p0 (image.ι f)) = LinearMap.range (p0 f) := by
  conv_rhs => rw [← image.fac f]
  rw [range_p0_epi_comp]

lemma range_p1_imageι (f : X ⟶ Y) :
    LinearMap.range (p1 (image.ι f)) = LinearMap.range (p1 f) := by
  conv_rhs => rw [← image.fac f]
  rw [range_p1_epi_comp]

lemma R0_image (f : X ⟶ Y) : R0 (imageSubobject f) = LinearMap.range (p0 f) := by
  rw [imageSubobject, R0_mk, range_p0_imageι]

lemma R1_image (f : X ⟶ Y) : R1 (imageSubobject f) = LinearMap.range (p1 f) := by
  rw [imageSubobject, R1_mk, range_p1_imageι]

lemma range_p0_imageFactorisation {Z : Q.{u, v}} (g : Z ⟶ Y) (F : ImageFactorisation g) :
    LinearMap.range (p0 F.F.m) = LinearMap.range (p0 g) := by
  rw [← IsImage.isoExt_hom_m F.isImage (Image.isImage g), range_p0_epi_comp]
  exact range_p0_imageι g

lemma range_p1_imageFactorisation {Z : Q.{u, v}} (g : Z ⟶ Y) (F : ImageFactorisation g) :
    LinearMap.range (p1 F.F.m) = LinearMap.range (p1 g) := by
  rw [← IsImage.isoExt_hom_m F.isImage (Image.isImage g), range_p1_epi_comp]
  exact range_p1_imageι g

lemma R0_exists (f : X ⟶ Y) (A : Subobject X) :
    R0 ((Subobject.exists f).obj A) = (R0 A).map (p0 f) := by
  have h := range_p0_imageFactorisation (A.arrow ≫ f) (Subobject.imageFactorisation f A)
  rw [p0_comp, LinearMap.range_comp] at h
  exact h

lemma R1_exists (f : X ⟶ Y) (A : Subobject X) :
    R1 ((Subobject.exists f).obj A) = (R1 A).map (p1 f) := by
  have h := range_p1_imageFactorisation (A.arrow ≫ f) (Subobject.imageFactorisation f A)
  rw [p1_comp, LinearMap.range_comp] at h
  exact h

lemma R0_inf_le (A B : Subobject X) : R0 (A ⊓ B) ≤ R0 A ⊓ R0 B :=
  le_inf (le_iff_R.1 inf_le_left).1 (le_iff_R.1 inf_le_right).1

lemma R1_inf_le (A B : Subobject X) : R1 (A ⊓ B) ≤ R1 A ⊓ R1 B :=
  le_inf (le_iff_R.1 inf_le_left).2 (le_iff_R.1 inf_le_right).2

end Ranges

section Weight

/-- the weight 0 part (0 → V1) -/
abbrev P1 (M : Q.{u, v}) : Q.{u, v} := obj 0 M.down.n 0

/-- the quotient (V0 → 0) -/
abbrev P0 (M : Q.{u, v}) : Q.{u, v} := obj M.down.m 0 0

/-- inclusion of the weight 0 part -/
def ι (M : Q.{u, v}) : P1 M ⟶ M := mkHom 0 LinearMap.id (ext_fin0 _ _)

@[simp] lemma p0_ι (M : Q.{u, v}) : p0 (ι M) = 0 := rfl
@[simp] lemma p1_ι (M : Q.{u, v}) : p1 (ι M) = LinearMap.id := rfl

instance (M : Q.{u, v}) : Mono (ι M) :=
  mono_of_injective _ (fun x y _ => by
    have : Subsingleton (Fin 0 → ℚ) := inferInstance
    exact Subsingleton.elim (α := Fin 0 → ℚ) x y) (fun _ _ h => h)

/-- the weight filtration -/
noncomputable def Wt (M : Q.{u, v}) (i : ℤ) : Subobject M :=
  if i < 0 then ⊥ else if i = 0 then Subobject.mk (ι M) else ⊤

lemma Wt_neg (M : Q.{u, v}) {i : ℤ} (h : i < 0) : Wt M i = ⊥ := by
  simp [Wt, h]

lemma Wt_zero (M : Q.{u, v}) : Wt M 0 = Subobject.mk (ι M) := by
  simp [Wt]

lemma Wt_pos (M : Q.{u, v}) {i : ℤ} (h : 0 < i) : Wt M i = ⊤ := by
  simp [Wt, show ¬ i < 0 by omega, show i ≠ 0 by omega]

lemma Wt_monotone (M : Q.{u, v}) : Monotone (Wt M) := by
  intro a b hab
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [Wt_neg M ha]; exact bot_le
  · subst ha
    rcases lt_trichotomy b 0 with hb | hb | hb
    · omega
    · subst hb; exact le_rfl
    · rw [Wt_pos M hb]; exact le_top
  · rw [Wt_pos M ha, Wt_pos M (by omega)]

lemma R0_Wt (M : Q.{u, v}) (i : ℤ) : R0 (Wt M i) = if 0 < i then ⊤ else ⊥ := by
  rcases lt_trichotomy i 0 with h | h | h
  · rw [Wt_neg M h, R0_bot, if_neg (by omega)]
  · subst h
    rw [Wt_zero, R0_mk, if_neg (lt_irrefl 0), p0_ι, LinearMap.range_zero]
  · rw [Wt_pos M h, R0_top, if_pos h]

lemma R1_Wt (M : Q.{u, v}) (i : ℤ) : R1 (Wt M i) = if 0 ≤ i then ⊤ else ⊥ := by
  rcases lt_trichotomy i 0 with h | h | h
  · rw [Wt_neg M h, R1_bot, if_neg (by omega)]
  · subst h
    rw [Wt_zero, R1_mk, if_pos le_rfl, p1_ι, LinearMap.range_id]
  · rw [Wt_pos M h, R1_top, if_pos h.le]

lemma map_ite_le {V V' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
    (g : V →ₗ[ℚ] V') (P : Prop) [Decidable P] :
    (if P then (⊤ : Submodule ℚ V) else ⊥).map g ≤ if P then ⊤ else ⊥ := by
  split_ifs
  · exact le_top
  · rw [Submodule.map_bot]

lemma range_inf_ite_le {V V' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V']
    [Module ℚ V'] (g : V →ₗ[ℚ] V') (P : Prop) [Decidable P] :
    LinearMap.range g ⊓ (if P then ⊤ else ⊥) ≤ (if P then (⊤ : Submodule ℚ V) else ⊥).map g := by
  split_ifs
  · rw [inf_top_eq, Submodule.map_top]
  · rw [inf_bot_eq]; exact bot_le

lemma Wt_strict {M N : Q.{u, v}} (f : M ⟶ N) (i : ℤ) :
    (Subobject.exists f).obj (Wt M i) = imageSubobject f ⊓ Wt N i := by
  apply le_antisymm
  · apply le_inf
    · rw [le_iff_R, R0_exists, R1_exists, R0_image, R1_image]
      exact ⟨LinearMap.map_le_range, LinearMap.map_le_range⟩
    · rw [le_iff_R, R0_exists, R1_exists, R0_Wt, R0_Wt, R1_Wt, R1_Wt]
      exact ⟨map_ite_le _ _, map_ite_le _ _⟩
  · rw [le_iff_R, R0_exists, R1_exists]
    constructor
    · refine (R0_inf_le _ _).trans ?_
      rw [R0_image, R0_Wt, R0_Wt]
      exact range_inf_ite_le _ _
    · refine (R1_inf_le _ _).trans ?_
      rw [R1_image, R1_Wt, R1_Wt]
      exact range_inf_ite_le _ _

end Weight

section Graded

/-- projection to the quotient P0 -/
def π0 (M : Q.{u, v}) : M ⟶ P0 M := mkHom LinearMap.id 0 (ext_to_fin0 _ _)

lemma ι_π0 (M : Q.{u, v}) : ι M ≫ π0 M = 0 := hom_ext (ext_fin0 _ _) (ext_to_fin0 _ _)

/-- P0 M is the cokernel of the inclusion of the weight 0 part -/
def cokernelIsColimit (M : Q.{u, v}) : IsColimit (CokernelCofork.ofπ (π0 M) (ι_π0 M)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} g hg => mkHom (show (Fin (P0 M).down.m → ℚ) →ₗ[ℚ] (Fin Z.down.m → ℚ) from
      p0 (X := M) g) 0 (by
      have h1 : p1 g = 0 := (LinearMap.comp_id _).symm.trans (congrArg p1 hg)
      show Z.down.A ∘ₗ p0 g = 0 ∘ₗ 0
      rw [hw g, h1, LinearMap.zero_comp, LinearMap.zero_comp]))
    (fun {Z} g hg => by
      have h1 : p1 g = 0 := (LinearMap.comp_id _).symm.trans (congrArg p1 hg)
      apply hom_ext
      · exact LinearMap.comp_id _
      · exact (LinearMap.zero_comp _).trans h1.symm)
    (fun {Z} g hg m hm => by
      apply hom_ext
      · have h0 : p0 (π0 M ≫ m) = p0 g := congrArg p0 hm
        exact (LinearMap.comp_id _).symm.trans h0
      · exact ext_fin0 _ _)

lemma isZero_obj_iff (a b : ℕ) (f : (Fin a → ℚ) →ₗ[ℚ] (Fin b → ℚ)) :
    IsZero (obj.{u, v} a b f) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h' := h.eq_of_src (𝟙 _) 0
    constructor
    · by_contra ha
      have := congrFun (LinearMap.congr_fun (congrArg p0 h') (fun _ => 1)) ⟨0, Nat.pos_of_ne_zero ha⟩
      exact one_ne_zero this
    · by_contra hb
      have := congrFun (LinearMap.congr_fun (congrArg p1 h') (fun _ => 1)) ⟨0, Nat.pos_of_ne_zero hb⟩
      exact one_ne_zero this
  · rintro ⟨rfl, rfl⟩
    rw [IsZero.iff_id_eq_zero]
    exact hom_ext (ext_fin0 _ _) (ext_fin0 _ _)

lemma cokernel_ofLE_eq {X : Q.{u, v}} {A B : Subobject X} (h : A ≤ B) (e : A = B) :
    IsZero (cokernel (Subobject.ofLE A B h)) := by
  subst e
  rw [Subobject.ofLE_refl]
  exact isZero_cokernel_of_epi _

lemma cokernel_ofLE_bot {X Z : Q.{u, v}} (f : Z ⟶ X) [Mono f] {A B : Subobject X} (h : A ≤ B)
    (e : A = ⊥) (eB : B = Subobject.mk f) :
    Nonempty (cokernel (Subobject.ofLE A B h) ≅ Z) := by
  subst e eB
  have hz : Subobject.ofLE ⊥ (Subobject.mk f) h = 0 :=
    (IsZero.of_iso (isZero_zero _) Subobject.botCoeIsoZero).eq_of_src _ _
  exact ⟨cokernelIsoOfEq hz ≪≫ cokernelZeroIsoTarget ≪≫ Subobject.underlyingIso f⟩

lemma cokernel_ofLE_top {M : Q.{u, v}} {A B : Subobject M} (h : A ≤ B)
    (eA : A = Subobject.mk (ι M)) (eB : B = ⊤) :
    Nonempty (cokernel (Subobject.ofLE A B h) ≅ P0 M) := by
  subst eA eB
  exact ⟨(cokernelCompIsIso (Subobject.ofLE _ _ h) (⊤ : Subobject M).arrow).symm ≪≫
    cokernelIsoOfEq (Subobject.ofLE_arrow h) ≪≫
    cokernelIsoOfEq (Subobject.underlyingIso_hom_comp_eq_mk (ι M)).symm ≪≫
    cokernelEpiComp _ _ ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (cokernelIsColimit M)⟩

lemma gr_zero_iso (M : Q.{u, v}) (h : Wt M (0 - 1) ≤ Wt M 0) :
    Nonempty (cokernel (Subobject.ofLE (Wt M (0 - 1)) (Wt M 0) h) ≅ P1 M) :=
  cokernel_ofLE_bot (ι M) h (Wt_neg M (by norm_num)) (Wt_zero M)

lemma gr_one_iso (M : Q.{u, v}) (h : Wt M (1 - 1) ≤ Wt M 1) :
    Nonempty (cokernel (Subobject.ofLE (Wt M (1 - 1)) (Wt M 1) h) ≅ P0 M) :=
  cokernel_ofLE_top h (by rw [sub_self, Wt_zero]) (Wt_pos M one_pos)

lemma gr_other (M : Q.{u, v}) (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) (h : Wt M (i - 1) ≤ Wt M i) :
    IsZero (cokernel (Subobject.ofLE (Wt M (i - 1)) (Wt M i) h)) := by
  apply cokernel_ofLE_eq
  rcases lt_or_gt_of_ne h0 with hi | hi
  · rw [Wt_neg M hi, Wt_neg M (by omega)]
  · rw [Wt_pos M hi, Wt_pos M (by omega)]

end Graded

section Semisimple

/-- the simple object at vertex 1 -/
abbrev S1 : Q.{u, v} := obj 0 1 0

/-- the simple object at vertex 0 -/
abbrev S0 : Q.{u, v} := obj 1 0 0

lemma surjective_of_ne_zero {V : Type} [AddCommGroup V] [Module ℚ V]
    (g : V →ₗ[ℚ] (Fin 1 → ℚ)) (hg : g ≠ 0) : Function.Surjective g := by
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra hcon
    exact hg (LinearMap.ext fun y => by_contra fun hy => hcon ⟨y, hy⟩)
  have hc : g x 0 ≠ 0 := by
    intro h0
    apply hx
    funext i
    rw [Subsingleton.elim i 0]
    exact h0
  intro y
  refine ⟨(y 0 / g x 0) • x, ?_⟩
  funext i
  rw [Subsingleton.elim i 0, map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc]

instance simple_S1 : Simple S1.{u, v} where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hiso hzero
      subst hzero
      have h : 𝟙 S1.{u, v} = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ S1.{u, v}), comp_zero]
      have := congrFun (LinearMap.congr_fun (congrArg p1 h) (fun _ => 1)) (0 : Fin 1)
      exact one_ne_zero this
    · intro hne
      apply isIso_of_bijective
      · exact ⟨injective_p0_of_mono f, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
      · refine ⟨injective_p1_of_mono f, surjective_of_ne_zero (p1 f) ?_⟩
        intro h
        exact hne (hom_ext (ext_to_fin0 _ _) h)

instance simple_S0 : Simple S0.{u, v} where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hiso hzero
      subst hzero
      have h : 𝟙 S0.{u, v} = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ S0.{u, v}), comp_zero]
      have := congrFun (LinearMap.congr_fun (congrArg p0 h) (fun _ => 1)) (0 : Fin 1)
      exact one_ne_zero this
    · intro hne
      apply isIso_of_bijective
      · refine ⟨injective_p0_of_mono f, surjective_of_ne_zero (p0 f) ?_⟩
        intro h
        exact hne (hom_ext h (ext_to_fin0 _ _))
      · exact ⟨injective_p1_of_mono f, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- coordinate projection -/
def prj {n : ℕ} (k : Fin n) : (Fin n → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi (fun _ => LinearMap.proj k)

/-- coordinate inclusion -/
def inj {n : ℕ} (k : Fin n) : (Fin 1 → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  LinearMap.single ℚ (fun _ => ℚ) k ∘ₗ LinearMap.proj 0

lemma prj_inj {n : ℕ} (j k : Fin n) :
    prj k ∘ₗ inj j = if j = k then LinearMap.id else 0 := by
  apply LinearMap.ext
  intro c
  funext i
  split_ifs with h
  · subst h
    simp [prj, inj, Subsingleton.elim i 0]
  · simp [prj, inj, Pi.single_apply, Ne.symm h]

lemma sum_inj_prj (n : ℕ) : ∑ k : Fin n, inj k ∘ₗ prj k = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  simp only [inj, prj, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply,
    LinearMap.pi_apply, LinearMap.id_apply]
  exact Finset.univ_sum_single x

lemma semisimple_of_iso {X Y : Q.{u, v}} (e : X ≅ Y) (h : IsSemisimpleObj Y) :
    IsSemisimpleObj X := by
  obtain ⟨n, S, hS, ⟨e'⟩⟩ := h
  exact ⟨n, S, hS, ⟨e ≪≫ e'⟩⟩

lemma semisimple_P1 (n : ℕ) : IsSemisimpleObj (obj.{u, v} 0 n 0) := by
  haveI := Abelian.hasFiniteBiproducts (C := Q.{u, v})
  let b : Bicone (fun _ : Fin n => S1.{u, v}) :=
    { pt := obj 0 n 0
      π := fun k => mkHom 0 (prj k) (ext_fin0 _ _)
      ι := fun k => mkHom 0 (inj k) (ext_fin0 _ _)
      ι_π := by
        intro j k
        split_ifs with h
        · subst h
          rw [eqToHom_refl]
          apply hom_ext
          · exact ext_fin0 _ _
          · show prj j ∘ₗ inj j = LinearMap.id
            rw [prj_inj, if_pos rfl]
        · apply hom_ext
          · exact ext_fin0 _ _
          · show prj k ∘ₗ inj j = 0
            rw [prj_inj, if_neg h] }
  have total : ∑ k, b.π k ≫ b.ι k = 𝟙 b.pt := by
    apply hom_ext
    · exact ext_fin0 _ _
    · rw [p1_sum]
      exact sum_inj_prj n
  exact ⟨n, fun _ => S1, fun _ => simple_S1, ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal b total)⟩⟩

lemma semisimple_P0 (n : ℕ) : IsSemisimpleObj (obj.{u, v} n 0 0) := by
  haveI := Abelian.hasFiniteBiproducts (C := Q.{u, v})
  let b : Bicone (fun _ : Fin n => S0.{u, v}) :=
    { pt := obj n 0 0
      π := fun k => mkHom (prj k) 0 (ext_to_fin0 _ _)
      ι := fun k => mkHom (inj k) 0 (ext_to_fin0 _ _)
      ι_π := by
        intro j k
        split_ifs with h
        · subst h
          rw [eqToHom_refl]
          apply hom_ext
          · show prj j ∘ₗ inj j = LinearMap.id
            rw [prj_inj, if_pos rfl]
          · exact ext_fin0 _ _
        · apply hom_ext
          · show prj k ∘ₗ inj j = 0
            rw [prj_inj, if_neg h]
          · exact ext_fin0 _ _ }
  have total : ∑ k, b.π k ≫ b.ι k = 𝟙 b.pt := by
    apply hom_ext
    · rw [p0_sum]
      exact sum_inj_prj n
    · exact ext_fin0 _ _
  exact ⟨n, fun _ => S0, fun _ => simple_S0, ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal b total)⟩⟩

lemma semisimple_of_isZero {X : Q.{u, v}} (h : IsZero X) : IsSemisimpleObj X :=
  semisimple_of_iso (h.iso ((isZero_obj_iff 0 0 0).2 ⟨rfl, rfl⟩)) (semisimple_P1 0)

lemma Wt_semisimple (M : Q.{u, v}) (i : ℤ) (h : Wt M (i - 1) ≤ Wt M i) :
    IsSemisimpleObj (cokernel (Subobject.ofLE (Wt M (i - 1)) (Wt M i) h)) := by
  by_cases h0 : i = 0
  · subst h0
    obtain ⟨e⟩ := gr_zero_iso M h
    exact semisimple_of_iso e (semisimple_P1 _)
  by_cases h1 : i = 1
  · subst h1
    obtain ⟨e⟩ := gr_one_iso M h
    exact semisimple_of_iso e (semisimple_P0 _)
  exact semisimple_of_isZero (gr_other M i h0 h1 h)

/-- the mixed structure on the model category -/
noncomputable def mixed : MixedStructure Q.{u, v} where
  W := Wt
  monotone := Wt_monotone
  finite M := ⟨-1, 1, Wt_neg M (by norm_num), Wt_pos M one_pos⟩
  strict := Wt_strict
  semisimple M i := Wt_semisimple M i _
  finiteDimensional M N := inferInstance

lemma isZero_gr0 (M : Q.{u, v}) : IsZero (mixed.gr M 0) ↔ M.down.n = 0 := by
  obtain ⟨e⟩ := gr_zero_iso M (Wt_monotone M (by omega))
  have : IsZero (mixed.gr M 0) ↔ IsZero (P1 M) :=
    ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩
  rw [this, isZero_obj_iff]
  simp

lemma isZero_gr1 (M : Q.{u, v}) : IsZero (mixed.gr M 1) ↔ M.down.m = 0 := by
  obtain ⟨e⟩ := gr_one_iso M (Wt_monotone M (by omega))
  have : IsZero (mixed.gr M 1) ↔ IsZero (P0 M) :=
    ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩
  rw [this, isZero_obj_iff]
  simp

lemma isZero_gr_other (M : Q.{u, v}) (j : ℤ) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    IsZero (mixed.gr M j) :=
  gr_other M j h0 h1 _

end Semisimple

section Functor

/-- coordinates on the kernel -/
noncomputable def kE (X : Q.{u, v}) :
    LinearMap.ker X.down.A ≃ₗ[ℚ] (Fin (Module.finrank ℚ (LinearMap.ker X.down.A)) → ℚ) :=
  (Module.finBasis ℚ _).equivFun

lemma mapsto_ker {X Y : Q.{u, v}} (f : X ⟶ Y) :
    ∀ x ∈ LinearMap.ker X.down.A, p0 f x ∈ LinearMap.ker Y.down.A := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hw', hx, map_zero]

/-- the kernel part of a morphism -/
noncomputable def kmap {X Y : Q.{u, v}} (f : X ⟶ Y) :
    (Fin (Module.finrank ℚ (LinearMap.ker X.down.A)) → ℚ) →ₗ[ℚ]
      (Fin (Module.finrank ℚ (LinearMap.ker Y.down.A)) → ℚ) :=
  (kE Y).toLinearMap ∘ₗ (p0 f).restrict (mapsto_ker f) ∘ₗ (kE X).symm.toLinearMap

lemma kmap_apply {X Y : Q.{u, v}} (f : X ⟶ Y) (x) :
    kmap f x = kE Y ⟨p0 f ((kE X).symm x), mapsto_ker f _ ((kE X).symm x).2⟩ := rfl

lemma kmap_add {X Y : Q.{u, v}} (f g : X ⟶ Y) : kmap (f + g) = kmap f + kmap g := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.add_apply, kmap_apply, kmap_apply, kmap_apply, ← map_add]
  rfl

/-- the functor (V0 → V1, f) ↦ (ker f → V1, 0) -/
noncomputable def Ffun : Q.{u, v} ⥤ Q.{u', v'} where
  obj X := obj (Module.finrank ℚ (LinearMap.ker X.down.A)) X.down.n 0
  map {X Y} f := mkHom (kmap f) (p1 (X := X) (Y := Y) f) (by
    show (0 : _ →ₗ[ℚ] _) ∘ₗ kmap f = p1 f ∘ₗ 0
    rw [LinearMap.zero_comp, LinearMap.comp_zero])
  map_id X := by
    apply hom_ext
    · apply LinearMap.ext
      intro x
      show kmap (𝟙 X) x = x
      rw [kmap_apply]
      simp
    · rfl
  map_comp {X Y Z} f g := by
    apply hom_ext
    · apply LinearMap.ext
      intro x
      show kmap (f ≫ g) x = kmap g (kmap f x)
      rw [kmap_apply, kmap_apply, kmap_apply]
      simp
    · rfl

instance : (Ffun.{u, v, u', v'}).Additive where
  map_add {X Y f g} := by
    apply hom_ext
    · exact kmap_add f g
    · rfl

lemma pure_F (M : Q.{u, v}) (i : ℤ) (hM : mixed.IsPure M i) :
    mixed.{u', v'}.IsPure (Ffun.obj M) i := by
  intro j hj
  by_cases h0 : j = 0
  · subst h0
    rw [isZero_gr0]
    exact (isZero_gr0 M).1 (hM 0 hj)
  by_cases h1 : j = 1
  · subst h1
    rw [isZero_gr1]
    have hm : M.down.m = 0 := (isZero_gr1 M).1 (hM 1 hj)
    show Module.finrank ℚ (LinearMap.ker M.down.A) = 0
    have := Submodule.finrank_le (LinearMap.ker M.down.A)
    rw [Module.finrank_fin_fun] at this
    omega
  exact isZero_gr_other _ j h0 h1

end Functor

section Counterexample

/-- the inclusion of the simple object S1 into X = (ℚ → ℚ, id) -/
def sf : S1.{u, v} ⟶ obj 1 1 LinearMap.id := mkHom 0 LinearMap.id (ext_fin0 _ _)

/-- the projection of X = (ℚ → ℚ, id) onto the simple object S0 -/
def sg : obj.{u, v} 1 1 LinearMap.id ⟶ S0 := mkHom LinearMap.id 0 (ext_to_fin0 _ _)

lemma sfg : sf.{u, v} ≫ sg = 0 := hom_ext (ext_fin0 _ _) (ext_to_fin0 _ _)

/-- the short exact sequence 0 → S1 → X → S0 → 0 -/
noncomputable def SC : ShortComplex Q.{u, v} := ShortComplex.mk sf sg sfg

lemma p0_eq_zero_of {W : Q.{u, v}} (k : W ⟶ obj 1 1 LinearMap.id) (hk : k ≫ sg = 0) :
    p0 k = 0 := by
  have h : p0 (k ≫ sg) = p0 0 := congrArg p0 hk
  exact (LinearMap.id_comp _).symm.trans h

/-- the lift to S1 -/
def liftK {W : Q.{u, v}} (k : W ⟶ obj 1 1 LinearMap.id) (hk : k ≫ sg = 0) : W ⟶ S1.{u, v} :=
  mkHom (Y := S1.{u, v}) 0 (p1 (Y := obj 1 1 LinearMap.id) k) (by
    have h := hw k
    rw [p0_eq_zero_of k hk, LinearMap.comp_zero] at h
    rw [LinearMap.comp_zero, ← h])

lemma SC_shortExact : SC.{u, v}.ShortExact where
  exact := SC.exact_of_f_is_kernel (KernelFork.IsLimit.ofι _ _
    (fun {W} k hk => liftK k hk)
    (fun {W} k hk => by
      apply hom_ext
      · exact (LinearMap.comp_zero _).trans (p0_eq_zero_of k hk).symm
      · exact LinearMap.id_comp _)
    (fun {W} k hk m hm => by
      apply hom_ext
      · exact ext_to_fin0 _ _
      · have h : p1 (m ≫ sf) = p1 k := congrArg p1 hm
        exact (LinearMap.id_comp _).symm.trans h))
  mono_f := mono_of_injective _ (fun a b _ => Subsingleton.elim (α := Fin 0 → ℚ) a b)
    (fun _ _ h => h)
  epi_g := epi_of_surjective _ (fun y => ⟨y, rfl⟩)
    (fun _ => ⟨0, Subsingleton.elim (α := Fin 0 → ℚ) _ _⟩)

lemma not_shortExact : ¬ (SC.{u, v}.map Ffun.{u, v, u', v'}).ShortExact := by
  intro h
  haveI : Epi (Ffun.{u, v, u', v'}.map sg) := h.epi_g
  have hs := surjective_p0_of_epi (Ffun.{u, v, u', v'}.map sg)
  have h1 := LinearMap.finrank_range_le (p0 (Ffun.{u, v, u', v'}.map sg))
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at h1
  have h2 : Module.finrank ℚ (LinearMap.ker (0 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 0 → ℚ))) ≤
      Module.finrank ℚ (LinearMap.ker (LinearMap.id : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ))) := h1
  rw [LinearMap.ker_zero, LinearMap.ker_id, finrank_top, finrank_bot,
    Module.finrank_fin_fun] at h2
  omega

end Counterexample

end OMA.S_mo_194826.Aux

open OMA.S_mo_194826.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194826.main) := by
  intro h
  exact not_shortExact (h _ mixed _ mixed Ffun pure_F _ SC_shortExact)
