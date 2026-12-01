import Mathlib

/-!
# Euclidean realizations of a configuration of 27 points and 45 lines

Source: https://mathoverflow.net/questions/262555
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post considers GQ(2,4), the incidence structure of 27 points and 45 lines (3 points on each
line, 5 lines through each point) formed by the points and lines of PG(5,2) lying on the quadric
`x₀² + x₀x₁ + x₁² + x₂x₃ + x₄x₅ = 0` (equivalently: the 27 lines of a smooth cubic surface and its
45 tritangent planes, cut by a plane in general position). A Euclidean realization is a set of 27
points and 45 lines of the Euclidean plane whose incidences are precisely those of GQ(2,4); an
extended Euclidean realization is the same in the projective completion of the plane. Question A
of the post asks: is it the case for every (extended) Euclidean realization that all 27 points lie
on some cubic? `main` states the positive answer to Question A in both readings: the first
conjunct for Euclidean realizations, the second for extended ones.

Conventions:
* GQ(2,4) is the post's quadric model. Over `𝔽₂` a point of PG(5,2) is a nonzero vector of `𝔽₂⁶`
  (`GQPoint`: the nonzero `x` with `Q x = 0`), and a line of PG(5,2) is a set `{x, y, x + y}` of
  three points with `x ≠ y`; it lies on the quadric when its three points do (`GQLine`).
* The projective completion of the Euclidean plane is the real projective plane, Mathlib's
  `Projectivization ℝ (Fin 3 → ℝ)`, with the plane embedded as the points `[x : y : 1]`. A line of
  the projective plane is also written as a nonzero vector `ℓ` up to scaling, standing for the line
  `{p | p ⬝ ℓ = 0}`; so the point `p` lies on the line `ℓ` exactly when `p.orthogonal ℓ` (Mathlib's
  `Projectivization.orthogonal`: the dot product vanishes). The line at infinity is `z = 0`, the
  vector `(0, 0, 1)`.
* An extended realization is a pair of injective maps `P` (points) and `L` (lines) into the
  projective plane such that `P p` lies on `L l` exactly when `p ∈ l`: 27 distinct points, 45
  distinct lines, and precisely the prescribed incidences between them. A Euclidean realization is
  one with no point on the line at infinity and no line equal to it; this is exactly a realization
  by points and lines of the plane `ℝ²`, since an affine line is the trace of a projective line
  other than the line at infinity and has the same incidences with the affine points.
* The points lie on a cubic: some nonzero homogeneous cubic form `F` in three variables with real
  coefficients vanishes at all 27 points (evaluated at any representative vector; as `F` is
  homogeneous the choice does not matter). Reducible and singular cubics count. For points of the
  plane this is the same as a nonzero polynomial `f(x, y)` of degree at most 3 vanishing at them
  (take `f = F(x, y, 1)`), and a complex cubic through real points gives a real one (its real or
  imaginary part), so real coefficients lose nothing.

Not formalized: the stronger variant of Question A (whether every realization comes from the
cubic surface construction), Question B (whether some (extended) Euclidean realization has a
Euclidean symmetry group of order at least 3), and the request for literature.
-/

namespace OMA.S_mo_262555

/-- The post's quadratic form `x₀² + x₀x₁ + x₁² + x₂x₃ + x₄x₅` on `𝔽₂⁶`. -/
def Q (x : Fin 6 → ZMod 2) : ZMod 2 :=
  x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 + x 4 * x 5

/-- The 27 points of GQ(2,4): the points of PG(5,2) (nonzero vectors of `𝔽₂⁶`) on the quadric. -/
abbrev GQPoint : Type := {x : Fin 6 → ZMod 2 // x ≠ 0 ∧ Q x = 0}

/-- The 45 lines of GQ(2,4): the lines `{x, y, x + y}` (`x ≠ y`) of PG(5,2) on the quadric. -/
abbrev GQLine : Type :=
  {s : Set (Fin 6 → ZMod 2) // ∃ x y : Fin 6 → ZMod 2, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
    Q x = 0 ∧ Q y = 0 ∧ Q (x + y) = 0 ∧ s = {x, y, x + y}}

/-- The real projective plane, the projective completion of the Euclidean plane. Its elements
serve both as points and (through `Projectivization.orthogonal`) as lines. -/
abbrev RP2 : Type := Projectivization ℝ (Fin 3 → ℝ)

/-- The line at infinity `z = 0`. -/
noncomputable def lineAtInfinity : RP2 :=Projectivization.mk ℝ ![0, 0, 1] (by simp)

/-- An extended Euclidean realization of GQ(2,4): distinct points `P p` and distinct lines `L l`
of the projective plane, with `P p` on `L l` exactly when `p` lies on `l` in GQ(2,4). -/
def IsExtendedRealization (P : GQPoint → RP2) (L : GQLine → RP2) : Prop :=
  Function.Injective P ∧ Function.Injective L ∧
    ∀ p l, (P p).orthogonal (L l) ↔ p.1 ∈ l.1

/-- A Euclidean realization of GQ(2,4): no point on the line at infinity, no line equal to it. -/
def IsEuclideanRealization (P : GQPoint → RP2) (L : GQLine → RP2) : Prop :=
  IsExtendedRealization P L ∧ (∀ p, ¬ (P p).orthogonal lineAtInfinity) ∧
    ∀ l, L l ≠ lineAtInfinity

/-- All the points `P p` lie on a cubic: a nonzero homogeneous cubic form vanishes at them. -/
def LieOnCubic (P : GQPoint → RP2) : Prop :=
  ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.IsHomogeneous 3 ∧
    ∀ p, MvPolynomial.eval (P p).rep F = 0

theorem main :
    (∀ (P : GQPoint → RP2) (L : GQLine → RP2), IsEuclideanRealization P L → LieOnCubic P) ∧
    (∀ (P : GQPoint → RP2) (L : GQLine → RP2), IsExtendedRealization P L → LieOnCubic P) := by
  sorry

end OMA.S_mo_262555
