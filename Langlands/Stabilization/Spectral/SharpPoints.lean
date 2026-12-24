import Langlands.Stabilization.TwistedElliptic.StableConjugacy
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Mathlib.GroupTheory.Subgroup.Center

/-! # Rational points of the twisted analogue of the adjoint group -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open GroupScheme TwistedElliptic

universe u

namespace Sharp

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (θ : G ≅ G)

/-- The geometric points of `Z(G)^θ`. -/
def fixedCenter : Subgroup (Geom G) where
  carrier := {z | z ∈ Subgroup.center (Geom G) ∧ G.affinePointsTarget θ.hom _ z = z}
  one_mem' := ⟨one_mem _, map_one _⟩
  mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by rw [map_mul, hx.2, hy.2]⟩
  inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [map_inv, hx.2]⟩

instance : (fixedCenter θ).Normal := Subgroup.normal_of_le_center fun _ hz => hz.1

abbrev quotient := QuotientGroup.mk' (fixedCenter θ)

/-- Lifts whose cosets modulo `Z(G)^θ` are Galois fixed. -/
def lifts : Subgroup (Geom G) where
  carrier := {x | ∀ σ : Gal F, quotient θ (σ • x) = quotient θ x}
  one_mem' σ := by rw [smul_one]
  mul_mem' := fun {x y} hx hy σ => by rw [smul_mul', map_mul, hx σ, hy σ, map_mul]
  inv_mem' := fun {x} hx σ => by rw [smul_inv', map_inv, hx σ, map_inv]

/-- `G♯(F)`, taking rational points after the central quotient. -/
abbrev Points := ↥((lifts θ).map (quotient θ))

/-- The map from `G(F)` to `G♯(F)`. -/
def rational : rationalPoints G →* Points θ where
  toFun p := ⟨quotient θ (geometricPoint p), geometricPoint p, fun σ =>
    congrArg (quotient θ) (GaloisPoint.conjugate_extend F (AlgebraicClosure F) G σ _), rfl⟩
  map_one' := Subtype.ext (by simp only [TwistedElliptic.geometricPoint, map_one]; rfl)
  map_mul' x y := Subtype.ext (by simp only [TwistedElliptic.geometricPoint, map_mul]; rfl)

/-- The right action `γ ↦ x⁻¹ γ θ(x)` in a rational chart. -/
def Conjugates (a : Points θ) (p q : rationalPoints G) : Prop :=
  ∀ x : Geom G, quotient θ x = a.val → endpoint θ p x = geometricPoint q

end Sharp

/-- Rationality and independence of lifts in the sharp action, and the
commutativity obstruction killed by passage to the rational image. -/
def SharpPointsStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] (θ : G ≅ G),
    (∀ a : Sharp.Points θ, ∀ p, ∃! q, Sharp.Conjugates θ a p q) ∧
    (∀ p, Sharp.Conjugates θ 1 p p) ∧
    (∀ (a b : Sharp.Points θ) p q r, Sharp.Conjugates θ a p q → Sharp.Conjugates θ b q r →
      Sharp.Conjugates θ (a * b) p r) ∧
    (∀ a b : Sharp.Points θ, a * b * a⁻¹ * b⁻¹ ∈ (Sharp.rational θ).range)

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpPointsStatement
