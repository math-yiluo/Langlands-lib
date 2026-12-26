import Langlands.TraceFormula.Local.ArthurWeighted
import Langlands.Endoscopy.TwistedSpaceExamples

/-! # Ordinary conjugation data for the untwisted specialization

For the identity automorphism `θ = 1` of `G`, twisted conjugation `x⁻¹ y θ(x)` is
ordinary conjugation `x⁻¹ y x`, and the differential of `Ad(y) ∘ θ` is the adjoint
action `Ad(y)`. This module records the ordinary objects that the weighted orbital
integrals of Mœglin–Waldspurger II.1.2 specialize to when `θ = 1` and `ω = 1`:
the adjoint action, the ordinary discriminant factor `|D^G(y)|^{1/2}` and the ordinary
orbit function `x ↦ f(x⁻¹ y x)`. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration

universe u v

section Group

variable {Γ : Type v} [Group Γ]

/-- The ordinary orbit function `H x ↦ f(x⁻¹ y x)` on `H \ Γ`, for a subgroup `H` of the
centralizer of `y`. -/
def conjugationOrbit (y : Γ) {H : Subgroup Γ} (h : H ≤ Subgroup.centralizer {y})
    (f : Γ → ℂ) : LeftQuotient H → ℂ :=
  descend H (fun x => f (x⁻¹ * y * x)) (by
    intro c x
    have hc : y * c.val = c.val * y := Subgroup.mem_centralizer_iff.mp (h c.property) y rfl
    have he : (c.val * x)⁻¹ * y * (c.val * x) = x⁻¹ * y * x := by
      rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc y, hc, ← mul_assoc c.val⁻¹,
        ← mul_assoc c.val⁻¹, inv_mul_cancel, one_mul, mul_assoc]
    rw [he])

end Group

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The adjoint action `Ad(y)` of a rational point on the Lie algebra: the differential
at the identity of the inner automorphism `x ↦ y x y⁻¹`. -/
def ordinaryAdjoint [IsAffineHom G.X.hom] (y : rationalPoints G) :
    Module.End F (Additive (lieKernel G F)) :=
  Lie.targetMapLinear (G.innerIso y).hom F

/-- The ordinary discriminant factor `|D^G(y)|_F^{1/2}`: the nonnegative square root of the
normalized absolute value of `det(1 - Ad(y))` on the quotient of the Lie algebra by the
kernel of `1 - Ad(y)`. -/
def ordinarySqrtDiscriminant [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (y : rationalPoints G) : ℂ :=
  sqrtMovingDet (ordinaryAdjoint y)

/-- For the identity automorphism, the twisted centralizer of `y` lies in the ordinary
centralizer of `y`. -/
lemma rationalTwist_refl_centralizer_le (y : rationalPoints G) :
    (rationalTwist (Iso.refl G)).centralizer y ≤ Subgroup.centralizer {y} := by
  intro x hx
  have hx' : x⁻¹ * y * x = y := by
    have h : (rationalTwist (Iso.refl G)).conj x y = y := hx
    simpa [rationalTwist, TwistedSpace.conj, TwistedSpace.ofAut, rationalPoints.mapEquiv,
      rationalPoints.map_apply] using h
  rw [Subgroup.mem_centralizer_iff]
  intro m hm
  rw [Set.mem_singleton_iff.mp hm]
  calc y * x = x * (x⁻¹ * y * x) := by group
    _ = x * y := by rw [hx']

end Langlands.TraceFormula.Local
