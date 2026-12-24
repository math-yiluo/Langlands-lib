import Langlands.Stabilization.Vanishing.RelativeComparison

/-! # Cancelling the intermediate cochain and projecting to the Levi frame -/

noncomputable section
open Langlands.Endoscopy Langlands.Endoscopy.TwistedConjugacy
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.StableOrbit

namespace Langlands.Stabilization.Vanishing

universe u v
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {X Y W : TorusLeg Γ}
  {a : RelativeInvariant X Y} {b : RelativeInvariant Y W} {c : RelativeInvariant X W}

namespace TripleInvariant

variable (d : TripleInvariant a b c)

/-- The image of the three lifted dual points in the dual of the triple
quotient. It is Galois fixed because the three Galois differences die there. -/
def dualPoint : fixedGroup Γ d.U.dual :=
  ⟨d.lift (X.k, Y.k, W.k), fun σ => by
    rw [← d.equiv]
    apply div_eq_one.mp
    rw [← map_div]
    exact d.diagonal σ⟩

/-- In the triple quotient the image of the third class is the product of the
images of the first two: the middle cochain cancels pointwise. -/
theorem composeClasses :
    mapContinuousH1Hom d.k.push d.k.equiv c.invClass =
    mapContinuousH1Hom d.i.push d.i.equiv a.invClass *
      mapContinuousH1Hom d.j.push d.j.equiv b.invClass := by
  apply Subtype.ext
  change Quotient.mk _ (mapCocycle d.k.push d.k.equiv c.cocycle) = Quotient.mk _
    (mulCocycle (mapCocycle d.i.push d.i.equiv a.cocycle) (mapCocycle d.j.push d.j.equiv b.cocycle))
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  simp only [mapCocycle, mulCocycle, a.represents, b.represents, c.represents, map_mul, map_inv,
    d.left, d.middle, d.right]
  group

include d in
/-- Transitivity of the relative pairings at the mixed point (9.11). -/
theorem transitivity : c.value = a.value * b.value := by
  obtain ⟨ha, hb, hc⟩ := d.restrict d.dualPoint rfl
  have e₁ : a.point = d.i.pull d.dualPoint := Subtype.ext (a.point_eq.trans ha.symm)
  have e₂ : b.point = d.j.pull d.dualPoint := Subtype.ext (b.point_eq.trans hb.symm)
  have e₃ : c.point = d.k.pull d.dualPoint := Subtype.ext (c.point_eq.trans hc.symm)
  unfold RelativeInvariant.value
  rw [e₁, e₂, e₃, d.i.natural, d.j.natural, d.k.natural, d.composeClasses, map_mul,
    MonoidHom.mul_apply]

end TripleInvariant

variable {Z : Type v} [CommGroup Z] (p : AdjointProjection c Z) (f : FramePairing p)

/-- The image of the third class in the first adjoint torus is the inverse of
the class of the projected first cochain. -/
theorem AdjointProjection.first : mapContinuousH1Hom p.proj.push p.proj.equiv c.invClass =
    (lcClass p.v p.continuous)⁻¹ := by
  apply Subtype.ext
  change Quotient.mk _ (mapCocycle p.proj.push p.proj.equiv c.cocycle) =
    Quotient.mk _ (invCocycle p.v)
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  simp only [mapCocycle, invCocycle, c.represents, map_mul, map_inv, p.left, p.right,
    p.represents, mul_one]

/-- The class of the projected first cochain maps to the frame class in the
adjoint Levi, with `h⁻¹` as the witness of cohomology. -/
theorem FramePairing.frameClass :
    mapContinuousH1 f.incl f.equiv (lcClass p.v p.continuous) = lcClass f.u f.continuous := by
  symm
  apply Subtype.ext
  change Quotient.mk _ f.u = Quotient.mk _ (mapCocycle f.incl f.equiv p.v)
  apply Quotient.sound
  refine ⟨f.h⁻¹, fun σ => ?_⟩
  change f.incl (p.v.val σ) = _
  rw [f.change, inv_inv, smul_inv']

/-- Proof of `RelativeComparisonStatement`. -/
theorem relativeComparison {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {X Y W : TorusLeg Γ} (a : RelativeInvariant X Y) (b : RelativeInvariant Y W)
    (c : RelativeInvariant X W) (d : TripleInvariant a b c) {Z : Type v} [CommGroup Z]
    (p : AdjointProjection c Z) (f : FramePairing p) :
    RelativeComparisonStatement a b c d p f := by
  refine ⟨d.transitivity, f.frameClass p, ?_⟩
  intro z t ht
  have he : t = c.point * p.proj.pull (p.zT z) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, c.point_eq, p.embed, ← map_mul]
    simpa only [AdjointProjection.Shift, Prod.mk_mul_mk, mul_one] using ht
  rw [he, map_mul, p.proj.natural, p.first, map_inv, MonoidHom.inv_apply, f.natural,
    f.frameClass p]
  change c.value * _ = _
  rw [d.transitivity]
  ac_rfl

end Langlands.Stabilization.Vanishing
