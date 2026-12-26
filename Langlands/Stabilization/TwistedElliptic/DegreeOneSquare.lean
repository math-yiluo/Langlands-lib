import Langlands.Stabilization.TwistedElliptic.ProjectionDual
import Langlands.Stabilization.TwistedElliptic.OverlapIndex

/-! # From naturality on adelic classes to the degree-one index -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.RelativeCentre

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
open Endoscopy.LocalDuality CentralDifference GroupScheme Global Centralizer

universe u v w

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] connectedComponent_normal

private def quotientRange {H X Y : Type*} [CommGroup H] [CommGroup X] [CommGroup Y]
    (K : Subgroup H) (e : H ≃* X) (f : X →* Y)
    (h : ∀ x, x ∈ K ↔ f (e x) = 1) : H ⧸ K ≃* f.range := by
  let g := f.rangeRestrict.comp e.toMonoidHom
  have hk : K = g.ker := by
    ext x
    rw [h, MonoidHom.mem_ker]
    exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  exact (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective g
      (f.rangeRestrict_surjective.comp e.surjective))

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  (A : GlobalData F D) {G : GroupScheme (Spec (CommRingCat.of F))}

section

variable {I : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- Comparison maps on the two shifted complexes. Exactness at the pair
is needed only for classes coming from the ambient complex. -/
structure DegreeOneSquare where
  ambient : R.AmbientClassH1 ≃* Multiplicative (TorsionCoinvariants A.G.ρ)
  pair : R.shiftedPair.H0 →* Multiplicative (TorsionCoinvariants (relative A).toRepresentation)
  commutes : ∀ x, pair (R.ambientToPair.onH0 x) = onTorsion A (ambient x)
  pair_zero : ∀ x, pair (R.ambientToPair.onH0 x) = 1 ↔
    R.ambientToPair.onH0 x ∈ R.coverToPair.onH0.range

variable {A R} (s : DegreeOneSquare A R)

include s in
theorem DegreeOneSquare.stable_iff (x : R.AmbientClassH1) :
    x ∈ R.shiftedInclusion.onH0.range ↔ onTorsion A (s.ambient x) = 1 := by
  rw [← R.degreeOneMap_ker, MonoidHom.mem_ker, ← s.commutes, s.pair_zero]
  exact QuotientGroup.eq_one_iff _

/-- The isomorphism on the obstruction itself, before finite self-duality. -/
def DegreeOneSquare.cokernelEquiv : R.DegreeOneCokernel ≃* (onTorsion A).range :=
  quotientRange (H := R.AmbientClassH1) R.shiftedInclusion.onH0.range
    s.ambient (onTorsion A) s.stable_iff

theorem DegreeOneSquare.cokernelEquiv_mk (x : R.AmbientClassH1) :
    (s.cokernelEquiv (QuotientGroup.mk x)).val = onTorsion A (s.ambient x) := rfl

/-- The bijection between the image on components and the degree-one
cokernel in the resolution. -/
def degreeOneComparison (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual)
    (sq : DegreeOneSquare A R) : (projection D).range ≃ R.DegreeOneCokernel :=
  (projectionImage A hL hT).trans sq.cokernelEquiv.symm.toEquiv

end

variable {θ : G ≅ G} {hG : IsConnectedReductive G}
  {E : Type v} [AddCommGroup E] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Assemble the restriction indices from the period diagram and the
comparison square on classes. -/
def restrictionIndices (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual)
    (e : rationalCharacters G ≃ₗ[ℤ] Module.Dual ℤ A.G.splitLattice)
    (he : ∀ χ x, e (characterRestrict θ.hom χ) x = e χ (A.θ x))
    (hs : SplitCentreStatement.{0}) (hm : SplitMeasureStatement.{0})
    (M : EllipticMeasures hG θ) (hr : SplitRegular θ)
    (p : EllipticPoint hG θ) (R : Kappa.Resolution p)
    (P : TorusPeriods (restrictCoinvariants hG θ p.val) D E) (B : SplitPeriods P V)
    (sq : DegreeOneSquare A R) :
    RestrictionIndices p R D (CentralComponents (fixedG L)) :=
  restrictionIndicesOfPeriods A hL hT e he hs hm M hr p R P B (degreeOneComparison hL hT sq)

end Langlands.Stabilization.TwistedElliptic.RelativeCentre
