import Langlands.TraceFormula.Ordinary.WeightedCharacter.MaximalAxis
import Langlands.Representation.Plancherel.RationalParameterTopology

/-! # Real coordinates on the full space of unitary twists -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

attribute [local instance] fixedPoleTopology

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (H : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] (hH : IsConnectedReductive H)

/-- Coordinates in the basis of the actual valuation image. -/
abbrev GalleryParameter := Fin (rationalImageRank H) → ℝ

/-- The imaginary functional whose imaginary part has the given coordinates. -/
def galleryDirection : GalleryParameter H ≃+ rationalImageImaginaryParameters H :=
  (rationalImageRealParameterCoordinates H hH).symm.toAddEquiv.trans
    (rationalImageImaginaryParameterEquiv H)

/-- The real linear form obtained by evaluating on a lattice vector. -/
def galleryCoordinate (k : Additive (rationalDiscreteValuationImage H)) :
    GalleryParameter H →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (rationalImageRealParameterCoordinates H hH).symm x k
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }

/-- The unitary family based at a fixed unitary character. -/
def galleryUnitary (z : unitaryUnramifiedCharacters (fun a => (rationalNormCharacters H a).toMul))
    (x : GalleryParameter H) := unitaryTwist H z (galleryDirection H hH x) 1

end

/-- The real parameters cover the torus openly. Regular functions pull back
to analytic functions with dense open nonzero locus if nonzero. -/
def GalleryParametersStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] (hH : IsConnectedReductive H)
    (z : unitaryUnramifiedCharacters (fun a => (rationalNormCharacters H a).toMul)),
    let f := galleryUnitary H hH z
    let Z := unitaryToUnramified H ∘ f
    IsOpenQuotientMap f ∧ f 0 = z ∧
    (∀ k x, galleryCoordinate H hH k x = ((galleryDirection H hH x).val k).im) ∧
    (∀ g, AnalyticOnNhd ℝ (fun x => unramifiedEvaluation _ g (Z x)) Set.univ) ∧
    ∀ b : unramifiedRegularFunctions (fun a => (rationalNormCharacters H a).toMul),
      AnalyticOnNhd ℝ (fun x => b.val (Z x)) Set.univ ∧
        (b ≠ 0 → Dense {x | b.val (Z x) ≠ 0} ∧ IsOpen {x | b.val (Z x) ≠ 0})


end Langlands.TraceFormula.Ordinary.WeightedCharacter
