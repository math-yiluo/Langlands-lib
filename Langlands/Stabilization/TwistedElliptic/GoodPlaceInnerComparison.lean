import Langlands.GroupScheme.Rational.QuasiSplitInnerFormBaseChange
import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.Global.AdelicGroupLocalPoints

/-! # Identifying the local groups by trivializing the given inner twist -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global

universe u

/-- The identification of the local groups comes from descent of the specified inner twist.
The point equation uses the direction from the quasi-split model to the given group. -/
def IsInnerPlaceComparison {F : Type u} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} (Q : QuasiSplitInnerForm A)
    (v : FinitePlace F)
    (i : PlaceGroupPoints F A (.inr v) ≃ₜ* PlaceGroupPoints F Q.model (.inr v)) : Prop :=
  ∃ h : (Q.cocycle.baseChangePullback (algebraBaseMap F (FiniteCompletion F v))).IsTrivial,
    ∀ x : PlaceGroupPoints F A (.inr v),
      let K := FiniteCompletion F v
      let e := Q.baseChangeIsoOfTrivial K h
      affinePointsTarget _ e.hom (CommAlgCat.of K K)
          (affinePointsBaseChangeMulEquiv F K K Q.model (i x)) =
        affinePointsBaseChangeMulEquiv F K K A x

/-- At almost every finite place there is a continuous group isomorphism
coming from the given inner twist. -/
def GoodPlaceInnerComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left] (Q : QuasiSplitInnerForm A),
    ∀ᶠ v : FinitePlace F in cofinite,
      ∃ i : PlaceGroupPoints F A (.inr v) ≃ₜ* PlaceGroupPoints F Q.model (.inr v),
        IsInnerPlaceComparison Q v i

end Langlands.Stabilization.TwistedElliptic
