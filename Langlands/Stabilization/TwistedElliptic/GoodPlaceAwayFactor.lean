import Langlands.Stabilization.TwistedElliptic.TamagawaKernelMatching
import Langlands.Stabilization.TwistedElliptic.SemisimpleCuspidalKernel

/-! # Removing a good finite factor from a fixed cuspidal test -/

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints Automorphic.GroupSchemeFunctions TraceDensity

universe u

/-- At almost every finite place a fixed normalized test with vanishing
translated radical integrals supplies an away factor on every domain,
including after a continuous group identification of the local factor. -/
def GoodPlaceAwayFactorStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left]
    [LocallyOfFiniteType A.X.hom] {d : ℕ} (a : GaugeLevel A d) (hA : IsSemisimple A)
    (f : C_c(AdelicGroupPoints F A, ℂ)), f 1 = 1 → IsAdelicTestFunction F A f →
    (∀ (P : ProperRationalParabolic A) (x y : AdelicGroupPoints F A),
      ∫ n, f (x * (n : AdelicGroupPoints F A) * y)
        ∂properParabolicHaarMeasure F A parabolicDynamic hA.isConnectedReductive P = 0) →
    ∀ᶠ v : FinitePlace F in cofinite,
      ∀ {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
        (i : L ≃ₜ* PlaceGroupPoints F A (.inr v)) (D : Set (AdelicGroupPoints F A)),
        IsFundamentalDomain (rationalSubgroup F A) D (a.m.map Subtype.val) →
        a.IsAwayFactor D ((i.symm : PlaceGroupPoints F A (.inr v) →ₜ* L).comp (atPlace F A (.inr v)))
          ((ofPlaceContinuous F A (.inr v)).comp i)
          (fun x => f (x * (ofPlace F A (.inr v) (atPlace F A (.inr v) x))⁻¹))

end Langlands.Stabilization.TwistedElliptic
