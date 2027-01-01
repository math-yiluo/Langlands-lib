import Langlands.Analysis.OperatorIdeals
import Langlands.Automorphic.GroupSchemeParabolicMeasure
import Langlands.Global.AdelicLocalFinitenessStatement
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # Trace class for cuspidal rational kernels on fundamental domains -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints Automorphic.GroupSchemeFunctions Analysis.OperatorIdeals

universe u

/-- A smooth adelic test with vanishing integrals on all two-sided translates
of proper rational parabolic radicals gives a trace-class kernel on any
fundamental domain, with any Haar normalization. -/
def SemisimpleCuspidalKernelStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left]
    [LocallyOfFiniteType A.X.hom] (hA : IsSemisimple A)
    (m : Measure (AdelicGroupPoints F A)) [m.IsHaarMeasure]
    (D : Set (AdelicGroupPoints F A)), IsFundamentalDomain (rationalSubgroup F A) D m →
    ∀ (f : C_c(AdelicGroupPoints F A, ℂ)), IsAdelicTestFunction F A f →
      (∀ (P : ProperRationalParabolic A) (x y : AdelicGroupPoints F A),
        ∫ n, f (x * (n : AdelicGroupPoints F A) * y)
          ∂properParabolicHaarMeasure F A parabolicDynamic hA.isConnectedReductive P = 0) →
      let dm := m.restrict D
      ∀ T : Lp ℂ 2 dm →L[ℂ] Lp ℂ 2 dm,
        (∀ φ : Lp ℂ 2 dm, (T φ : AdelicGroupPoints F A → ℂ) =ᵐ[dm] fun x =>
          ∫ y, (∑' q : rationalSubgroup F A, f (x⁻¹ * q.val * y)) * φ y ∂dm) →
        IsTraceClass T

end Langlands.Stabilization.TwistedElliptic
