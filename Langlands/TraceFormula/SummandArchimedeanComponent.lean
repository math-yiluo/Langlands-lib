import Langlands.TraceFormula.SummandFactorization
import Langlands.TraceFormula.ArchimedeanComponentTransport

/-!
# The archimedean component of a summand as a representation of `GL_n(F ⊗ ℝ)`

Let `P` be an irreducible summand of `L²([G])` with factorization data `D`
(`SummandFactorization`) and let `einf : G(F ⊗ ℝ) ≃ₜ* GL_n(F ⊗ ℝ)` be an isomorphism of
topological groups. The archimedean component `D.σ` becomes an irreducible unitary
representation `D.archimedeanTransport einf` of `GL_n(F ⊗ ℝ)`; its integrated operator at a
smooth compactly supported test function `f`, for the image of the Haar measure of `G(F ⊗ ℝ)`,
is the integrated operator `D.archimedeanOperator einf f` of `D.σ` at `f ∘ einf`; and this
operator is of trace class by Harish-Chandra's theorem, taken as a hypothesis. See the paired
Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.ArchimedeanGL
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G}
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  {U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v)))}
  {μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints F G)} [μinf.IsHaarMeasure]
  {n : ℕ} (einf : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGL F n)
  {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))} [CompleteSpace P]
  (D : SummandFactorization hG U hU μp μinf P)

namespace SummandFactorization

/-- The archimedean component of the summand, as a representation of `GL_n(F ⊗ ℝ)` through
the chart `einf`. -/
def archimedeanTransport : InfiniteAdelicGL F n →* (D.H →L[ℂ] D.H) :=
  ArchimedeanUnitary.transport einf D.σ

omit [μinf.IsHaarMeasure] in
theorem isIrreducibleUnitaryRepresentation_archimedeanTransport :
    ArchimedeanUnitary.IsIrreducibleUnitaryRepresentation (D.archimedeanTransport einf) :=
  ArchimedeanUnitary.isIrreducibleUnitaryRepresentation_transport einf D.σ D.continuous_σ
    D.norm_σ D.irreducible_σ

/-- The integrated operator of the archimedean component at the pullback `f ∘ einf` of a
smooth compactly supported test function on `GL_n(F ⊗ ℝ)`. -/
def archimedeanOperator (f : SmoothCompactKernel F n) : D.H →L[ℂ] D.H :=
  Langlands.Analysis.integratedIsometricAction μinf D.σ D.norm_σ D.measurable_σ
    (fun x => f.val.val (einf x))
    (ArchimedeanUnitary.integrable_smoothCompactKernel_comp einf μinf f)

variable [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]

/-- `D.archimedeanOperator einf f` is the integrated operator at `f` of the transported
archimedean component, for the image measure. -/
theorem isIntegratedOperator_archimedeanOperator (f : SmoothCompactKernel F n) :
    ArchimedeanUnitary.IsIntegratedOperator (μinf.map einf) (D.archimedeanTransport einf) f
      (D.archimedeanOperator einf f) :=
  ArchimedeanUnitary.isIntegratedOperator_transport einf μinf D.σ D.norm_σ D.measurable_σ f _

/-- The operator of the archimedean component at a smooth compactly supported test function
is of trace class, by Harish-Chandra's trace class theorem for `GL_n(F ⊗ ℝ)`. -/
theorem isTraceClass_archimedeanOperator
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0}) (f : SmoothCompactKernel F n) :
    IsTraceClass (D.archimedeanOperator einf f) := by
  obtain ⟨B, hB, hBtc⟩ := htc F n (μinf.map einf) D.H (D.archimedeanTransport einf)
    (D.isIrreducibleUnitaryRepresentation_archimedeanTransport einf) f
  have h : D.archimedeanOperator einf f = B :=
    ContinuousLinearMap.ext fun x =>
      (D.isIntegratedOperator_archimedeanOperator einf f x).trans (hB x).symm
  rw [h]
  exact hBtc

omit [μinf.IsHaarMeasure] [MeasurableSpace (InfiniteAdelicGL F n)]
  [BorelSpace (InfiniteAdelicGL F n)] in
/-- The archimedean component is unitarily equivalent to itself. -/
theorem unitarilyEquivalent_archimedeanTransport_refl :
    ArchimedeanUnitary.UnitarilyEquivalent (D.archimedeanTransport einf)
      (D.archimedeanTransport einf) :=
  ⟨LinearIsometryEquiv.refl ℂ D.H, fun _ _ => rfl⟩

end SummandFactorization

end Langlands.TraceFormula
