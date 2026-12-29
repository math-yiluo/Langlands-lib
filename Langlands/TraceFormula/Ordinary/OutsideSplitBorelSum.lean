import Langlands.TraceFormula.Ordinary.OutsideSplitBorel

/-! # Outside spectral sums for the adelic upper Borel -/

noncomputable section

open MeasureTheory Langlands.GMFamily Langlands.Global Langlands.CompactIwasawa
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper

open InducingKernel OutsideSplitting

universe w

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)
  (f : C.ordinary.space)
  (du : Measure (testChart F C hC).U) (dk : Measure (testChart F C hC).K)
  [IsFiniteMeasureOnCompacts du] [IsFiniteMeasure dk]

theorem smooth_test :
    IsAdelicSmoothFunction F (group F)
      (descend (testChart F C hC) (adelicTest C f) du dk (density F)) :=
  smooth_descend_ordinary (reductive_ambient F).smoothDimension_spec
    (reductive F).smoothDimension_spec (testChart F C hC) (diagonal F) du dk
    (generator F) 1 C f (testChart_embed F C hC)

section Rational

variable (A : TestCompacts ℚ (ambientGroup ℚ)) (hA : IsMaximalCompact A.K)
  (a : A.ordinary.space)
  (dU : Measure (testChart ℚ A hA).U) (dK : Measure (testChart ℚ A hA).K)
  [IsFiniteMeasureOnCompacts dU] [IsFiniteMeasure dK] [SFinite dU]
  (D : DiscreteComponent.{w} ℚ (group ℚ)) {L : Submodule ℝ ℝ}
  (ν : Measure ↥(axis ⊓ Lᗮ)) [ν.IsAddHaarMeasure] {V T : Finset (FinitePlace ℚ)}

/-- Outside contribution of a radius and discrete class, with weight `r`. -/
def term (r : ∀ t : ℝ, D.support t → ↥(axis ⊓ Lᗮ) → ℂ)
    (p : Σ t : ℝ, D.support t) (x : ↥(axis ⊓ Lᗮ)) : ℂ :=
  inducedTerm (testChart ℚ A hA) A a dU dK (density ℚ) D r p x

theorem term_absolute (V : Finset (FinitePlace ℚ)) (hL : L ∈ leviSpaces roots axis) :
    let z := term A hA a dU dK D (fun t => radiusWeight D t V L)
    Summable (fun p => ∫ x, ‖z p x‖ ∂ν) ∧ Integrable (fun x => ∑' p, z p x) ν ∧
      (∫ x, ∑' p, z p x ∂ν) = ∑' p, ∫ x, z p x ∂ν :=
  inducedTerm_absolute (testChart ℚ A hA) A a dU dK (density ℚ) D ν
    (testChart_infinite ℚ A hA) (smooth_test ℚ A hA a dU dK) V hL

theorem change_absolute (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    {M B : Submodule ℝ ℝ} (hm : M ∈ leviSpaces (subsystem roots L) axis)
    (hb : B ∈ leviSpaces (subsystem roots L) axis) :
    let z := term A hA a dU dK D (fun t => changeWeight D t V T L M B)
    Summable (fun p => ∫ x, ‖z p x‖ ∂ν) ∧ Integrable (fun x => ∑' p, z p x) ν ∧
      (∫ x, ∑' p, z p x ∂ν) = ∑' p, ∫ x, z p x ∂ν :=
  inducedChange_absolute (testChart ℚ A hA) A a dU dK (density ℚ) D ν
    (testChart_infinite ℚ A hA) (smooth_test ℚ A hA a dU dK) i hL hm hb

theorem term_split (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis) :
    (∑' p, ∫ x, term A hA a dU dK D (fun t => radiusWeight D t V L) p x ∂ν) =
      ∑ M ∈ leviSpaces (subsystem roots L) axis, ∑ B ∈ leviSpaces (subsystem roots L) axis,
        ∑' p, ∫ x, term A hA a dU dK D (fun t => changeWeight D t V T L M B) p x ∂ν :=
  inducedTerm_split (testChart ℚ A hA) A a dU dK (density ℚ) D ν
    (testChart_infinite ℚ A hA) (smooth_test ℚ A hA a dU dK) i hL

end Rational

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
