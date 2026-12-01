import Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement
import Langlands.TraceFormula.CuspidalCyclicLiftDegreeOne

/-!
# The spectral comparison for the cuspidal cyclic lift in higher degree from the weak lift

The theorem `cuspidalCyclicLiftSpectralComparisonHigherDegreeReduction` proves
`CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement`. The list has one member,
the σ-stable weak lift `T` with its presentation `P`. The global clause is part of the weak lift.
At a split place the isomorphism of the pulled-back component with `π_v` gives the ordinary
trace identity with both constants one. At a place with one place above, the descent trace
identity for `T` gives a twisted identity against the component `π'_v` of a cuspidal `S'` with
`T` as weak base change; the equality of local traces on the weak base-change fibre replaces
`π'_v` by `π_v` on tests with determinants in the norm group. See the paired Markdown.
-/

noncomputable section

universe u uV uW

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

attribute [local instance] liftComparisonRationalAddCommGroup
  liftComparisonContinuousAddCommGroup liftComparisonSmoothAddCommGroup
  liftComparisonFormsAddCommGroup liftComparisonLocalSpaceAddCommGroup



/-- Proof of `CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement`. -/
theorem cuspidalCyclicLiftSpectralComparisonHigherDegreeReduction :
    CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement.{u, uV, uW} := by
  intro hW hDesc hFib K L _ _ _ _ _ _ _ σ l hσ hl hinf r hr S D hS hD v₁ v₂ hne h₁ h₂ hsc₁ hsc₂
  have hW' := hW K L σ l hσ hl hinf r hr S D hS hD v₁ v₂ hne h₁ h₂ hsc₁ hsc₂
  obtain ⟨T, P, hT, hBC, hSat, hSplit, hIrr, hStable, hsc₁', hsc₂'⟩ := hW'
  have hwbc : CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
      T.isoClass S.isoClass :=
    (CuspidalOperatorRealization.IsoClass.isWeakBaseChangeOf_isoClass_iff.{u, u, uV, uW}
      T S).mpr ⟨D, P, hBC⟩
  refine ⟨1, le_rfl, fun _ => T, fun _ => P, fun _ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals beta_reduce
  · exact hT
  · exact hBC
  · exact hSat
  · exact hIrr
  · intro v hv w
    obtain ⟨ε⟩ := hSplit v hv w
    have hx := DegreeOne.split_of_equiv v w (D.localComponent v) (P.localComponent w.1) (hD v) ε
    obtain ⟨hπ, hTa, hirr, heq⟩ := hx
    refine ⟨hπ, fun _ => hTa, fun _ => hirr, fun _ => 1, 1, one_ne_zero, fun μ _ f => ?_⟩
    simpa only [Fin.sum_univ_one, one_mul] using heq μ f
  · intro v w hw
    have hx := hDesc K L σ l hσ hinf v w hw v₁ v₂ hne h₁ h₂ r T P hT hStable hsc₁' hsc₂'
      (hIrr w.1).1 (hIrr w.1).2
    obtain ⟨S', D', -, hwbc', hI', -, hx'⟩ := hx
    obtain ⟨hπ', hP, A, c, hc, hid⟩ := hx'
    refine ⟨(hD v).2, fun _ => hP, fun _ => A, fun _ => 1, c, hc, ?_⟩
    intro μF _ μE _ φ f hconc hφ hf hdet
    have hfib := hFib K L σ l hσ r T S S' hwbc hwbc' D D' v (hD v).1 hI' (hD v).2 hπ' μF f hdet
    have hid' := hid μF μE φ f hconc hφ hf hdet
    rw [Fin.sum_univ_one, one_mul]
    refine hid'.trans ?_
    with_reducible_and_instances exact congrArg (c * ·) hfib.symm

end Langlands.TraceFormula
