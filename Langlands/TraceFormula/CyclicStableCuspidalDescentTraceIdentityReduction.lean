import Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityReductionStatement
import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.BaseChange.RegularNormTraceIdentity
import Langlands.BaseChange.TwistedCharacterRegularValuesReduction
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor

/-!
# Proof of the reduction of the stable cuspidal descent with a trace identity

The spectral comparison at `v`, the equality of traces on norm determinants in a fibre of
weak base change, and the nonvanishing of twisted traces on the σ-regular set imply
`Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityStatement`. The proof applies
the local trace-sum lemma to the family given by the spectral comparison. It identifies the
cyclic scalar extension and uses the unique place above `v` to pull back irreducibility to the
group over the completed tensor algebra.
-/

noncomputable section

universe uF uE uV uW

namespace Langlands.TraceFormula

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

attribute [local instance] stableComparisonRationalAddCommGroup
  stableComparisonContinuousAddCommGroup stableComparisonSmoothAddCommGroup
  stableComparisonFormsAddCommGroup stableComparisonLocalSpaceAddCommGroup

set_option maxHeartbeats 1000000 in
/-- **Proof of the reduction.** The spectral comparison at `v`, the equality of local traces on
norm determinants in a fibre of weak base change and the nonvanishing of twisted traces on the
σ-regular set imply the descent with a trace identity at `v`. -/
theorem cyclicStableCuspidalDescentTraceIdentity_of_reduction :
    CyclicStableCuspidalDescentTraceIdentityReductionStatement.{uF, uE, uV, uW} := by
  intro hP1 hP2 hNV F E _ _ _ _ _ _ _ σ l hσ hinf v w hw v₁ v₂ hv hv₁ hv₂ r T P hT hstable
    hsc₁ hsc₂ hirr hadm
  have hP1' := hP1 F E σ l hσ hinf v w hw v₁ v₂ hv hv₁ hv₂ r T P hT hstable hsc₁ hsc₂ hirr hadm
  obtain ⟨k, S, D, hSD, hrest⟩ := hP1'
  let : ValuativeRel (v.adicCompletion F) := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    (CompletionPadic.topologicalData v).localField
  let : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
    moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
  have : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
  have := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion F) (r + 1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology (v.adicCompletion F) (r + 1)
  have := generalLinear_t2Space_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  have := generalLinear_secondCountableTopology_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  let : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  obtain ⟨hπ, hPV, A, a, μF₀, hμF₀, μE₀, hμE₀, hid⟩ := hrest
  let σv : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F] (v.adicCompletion F ⊗[F] E) :=
    Algebra.TensorProduct.congr AlgEquiv.refl σ
  have hσv : IsCyclicAlgebra σv l :=
    cyclicAlgebraBaseChange F E (v.adicCompletion F) σ l hσ
  have hirrV := isIrreducible_uniquePlace_comp w hw (P.localComponent w.1).representation hirr
  have hNV' := hNV (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) σv l (r + 1) hσv
    (W := (P.localComponent w.1).Space)
  have hNV'' := hNV' _ hPV hirrV A
  obtain ⟨φ₀, hφ₀, hne⟩ := @hNV'' μE₀ hμE₀
  have hB := exists_traceIdentity_const hσv _ hPV A.toLinearMap
    (fun i => ((D i).localComponent v).representation) hπ a μF₀ hμF₀ μE₀ hμE₀
    hid
    (fun i j => hP2 F E σ l hσ r T (S i) (S j) (hSD i).2.1 (hSD j).2.1 (D i) (D j) v
      (hSD i).2.2.1 (hSD j).2.2.1 (hπ i) (hπ j)) ⟨φ₀, hφ₀, hne⟩
  exact hB.elim fun i₀ h => h.elim fun c h' =>
    ⟨S i₀, D i₀, (hSD i₀).1, (hSD i₀).2.1, (hSD i₀).2.2.1, (hSD i₀).2.2.2, hπ i₀, hPV, A, c,
      h'.1, h'.2⟩

end Langlands.TraceFormula
