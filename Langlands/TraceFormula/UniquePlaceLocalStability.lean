import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.Automorphic.LocalArithmeticTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.CompactCoefficient.GroupTransport

/-!
# Local stability at a place with one place above

`CyclicUniquePlaceLocalStabilityStatement`: in the setting of
`CyclicStableCuspidalSpectralComparisonStatement`, at a finite place `v` of `F` with a single
place `w` of `E` above it, the local component `Π_w` of a presentation of a `σ`-stable cusp,
viewed on `GL_{r+1}(F_v ⊗_F E)` through the `w`-component of `finiteTensorMap v` (`PiV`), is
irreducible, admissible and `σv`-stable, `σv = id ⊗ σ`. The theorem
`cyclicUniquePlaceLocalStability` proves it. See the paired Markdown.
-/

noncomputable section

universe uF uE uW

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

/-- **Local stability at a place with one place above.** Let `E/F` be a cyclic extension of
number fields with generator `σ` of degree `l` (`IsCyclicAlgebra σ l`), both adele quotients
being compact, `v` a finite place of `F` with a single place `w` of `E` above it, `T` a
cuspidal operator realization of `GL_{r+1}` over `E` with `σ`-stable class and `P` a spectral
presentation of `T` whose local component `Π_w` at `w` is irreducible and admissible. Give
`F_v ⊗_F E` its module topology, let `σv = id ⊗ σ` and let `PiV` be `Π_w` viewed as a
representation of `GL_{r+1}(F_v ⊗_F E)` through the `w`-component of `finiteTensorMap v`.
Then `PiV` is irreducible, admissible and `σv`-stable: it has a σv-intertwiner. -/
def CyclicUniquePlaceLocalStabilityStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w' : FinitePlacesAbove E v, w' = w) →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization E r)
      (P : CuspidalSpectralPresentation.{uE, uW} T),
      T.isoClass.IsGaloisStable σ →
      (P.localComponent w.1).IsIrreducible → (P.localComponent w.1).IsAdmissible →
      letI : ValuativeRel (v.adicCompletion F) :=
        (CompletionPadic.topologicalData v).valuativeRel
      haveI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
        (CompletionPadic.topologicalData v).localField
      letI : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
        moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
      haveI : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
      haveI : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
        IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
      haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) (r + 1)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) (r + 1)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (v.adicCompletion F) (r + 1)
      haveI := generalLinear_t2Space_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      let σv : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F]
          (v.adicCompletion F ⊗[F] E) :=
        Algebra.TensorProduct.congr AlgEquiv.refl σ
      let PiV : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))
          (P.localComponent w.1).Space :=
        (P.localComponent w.1).representation.comp
          (Matrix.GeneralLinearGroup.map
            ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
              (finiteTensorMap v).toRingHom))
      Representation.IsIrreducible PiV ∧ Langlands.IsAdmissible PiV ∧
        Nonempty (SigmaIntertwiner σv (r + 1) PiV)

set_option linter.style.haveILetI false in
/-- Proof of `CyclicUniquePlaceLocalStabilityStatement`. -/
theorem cyclicUniquePlaceLocalStability :
    CyclicUniquePlaceLocalStabilityStatement.{uF, uE, uW} := by
  intro F E _ _ _ _ _ _ _ σ l hσ v w hw r T P hst hPi hPa
  letI : ValuativeRel (v.adicCompletion F) := (CompletionPadic.topologicalData v).valuativeRel
  haveI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    (CompletionPadic.topologicalData v).localField
  letI : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
    moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
  haveI : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
  intro σv PiV
  haveI : IsGalois F E := hσ.isGalois
  let ρw := (P.localComponent w.1).representation
  -- `F_v ⊗_F E ≃ E_w` and the induced isomorphism of general linear groups
  let ψ := uniquePlaceTensorEquiv w hw
  let c : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E) ≃ₜ*
      GeneralLinear (r + 1) (w.1.adicCompletion E) :=
    BaseChange.generalLinearRingEquiv ψ.toRingEquiv (continuous_uniquePlaceTensorEquiv w hw)
      (continuous_uniquePlaceTensorEquiv_symm w hw)
  have hcg : ∀ g, Matrix.GeneralLinearGroup.map
      ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
        (finiteTensorMap v).toRingHom) g = c g :=
    fun g => Matrix.GeneralLinearGroup.ext fun i j => rfl
  have hPiV : PiV = ρw.comp c.toMonoidHom := by
    ext g : 1
    exact congrArg ρw (hcg g)
  -- `σv` corresponds to the extension `τ` of `σ` to `E_w`
  let τ := uniquePlaceCompletionAutEquiv w hw σ
  have hcσ : ∀ g, c (entrywiseAut σv (r + 1) g) = entrywiseAut τ (r + 1) (c g) :=
    fun g => Matrix.GeneralLinearGroup.ext fun i j => uniquePlaceTensorEquiv_congr w hw σ (g i j)
  have hinv : ∀ x, entrywiseAut τ⁻¹ (r + 1) (entrywiseAut τ (r + 1) x) = x := fun x => by
    rw [← entrywiseAut_mul_apply, inv_mul_cancel, entrywiseAut_one_apply]
  obtain ⟨X⟩ := CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_galoisConjugate
    w P P hw σ hst hPi hPi
  rw [hPiV]
  refine ⟨(isIrreducible_comp_continuousMulEquiv_iff ρw c).mpr hPi,
    isAdmissible_comp_continuousMulEquiv ρw c hPa,
    ⟨Representation.Equiv.mk X.toLinearEquiv fun g => ?_⟩⟩
  have hX : X.toLinearMap ∘ₗ ρw (entrywiseAut τ⁻¹ (r + 1) (entrywiseAut τ (r + 1) (c g))) =
      ρw (entrywiseAut τ (r + 1) (c g)) ∘ₗ X.toLinearMap :=
    X.isIntertwining' (entrywiseAut τ (r + 1) (c g))
  have e1 : ρw (c g) = ρw (entrywiseAut τ⁻¹ (r + 1) (entrywiseAut τ (r + 1) (c g))) :=
    congrArg ρw (hinv (c g)).symm
  have e2 : ρw (c (entrywiseAut σv (r + 1) g)) = ρw (entrywiseAut τ (r + 1) (c g)) :=
    congrArg ρw (hcσ g)
  show X.toLinearMap ∘ₗ ρw (c g) = ρw (c (entrywiseAut σv (r + 1) g)) ∘ₗ X.toLinearMap
  exact (congrArg (X.toLinearMap ∘ₗ ·) e1).trans
    (hX.trans (congrArg (· ∘ₗ X.toLinearMap) e2.symm))

end Langlands.TraceFormula
