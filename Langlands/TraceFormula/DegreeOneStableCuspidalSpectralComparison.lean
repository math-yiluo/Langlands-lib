import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement
import Langlands.BaseChange.DegreeOneLocalCharacterComparison
import Langlands.Automorphic.DegreeOneCuspidalDescent
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.BaseChange.TwistedCharacter.Basic

/-!
# The spectral comparison at a place with one place above in degree one

`CyclicStableCuspidalSpectralComparisonDegreeOneStatement` states that the conclusion of
`CyclicStableCuspidalSpectralComparisonStatement` (Arthur–Clozel 1989, Chapter 1, §6.3(b),
identity (6.5)) holds in extension degree `l = 1`.
`cyclicStableCuspidalSpectralComparisonDegreeOne` proves it, using the local character
comparison in degree one, `Langlands.BaseChange.degreeOneLocalCharacterComparison`. Only the hypotheses used in
degree one are kept: unitary central character of `T`, and irreducibility and admissibility of
the local component at `w`. One cusp `S = T.arithmeticComap e` suffices (`k = 1`,
`a = 1`), with the identity as σ-intertwiner. See the paired Markdown.

The five `AddCommGroup` instances on the form spaces are those of
`Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement`, made local here, so
that the conclusion is literally that of the target statement.
-/

noncomputable section

universe uF uE uV uW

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

/-- **The spectral comparison at `v` in degree one.** Let `E/F` be an extension of number fields
with a generator `σ` such that `IsCyclicAlgebra σ 1` (degree one), both adele quotients being
compact, `v` a finite place of `F`, `w` a place of `E` above `v`, `T` a cuspidal operator
realization of `GL_{r+1}` over `E` with unitary central character and `P` a spectral
presentation of `T` whose local component at `w` is irreducible and admissible. Then the
conclusion of `CyclicStableCuspidalSpectralComparisonStatement` holds for these data with
`l = 1`. -/
def CyclicStableCuspidalSpectralComparisonDegreeOneStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E), IsCyclicAlgebra σ 1 →
    ∀ (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v)
      (r : ℕ) (T : CuspidalOperatorRealization E r)
      (P : CuspidalSpectralPresentation.{uE, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      (P.localComponent w.1).IsIrreducible → (P.localComponent w.1).IsAdmissible →
    ∃ (k : ℕ) (S : Fin k → CuspidalOperatorRealization F r)
      (D : ∀ i, CuspidalSpectralPresentation.{uF, uV} (S i)),
      (∀ i, ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter (S i) ∧
        CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW}
          T.isoClass (S i).isoClass ∧
        ((D i).localComponent v).IsIrreducible ∧ ((D i).localComponent v).IsAdmissible) ∧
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
      ∃ (hπ : ∀ i, Langlands.IsAdmissible ((D i).localComponent v).representation)
        (hP : Langlands.IsAdmissible PiV) (A : SigmaIntertwiner σv (r + 1) PiV)
        (a : Fin k → ℂ),
          letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := borel _
          haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := ⟨rfl⟩
          letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) :=
            borel _
          haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
          ∃ (μF : Measure (GeneralLinear (r + 1) (v.adicCompletion F)))
            (_ : μF.IsHaarMeasure)
            (μE : Measure (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)))
            (_ : μE.IsHaarMeasure),
          ∀ (φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)))
            (f : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion F))),
            AreConcordant σv 1 μF μE φ f →
            IsSigmaRegularSupported σv 1
              (φ : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E) → ℂ) →
            IsRegularSupported (f : GeneralLinear (r + 1) (v.adicCompletion F) → ℂ) →
            (∀ g : GeneralLinear (r + 1) (v.adicCompletion F), f g ≠ 0 →
              GeneralLinear.determinant g ∈
                (Units.map (Algebra.norm (v.adicCompletion F) :
                  (v.adicCompletion F ⊗[F] E) →* v.adicCompletion F)).range) →
              twistedDistribution μE PiV hP A.toLinearMap φ =
                ∑ i, a i *
                  Character.distribution μF ((D i).localComponent v).representation (hπ i) f

set_option maxHeartbeats 1600000 in
set_option linter.style.haveILetI false in
/-- Proof of `CyclicStableCuspidalSpectralComparisonDegreeOneStatement`, from the local
character comparison `degreeOneLocalCharacterComparison`. -/
theorem cyclicStableCuspidalSpectralComparisonDegreeOne :
    CyclicStableCuspidalSpectralComparisonDegreeOneStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ σ hσ v w r T P hT hPi hPa
  have hrank : Module.finrank F E = 1 := hσ.2.1
  have hgen : σ = 1 := by simpa only [pow_one] using hσ.pow_eq_one
  have h := Langlands.Automorphic.degreeOneCuspidalDescent.{uF, uE, uV, uW} F E hrank v w r T P hT hPi
  obtain ⟨S, h⟩ := h
  obtain ⟨D, h⟩ := h
  obtain ⟨hS, h⟩ := h
  obtain ⟨hW, h⟩ := h
  obtain ⟨hDi, h⟩ := h
  obtain ⟨hDa, h⟩ := h
  obtain ⟨a, h⟩ := h
  obtain ⟨ha, hX⟩ := h
  refine ⟨1, fun _ => S, fun _ => D, ?_, ?_⟩
  · intro _
    beta_reduce
    exact ⟨hS, hW, hDi, hDa⟩
  beta_reduce
  letI : ValuativeRel (v.adicCompletion F) := (CompletionPadic.topologicalData v).valuativeRel
  haveI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    (CompletionPadic.topologicalData v).localField
  haveI : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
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
  intro σv PiV
  -- the base change isomorphism `GL_{r+1}(F_v) ≃ GL_{r+1}(F_v ⊗_F E)`
  have hb : Function.Bijective (algebraMap (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)) :=
    Module.Free.bijective_algebraMap_of_finrank_eq_one (by rw [Module.finrank_baseChange]; exact hrank)
  let bA : v.adicCompletion F ≃ₐ[v.adicCompletion F] v.adicCompletion F ⊗[F] E :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) hb
  have hc : Continuous bA.toRingEquiv := IsModuleTopology.continuous_of_linearMap bA.toLinearMap
  have hc' : Continuous bA.toRingEquiv.symm :=
    IsModuleTopology.continuous_of_linearMap bA.symm.toLinearMap
  let eb : GeneralLinear (r + 1) (v.adicCompletion F) ≃ₜ*
      GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E) :=
    BaseChange.generalLinearRingEquiv bA.toRingEquiv hc hc'
  have heb : ∀ g, eb g = baseChange (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) (r + 1) g :=
    fun g => Matrix.GeneralLinearGroup.ext fun i j => rfl
  -- `Π_w` is `Π_w` of the presentation composed with a topological isomorphism
  let c := eb.symm.trans a
  have hmap : ∀ x, Matrix.GeneralLinearGroup.map
      ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
        (finiteTensorMap v).toRingHom) x = c x := by
    intro x
    conv_lhs => rw [← eb.apply_symm_apply x]
    rw [heb, ha]
    rfl
  have hPiV : PiV = (P.localComponent w.1).representation.comp c.toMonoidHom := by
    ext x : 1
    exact congrArg (P.localComponent w.1).representation (hmap x)
  have hP : Langlands.IsAdmissible PiV := by
    rw [hPiV]
    exact isAdmissible_comp_continuousMulEquiv _ c hPa
  have hPiVi : PiV.IsIrreducible := by
    rw [hPiV]
    exact (isIrreducible_comp_continuousMulEquiv_iff _ c).mpr hPi
  -- `σv` is the identity
  have hσv : σv = 1 := by
    show Algebra.TensorProduct.congr AlgEquiv.refl σ = AlgEquiv.refl
    rw [hgen]
    exact Algebra.TensorProduct.congr_refl
  have hcyc : IsCyclicAlgebra σv 1 := by
    refine ⟨inferInstance, by rw [Module.finrank_baseChange]; exact hrank,
      isReduced_of_injective bA.symm bA.symm.injective, by rw [hσv, orderOf_one],
      fun x _ => hb.2 x⟩
  let A : SigmaIntertwiner σv (r + 1) PiV :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) (fun g => by
      simp only [LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.comp_id,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hσv, entrywiseAut_one_apply])
  refine ⟨fun _ => hDa, hP, A, fun _ => 1, ?_⟩
  letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := borel _
  haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := ⟨rfl⟩
  letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := borel _
  haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
  let μF : Measure (GeneralLinear (r + 1) (v.adicCompletion F)) := Measure.haar
  refine ⟨μF, inferInstance, μF.map eb, inferInstance, ?_⟩
  intro φ f hcon hφ hf _
  -- the equivalence `π_v ≅ Π_w ∘ eb`
  have h₀ : Langlands.IsAdmissible (PiV.comp eb.toMonoidHom) :=
    isAdmissible_comp_continuousMulEquiv PiV eb hP
  let X := hX.some
  let Y : ((D.localComponent v).representation).Equiv (PiV.comp eb.toMonoidHom) :=
    Representation.Equiv.mk X.toLinearEquiv fun g => by
      have hg : (PiV.comp eb.toMonoidHom) g =
          ((P.localComponent w.1).representation.comp a.toMonoidHom) g := by
        show (P.localComponent w.1).representation (Matrix.GeneralLinearGroup.map _ (eb g)) =
          (P.localComponent w.1).representation (a g)
        rw [heb, ha]
      rw [hg]
      exact X.isIntertwining' g
  have hA : A.toLinearMap = 1 := rfl
  rw [hA, twistedDistribution_one, Fin.sum_univ_one, one_mul,
    degreeOneLocalCharacterComparison.{uF, max uF uE, uE} (v.adicCompletion F)
      (v.adicCompletion F ⊗[F] E) σv hcyc (r + 1) eb heb _ PiV hPiVi hP h₀ μF φ f hcon hφ hf,
    Character.distribution_eq_of_equiv μF hDa h₀ Y]

end Langlands.TraceFormula
