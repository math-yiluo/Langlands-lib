import Langlands.TraceFormula.CuspidalCyclicLiftRankOneLocalComparisonStatement
import Langlands.Automorphic.CyclicStableCentralCharacterNorm
import Langlands.Automorphic.LocalComponentCentralCharacter
import Langlands.Automorphic.RankOneHeckeWeakBaseChange
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.BaseChange.DeterminantScalarTraceComparison
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityUniverse

/-! # Stable cuspidal spectral comparison in rank one -/

noncomputable section

namespace Langlands.TraceFormula

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u uV uW

attribute [local instance] rankOneComparisonRationalGroup rankOneComparisonContinuousGroup rankOneComparisonSmoothGroup rankOneComparisonFormsGroup rankOneComparisonLocalGroup

private theorem rankOneLocalAction {F : Type u} [Field F] [NumberField F]
    {v : Langlands.Global.FinitePlace F} (D : LocalRealization F 1 v)
    (χ : HeckeCharacter F) (hχ : D.HasCentralCharacter χ) (g : FiniteLocalGL F 1 v) :
    D.representation g =
      (χ.finiteComponent v (GeneralLinear.determinant g) : ℂ) • LinearMap.id := by
  have hscalar : Matrix.GeneralLinearGroup.scalar (Fin 1) (GeneralLinear.determinant g) = g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    change Matrix.det (g : Matrix (Fin 1) (Fin 1) (FiniteCompletion F v)) = _
    exact Matrix.det_fin_one _
  apply LinearMap.ext
  intro f
  have h := D.representation_scalar_of_hasCentralCharacter χ hχ (GeneralLinear.determinant g) f
  rw [hscalar] at h
  exact h

private theorem norm_determinant_tensorComponentMap {F E : Type u} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {n : ℕ} {v : Langlands.Global.FinitePlace F}
    (w : FinitePlacesAbove E v) (hw : ∀ q : FinitePlacesAbove E v, q = w)
    (g : GeneralLinear n (v.adicCompletion F ⊗[F] E)) :
    FiniteExtension.localUnitNorm v w.1 (GeneralLinear.determinant (tensorComponentMap n v w g)) =
      Units.map (Algebra.norm (v.adicCompletion F) :
        (v.adicCompletion F ⊗[F] E) →* v.adicCompletion F) (GeneralLinear.determinant g) := by
  classical
  apply Units.ext
  unfold tensorComponentMap
  rw [Matrix.GeneralLinearGroup.map_det]
  let x : v.adicCompletion F ⊗[F] E := GeneralLinear.determinant g
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := E) v) ((completedTensorComparison F E).1 v)
  change Algebra.norm (v.adicCompletion F) (e x w) = Algebra.norm (v.adicCompletion F) x
  rw [← Algebra.norm_eq_of_algEquiv e x, norm_pi]
  rw [Finset.prod_eq_single_of_mem w (Finset.mem_univ w)
    (fun q _ hq => (hq (hw q)).elim)]

set_option maxHeartbeats 1600000 in
private theorem rankOneHeckeLocalIrreducibleAdmissible {F : Type u}
    [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (χ : HeckeCharacter F) (v : Langlands.Global.FinitePlace F) :
    ((RankOneHecke.presentation.{u, uV} χ).localComponent v).IsIrreducible ∧
    ((RankOneHecke.presentation.{u, uV} χ).localComponent v).IsAdmissible := by
  have h := RankOneHecke.presentation_localComponent_isSupercuspidal.{u, uV} χ v
  unfold LocalRealization.IsSupercuspidal at h
  with_reducible_and_instances
    exact h.elim (fun hi h => h.elim (fun ha _ => ⟨hi, ha⟩))

/-- The stable cuspidal spectral comparison for GL₁ over two fields in a common
universe. It applies at a place with one place above and needs no auxiliary
split places. -/
def CyclicStableCuspidalSpectralComparisonRankOneStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ q : FinitePlacesAbove E v, q = w) →
    ∀ (T : CuspidalOperatorRealization E 0) (P : CuspidalSpectralPresentation.{u, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      T.isoClass.IsGaloisStable σ →
      (P.localComponent w.1).IsIrreducible → (P.localComponent w.1).IsAdmissible →
    ∃ (k : ℕ) (S : Fin k → CuspidalOperatorRealization F 0)
      (D : ∀ i, CuspidalSpectralPresentation.{u, uV} (S i)),
      (∀ i, ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter (S i) ∧
        CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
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
      haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) 1
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) 1
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (v.adicCompletion F) 1
      haveI := generalLinear_t2Space_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) 1
      haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) 1
      haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) 1
      let σv : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F]
          (v.adicCompletion F ⊗[F] E) :=
        Algebra.TensorProduct.congr AlgEquiv.refl σ
      let PiV : Representation ℂ (GeneralLinear 1 (v.adicCompletion F ⊗[F] E))
          (P.localComponent w.1).Space :=
        (P.localComponent w.1).representation.comp (tensorComponentMap 1 v w)
      ∃ (hπ : ∀ i, Langlands.IsAdmissible ((D i).localComponent v).representation)
        (hP : Langlands.IsAdmissible PiV) (A : SigmaIntertwiner σv 1 PiV)
        (a : Fin k → ℂ),
          letI : MeasurableSpace (GeneralLinear 1 (v.adicCompletion F)) := borel _
          haveI : BorelSpace (GeneralLinear 1 (v.adicCompletion F)) := ⟨rfl⟩
          letI : MeasurableSpace (GeneralLinear 1 (v.adicCompletion F ⊗[F] E)) :=
            borel _
          haveI : BorelSpace (GeneralLinear 1 (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
          ∃ (μF : Measure (GeneralLinear 1 (v.adicCompletion F)))
            (_ : μF.IsHaarMeasure)
            (μE : Measure (GeneralLinear 1 (v.adicCompletion F ⊗[F] E)))
            (_ : μE.IsHaarMeasure),
          ∀ (φ : SchwartzBruhat (GeneralLinear 1 (v.adicCompletion F ⊗[F] E)))
            (f : SchwartzBruhat (GeneralLinear 1 (v.adicCompletion F))),
            AreConcordant σv l μF μE φ f →
            IsSigmaRegularSupported σv l
              (φ : GeneralLinear 1 (v.adicCompletion F ⊗[F] E) → ℂ) →
            IsRegularSupported (f : GeneralLinear 1 (v.adicCompletion F) → ℂ) →
            (∀ g : GeneralLinear 1 (v.adicCompletion F), f g ≠ 0 →
              GeneralLinear.determinant g ∈
                (Units.map (Algebra.norm (v.adicCompletion F) :
                  (v.adicCompletion F ⊗[F] E) →* v.adicCompletion F)).range) →
              twistedDistribution μE PiV hP A.toLinearMap φ =
                ∑ i, a i *
                  Character.distribution μF ((D i).localComponent v).representation (hπ i) f

set_option maxHeartbeats 4000000 in
/-- Choose the lower Hecke realization of the descended character. The two
local actions are scalar through the determinant norm, so one ordinary
summand gives the required comparison. -/
theorem cyclicStableCuspidalSpectralComparisonRankOne :
    CyclicStableCuspidalSpectralComparisonRankOneStatement.{u, uV, uW} := by
  intro F E _ _ _ _ _ _ _ σ l hcyc v w hw T P hunit hstable hiτ haτ
  obtain ⟨χ, hχ, hTχ⟩ := cyclicStableCentralCharacterNorm F E σ l 0 T hcyc hunit hstable
  let S := RankOneHecke.cuspidal χ
  let D := RankOneHecke.presentation.{u, uV} χ
  have hSχ := RankOneHecke.cuspidal_hasCentralCharacter χ
  have hπlocal := rankOneHeckeLocalIrreducibleAdmissible.{u, uV} χ v
  have hπirr := hπlocal.1
  have hπadm := hπlocal.2
  have hBC := RankOneHecke.rankOneHeckeWeakBaseChange.{u, uV, uW} F E χ T hTχ
  have hSunit : HasUnitaryCentralCharacter S := ⟨χ, hχ, hSχ⟩
  refine ⟨1, fun _ => S, fun _ => D, ?_, ?_⟩
  · intro i
    with_reducible_and_instances exact ⟨hSunit, hBC, hπirr, hπadm⟩
  let K := v.adicCompletion F
  let L := K ⊗[F] E
  let : ValuativeRel K := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData v).localField
  let : TopologicalSpace L := moduleTopology K L
  have : IsModuleTopology K L := ⟨rfl⟩
  have : IsTopologicalRing L := IsModuleTopology.isTopologicalRing K L
  let σv : L ≃ₐ[K] L := Algebra.TensorProduct.congr AlgEquiv.refl σ
  have hcycv : IsCyclicAlgebra σv l := cyclicAlgebraBaseChange F E K σ l hcyc
  have : Module.Finite K L := hcycv.1
  have := LocalFieldTopology.generalLinear_t2Space K 1
  have := LocalFieldTopology.generalLinear_locallyCompactSpace K 1
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace K 1
  have := generalLinear_t2Space_of_finite K L 1
  have := generalLinear_locallyCompactSpace_of_finite K L 1
  have := generalLinear_totallyDisconnectedSpace_of_finite K L 1
  let ψ := tensorComponentMap 1 v w
  let ρ := (P.localComponent w.1).representation
  let τ := ρ.comp ψ
  let π := (D.localComponent v).representation
  let e := tensorUniqueCompletion v w hw
  obtain ⟨he, he'⟩ := tensorUniqueCompletion_bicontinuous v w hw
  let κ := generalLinearRingEquiv (n := 1) e.toRingEquiv he he'
  have hψ : κ.toMonoidHom = ψ := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  have hτ : Langlands.IsAdmissible τ := by
    change Langlands.IsAdmissible (ρ.comp ψ)
    rw [← hψ]
    exact isAdmissible_comp_continuousMulEquiv ρ κ haτ
  have hi : Representation.IsIrreducible τ := by
    change Representation.IsIrreducible (ρ.comp ψ)
    rw [← hψ]
    exact (isIrreducible_comp_continuousMulEquiv_iff ρ κ).2 hiτ
  let ω := (χ.finiteComponent v).toMonoidHom
  let χF := ω.comp (GeneralLinear.determinant (n := 1))
  let χE := (ω.comp (Units.map (Algebra.norm K : L →* K))).comp
    (GeneralLinear.determinant (n := 1))
  have hχF : (χ.finiteLocalDeterminant 1 v).toMonoidHom = χF :=
    MonoidHom.ext (χ.finiteLocalDeterminant_eq_finiteComponent_det 1 v)
  let ξ := χ.normComp (L := E)
  have hχE : (ξ.finiteLocalDeterminant 1 w.1).toMonoidHom.comp ψ = χE := by
    apply MonoidHom.ext
    intro g
    change ξ.finiteLocalDeterminant 1 w.1 (ψ g) =
      χ.finiteComponent v (Units.map (Algebra.norm K) (GeneralLinear.determinant g))
    rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det,
      HeckeCharacter.normComp_finiteComponent χ v w, norm_determinant_tensorComponentMap w hw]
  have hF : IsOpen (χF.ker : Set (GeneralLinear 1 K)) :=
    hχF ▸ χ.finiteLocalHeckeDeterminant_isOpen_ker 1 v
  have hE : IsOpen (χE.ker : Set (GeneralLinear 1 L)) := by
    rw [← hχE]
    have hcont : Continuous ψ := hψ ▸ κ.continuous
    exact (ξ.finiteLocalHeckeDeterminant_isOpen_ker 1 w.1).preimage hcont
  have hactF (g : GeneralLinear 1 K) : π g = (χF g : ℂ) • LinearMap.id :=
    rankOneLocalAction (D.localComponent v) χ (D.localComponent_hasCentralCharacter v χ hSχ) g
  have hactE (g : GeneralLinear 1 L) : τ g = (χE g : ℂ) • LinearMap.id := by
    change ρ (ψ g) = _
    have hval : ξ.finiteComponent w.1 (GeneralLinear.determinant (ψ g)) = χE g :=
      (ξ.finiteLocalDeterminant_eq_finiteComponent_det 1 w.1 (ψ g)).symm.trans
        (congrArg (fun η : GeneralLinear 1 L →* ℂˣ => η g) hχE)
    calc
      ρ (ψ g) = (ξ.finiteComponent w.1 (GeneralLinear.determinant (ψ g)) : ℂ) •
        LinearMap.id := rankOneLocalAction (P.localComponent w.1) ξ
          (P.localComponent_hasCentralCharacter w.1 ξ hTχ) (ψ g)
      _ = (χE g : ℂ) • LinearMap.id :=
        congrArg (fun z : ℂˣ => (z : ℂ) •
          (LinearMap.id : Module.End ℂ (P.localComponent w.1).Space)) hval
  have hScalar := @determinantScalarTraceComparison.{u, u, u, u}
  unfold DeterminantScalarTraceComparisonStatement at hScalar
  have hcmp := hScalar K L σv l 1 hcycv
  have hcmp := @hcmp (D.localComponent v).Space (rankOneComparisonLocalGroup _)
    (Submodule.module _) (P.localComponent w.1).Space (rankOneComparisonLocalGroup _)
    (Submodule.module _)
  with_reducible_and_instances
    have hcmp := hcmp π τ hπadm hτ hπirr hi ω hF hE hactF hactE
  obtain ⟨A, htrace⟩ := hcmp
  let : MeasurableSpace (GeneralLinear 1 K) := borel _
  let : BorelSpace (GeneralLinear 1 K) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear 1 L) := borel _
  let : BorelSpace (GeneralLinear 1 L) := ⟨rfl⟩
  let μF : Measure (GeneralLinear 1 K) := Measure.haar
  let μE : Measure (GeneralLinear 1 L) := Measure.haar
  have hμF : μF.IsHaarMeasure := inferInstance
  have hμE : μE.IsHaarMeasure := inferInstance
  with_reducible_and_instances
    refine ⟨fun _ => hπadm, hτ, A, fun _ => (1 : ℂ), μF, hμF, μE, hμE, ?_⟩
  intro φ f hcon _ _ _
  rw [Fin.sum_univ_one, one_mul]
  with_reducible_and_instances exact htrace μF μE φ f hcon

end Langlands.TraceFormula
