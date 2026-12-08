import Langlands.BaseChange.CongruenceConstantTerm
import Langlands.BaseChange.CyclicInductionSplitConstantTermMatching
import Langlands.BaseChange.SplitPlaceAuxiliaryTests
import Langlands.TraceFormula.CyclicTraceLocalHaar
import Langlands.TraceFormula.DistinguishedFiniteTensors
import Langlands.TraceFormula.SplitPlaceSphericalTransport
import Langlands.TraceFormula.SplitUpperPlaceCoordinates

/-! # Principal congruence tests at a cyclically split finite place -/

noncomputable section

open MeasureTheory IsDedekindDomain Topology
open Langlands.BaseChange Langlands.Conductor Langlands.Correspondence Langlands.GeneralLinear
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis
open Langlands.RankinSelberg Langlands.Unramified
open Langlands.BaseChange.ParabolicConstantTerm Langlands.BaseChange.TwistedVanDijk
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

open SplitSphericalTransport

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

private theorem exists_congruenceConstantTerm_of_topologicalData {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) (T : F.TopologicalData) (hT : T = F.canonicalTopologicalData)
    {k r : ℕ} {m : Fin k → ℕ} (h : ∑ i, (m i + 1) = r + 1) (a : ℕ) :
    letI : TopologicalSpace F.Carrier := T.topology
    letI : ValuativeRel F.Carrier := T.valuativeRel
    letI : IsNonarchimedeanLocalField F.Carrier := T.localField
    ∃ c : ℝ, 0 < c ∧ ∀ y : (succBlockShape m h).Levi F.Carrier,
      normalizedParabolicConstantTerm F.Carrier (succBlockShape m h)
          (Hecke.TestFunction.subgroupIndicator (principalLevelOpenSubgroup F.Carrier r a)
            (isCompact_principalLevelOpenSubgroup F.Carrier r a)) y =
        (c : ℂ) * ∏ i : Fin k, (principalLevelOpenSubgroup F.Carrier (m i) a : Set _).indicator 1 (y i) := by
  subst T
  classical
  let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
  let B := succBlockShape m h
  let J := principalLevelOpenSubgroup F.Carrier r a
  let C : Set (B.unipotentRadical F.Carrier) := {u | ((u : B.parabolic F.Carrier) :
    GeneralLinear (r + 1) F.Carrier) ∈ J}
  let ν := standardRadicalHaar F.Carrier B
  have hC : IsOpen C := J.isOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hCne : C.Nonempty := ⟨1, J.one_mem⟩
  have hCbound : ν C ≤ 1 := by
    change standardRadicalHaar F.Carrier B C ≤ 1
    rw [← standardRadicalHaar_radicalCompact F.Carrier B]
    apply measure_mono
    intro u hu
    have hu' := principalLevelSubgroup_antitone F.Carrier r (Nat.zero_le a) hu
    rw [principalLevelSubgroup_zero] at hu'
    exact (Conductor.mem_integralSubgroup _ _ _).1 hu'
  refine ⟨(ν C).toReal,
    ENNReal.toReal_pos (hC.measure_pos ν hCne).ne' (hCbound.trans_lt ENNReal.one_lt_top).ne, ?_⟩
  intro y
  exact congruenceConstantTerm F h a y

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (v : FinitePlace K) {l m : ℕ}

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "W" => FinitePlacesAbove L v
set_option hygiene false in local notation "P" => CompletionPadic.padicField v
set_option hygiene false in local notation "r" => (m + 1) * l + m
set_option hygiene false in local notation "B" => cyclicInductionSplitBlockShape (m + 1) (l + 1)
  (Nat.succ_pos m)
set_option hygiene false in local notation "μG" => finiteIntegralHaar K (r + 1) v
set_option hygiene false in local notation "μH" => finiteWeilProductHaar K L (m + 1) v
set_option hygiene false in local notation "G" => GeneralLinear (r + 1) Fᵥ
set_option hygiene false in local notation "H" => GeneralLinear (m + 1) Eᵥ

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : ValuativeRel Fᵥ := (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField Fᵥ := (CompletionPadic.topologicalData v).localField
private local instance : MeasurableSpace ((B).Levi Fᵥ) := borel _
private local instance : BorelSpace ((B).Levi Fᵥ) := ⟨rfl⟩

/-- At a cyclically split finite place there are matching tests whose upper test is a positive
multiple of a product of compact open subgroup indicators. The subgroups can be taken inside
any prescribed identity neighborhoods in the completed factors. -/
def CyclicInductionSplitLevelTestsStatement (c : Eᵥ ≃ₐ[Fᵥ] (Fin (l + 1) → Fᵥ))
    (τ : Eᵥ ≃ₐ[Fᵥ] Eᵥ) (b : Module.Basis (Fin (l + 1)) Fᵥ Eᵥ) (e : Eᵥ) : Prop :=
  IsCyclicAlgebra τ (l + 1) → (∀ x, c (τ x) = splitCyclicShift Fᵥ (l + 1) (c x)) →
  IsUnit e → τ e = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e →
  ∀ (U : ∀ q : W, Set (GeneralLinear (m + 1) (q.1.adicCompletion L))),
    (∀ q, U q ∈ 𝓝 1) →
    ∃ (φ : SchwartzBruhat G) (s : ℝ)
      (J : ∀ q : W, OpenSubgroup (GeneralLinear (m + 1) (q.1.adicCompletion L))),
      0 < s ∧ (∀ q, IsCompact (J q : Set (GeneralLinear (m + 1) (q.1.adicCompletion L)))) ∧
      (∀ q, (J q : Set _) ⊆ U q) ∧
      AreWeightedTransferMatching (algebraRestrictionEmbedding b (m + 1)) 1
        (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue Fᵥ).toMonoidHom b 1 τ e)
        μG μH φ (fun x => (s : ℂ) * ∏ q : W,
          (J q : Set _).indicator 1 (finiteTensorGLCoordinates K L v (m + 1) x q))

set_option maxHeartbeats 2600000 in
theorem cyclicInductionSplitLevelTests (c : Eᵥ ≃ₐ[Fᵥ] (Fin (l + 1) → Fᵥ))
    (τ : Eᵥ ≃ₐ[Fᵥ] Eᵥ) (b : Module.Basis (Fin (l + 1)) Fᵥ Eᵥ) (e : Eᵥ) :
    CyclicInductionSplitLevelTestsStatement (m := m) v c τ b e := by
  classical
  intro hτ hShift hUnit hSign U hU
  let : TopologicalSpace (Fᵥ ⊗[K] L) := LocalBaseChangeAlgebra.topologicalSpace K L (.inr v)
  let : IsModuleTopology Fᵥ (Fᵥ ⊗[K] L) := ⟨rfl⟩
  let : Module.Finite Fᵥ Eᵥ := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hc : Continuous c := continuous_splitCoordinates v c
  have hc' : Continuous c.symm := continuous_splitCoordinates_symm v c
  let eH := cyclicInductionSplitLeviContinuousEquiv (Nat.succ_pos m) c hc hc'
  obtain ⟨index, completion, hCompletion, hCont, hProjection⟩ :=
    splitUpperPlaceCoordinates K L v (l + 1) c
  let D (q : W) : GeneralLinear (m + 1) Fᵥ ≃ₜ* GeneralLinear (m + 1) (q.1.adicCompletion L) :=
    GeneralLinear.fieldEquiv (m + 1) (completion q).toRingEquiv (hCont q).1 (hCont q).2
  have hCoordinate (x : H) (q : W) :
      finiteTensorGLCoordinates K L v (m + 1) x q = D q (eH x (index q)) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change finiteTensorMap (L := L) v (x i j) q = completion q (c (x i j) (index q))
    exact hProjection _ q
  have hLower : μG (integralGL Fᵥ (r + 1) : Set G) = 1 := by
    have hK : (FiniteAdelicGL.localIntegral K (r + 1) v).toSubgroup = integralGL Fᵥ (r + 1) :=
      (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r).trans
        (sphericalOpenSubgroup_eq_integralGL P r)
    rw [← hK]
    exact finiteIntegralHaar_self K (r + 1) v
  have hUpper : (μH).map eH = orbitalDescentLeviHaar Fᵥ B := by
    let C := leviIntegralCompacts Fᵥ B
    let ν := (μH).map eH
    let : ν.IsHaarMeasure := eH.isHaarMeasure_map μH
    have hOpen : IsOpen (C : Set ((B).Levi Fᵥ)) :=
      isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_standardMaximalCompact Fᵥ (m + 1))
    refine ((Measure.haarMeasure_eq_iff C ν).mpr ?_).symm
    change (μH).map eH (C : Set ((B).Levi Fᵥ)) = 1
    have hMeas : Measurable (eH : H → (B).Levi Fᵥ) := eH.continuous.measurable
    rw [Measure.map_apply hMeas hOpen.measurableSet]
    have hPre : eH ⁻¹' (C : Set ((B).Levi Fᵥ)) =
        (GeneralLinearGroup.integralSubgroup (Fin (m + 1)) (localIntegers K L v) : Set H) := by
      ext x
      change eH x ∈ (leviIntegralCompacts Fᵥ B : Set ((B).Levi Fᵥ)) ↔
        x ∈ GeneralLinearGroup.integralSubgroup _ _
      rw [coe_leviIntegralCompacts, mem_integralSubgroup_localIntegers_iff]
      have hq (q : W) : finiteTensorGLCoordinates K L v (m + 1) x q ∈
          GeneralLinearGroup.integralSubgroup (Fin (m + 1)) (q.1.adicCompletionIntegers L).toSubring ↔
          eH x (index q) ∈ integralGL Fᵥ (m + 1) := by
        have hBij := (completion q).bijective
        rw [show (completion q : Fᵥ → q.1.adicCompletion L) = FiniteExtension.completionMap v q.1
          from funext (hCompletion q)] at hBij
        have hD (g : GeneralLinear (m + 1) Fᵥ) : D q g = splitGeneralLinearEquiv v q hBij (m + 1) g := by
          apply Units.ext
          apply Matrix.ext
          intro i j
          exact hCompletion q _
        rw [hCoordinate, hD]
        exact (SetLike.ext_iff.mp (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup L q.1 m) _).trans
          ((splitGeneralLinearEquiv_mem_sphericalSubgroup_iff v q hBij m _).trans
            (SetLike.ext_iff.mp (sphericalOpenSubgroup_eq_integralGL P m) _))
      refine ⟨fun h q => (hq q).mpr (h (index q)), fun h i => ?_⟩
      obtain ⟨q, rfl⟩ := index.surjective i
      exact (hq q).mp (h q)
    rw [hPre]
    exact finiteWeilProductHaar_self K L (m + 1) v
  let V : Set (GeneralLinear (m + 1) Fᵥ) := ⋂ q : W, D q ⁻¹' U q
  have hV : V ∈ 𝓝 (1 : GeneralLinear (m + 1) Fᵥ) := by
    apply Filter.iInter_mem.mpr
    intro q
    have hAt : ContinuousAt (D q : GeneralLinear (m + 1) Fᵥ → _) 1 :=
      (D q).continuous.continuousAt
    exact hAt.preimage_mem_nhds (by simpa only [map_one] using hU q)
  obtain ⟨a, _, ha⟩ := exists_pos_principalLevelOpenSubgroup_subset Fᵥ m hV
  let J₀ := principalLevelOpenSubgroup Fᵥ m a
  let J (q : W) := J₀.comap (D q).symm.toMonoidHom (D q).symm.continuous
  have hJ (q : W) : IsCompact (J q : Set (GeneralLinear (m + 1) (q.1.adicCompletion L))) :=
    isCompact_comapLevel (D q).symm _ (isCompact_principalLevelOpenSubgroup Fᵥ m a)
  have hJU (q : W) : (J q : Set _) ⊆ U q := by
    intro x hx
    have hx' := Set.mem_iInter.mp (ha hx) q
    change D q ((D q).symm x) ∈ U q at hx'
    rwa [ContinuousMulEquiv.apply_symm_apply] at hx'
  let φ := Hecke.TestFunction.subgroupIndicator (principalLevelOpenSubgroup Fᵥ r a)
    (isCompact_principalLevelOpenSubgroup Fᵥ r a)
  obtain ⟨s, hs, hTerm⟩ := exists_congruenceConstantTerm_of_topologicalData P (CompletionPadic.topologicalData v)
    (CompletionPadic.topologicalData_eq_canonicalTopologicalData v) (m := fun _ : Fin (l + 1) => m) (B).sum_eq a
  refine ⟨φ, s, J, hs, hJ, hJU, ?_⟩
  have hTest : normalizedParabolicConstantTerm Fᵥ B φ ∘ eH = fun x =>
      (s : ℂ) * ∏ q : W, (J q : Set _).indicator 1 (finiteTensorGLCoordinates K L v (m + 1) x q) := by
    funext x
    rw [Function.comp_apply, show normalizedParabolicConstantTerm Fᵥ B φ (eH x) = _ from hTerm (eH x)]
    congr 1
    refine (index.prod_comp (fun i => (J₀ : Set (GeneralLinear (m + 1) Fᵥ)).indicator
      (fun _ => (1 : ℂ)) (eH x i))).symm.trans ?_
    apply Finset.prod_congr rfl
    intro q _
    rw [hCoordinate, Set.indicator_apply, Set.indicator_apply]
    change (if eH x (index q) ∈ J₀ then (1 : ℂ) else 0) =
      if (D q).symm (D q (eH x (index q))) ∈ J₀ then (1 : ℂ) else 0
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [← hTest]
  exact cyclicInductionSplitConstantTermMatching (Nat.succ_pos m) c hc hc' τ b e
    hτ hShift hUnit hSign μG μH hLower hUpper φ

end Langlands.TraceFormula
