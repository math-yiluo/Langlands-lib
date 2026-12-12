import Langlands.TraceFormula.CyclicScalarFactoredSpectra
import Langlands.TraceFormula.GeneralLinearCharacterCuspidalTraceExpansion
import Langlands.TraceFormula.GeneralLinearDeterminantCuspidalTrace
import Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationProof

/-! # Factored determinant-weighted cuspidal spectral expansion -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.BaseChange
open Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)
  (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder) (hPD : ParabolicDynamicStatement.{u})

set_option hygiene false in
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
set_option hygiene false in
local notation "Adelic" => AdelicGroupPoints F G
set_option hygiene false in
local notation "Places" => Langlands.Global.FinitePlace F
set_option hygiene false in
local notation "Gv" p => PlaceGroupPoints F G (.inr p)

private local instance spectralExpansionAffine : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance spectralExpansionSmooth : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]

set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "ω" => (adelicUnitaryDeterminant F n χ hχ).toMonoidHom
set_option hygiene false in
local notation "hΓ" => adelicUnitaryDeterminant_trivial_positiveRational F n χ hχ T i I e
set_option hygiene false in
local notation "hω" => (adelicUnitaryDeterminant F n χ hχ).continuous
set_option hygiene false in
local notation "hU" => adelicUnitaryDeterminant_trivial_radical F n χ hχ hPD
set_option hygiene false in
local notation "Spectra" => GeneralLinearCharacterCuspidalSpectra F n hPD T i hi I e hc ω hΓ hω hU
set_option hygiene false in
local notation "J₀" => groupSchemeCuspidalCharacterMultiplier F G hPD hG T i hi I e hc ω hΓ hω hU
set_option hygiene false in
local notation "J" => positiveQuotientCharacterMultiplier F G T i hi I e hc ω hΓ hω

variable [∀ p : Places, MeasurableSpace (Gv p)] [∀ p : Places, BorelSpace (Gv p)]
  [∀ p : Places, LocallyCompactSpace (Gv p)] [∀ p : Places, TotallyDisconnectedSpace (Gv p)]
  (U : ∀ p : Places, OpenSubgroup (Gv p))
  (m : ∀ p : Places, Measure (Gv p)) [∀ p, (m p).IsHaarMeasure]
  (mInf : Measure (InfiniteAdelicGroupPoints F G)) (ν : Measure Adelic) [ν.IsHaarMeasure]
  (hUc : ∀ p, IsCompact (U p : Set (Gv p)))

set_option hygiene false in
local notation "Factors" P => RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U m mInf ν P
set_option hygiene false in
local notation "rAct" => haarQuotientL2IntegratedAction F G T i hi I e hc ν
set_option hygiene false in
local notation "rCusp" => fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν
set_option hygiene false in
local notation "arch[" C "," b "," hb "]" =>
  integratedIsometricAction mInf (C).σ (C).archNorm (C).archMeas b hb

open scoped Classical in
set_option maxHeartbeats 2000000 in
/-- The determinant-weighted trace is a sum of products on the fixed cuspidal summands.
Their local factors, intertwiners and scalar coefficients are chosen independently of the test. -/
def GeneralLinearDeterminantCuspidalSpectralExpansionStatement
    (F : Type u) [Field F] [NumberField F] (n : ℕ) (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder)
    (hPD : ParabolicDynamicStatement.{u}) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex] (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
    [∀ p : Places, MeasurableSpace (Gv p)] [∀ p : Places, BorelSpace (Gv p)]
    [∀ p : Places, LocallyCompactSpace (Gv p)] [∀ p : Places, TotallyDisconnectedSpace (Gv p)]
    (U : ∀ p : Places, OpenSubgroup (Gv p)) (m : ∀ p : Places, Measure (Gv p))
    [∀ p, (m p).IsHaarMeasure] (mInf : Measure (InfiniteAdelicGroupPoints F G)) (ν : Measure Adelic)
    [ν.IsHaarMeasure] (hUc : ∀ p, IsCompact (U p : Set (Gv p))) : Prop :=
  mInf.IsHaarMeasure →
  χ.HasPrescribedInfinityComponent 1 →
  IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup) →
  (∀ a : Adelic, ∀ᶠ p in Filter.cofinite, atPlace F G (.inr p) a ∈ U p) →
  (∀ᶠ p in Filter.cofinite, m p (U p) = 1) →
  ∃ D : Spectra, letI := D.complete
    let Fixed := {Q : D.summands // D.perm Q = Q}
    ∃ (C : ∀ Q : Fixed, Factors Q.val.val)
      (bad : Fixed → Finset Places) (A : ∀ Q p, (C Q).V p ≃ₗ[ℂ] (C Q).V p)
      (c : Fixed → ℂ),
    (∀ Q, (C Q).exceptional ⊆ bad Q ∧ c Q ≠ 0) ∧
    (∀ Q p g x,
      (C Q).ρ p g (A Q p x) = (ω (ofPlace F G (.inr p) g) : ℂ) • A Q p ((C Q).ρ p g x)) ∧
    (∀ Q p, p ∉ bad Q → ∀ x ∈ fixedVectors ((C Q).ρ p) (U p).toSubgroup, A Q p x = x) ∧
    ∀ (s : Finset Places) (b : InfiniteAdelicGroupPoints F G → ℂ) (hb : Integrable b mInf),
      (∀ Q, IsTraceClass arch[C Q, b, hb]) →
      ∀ (f : ∀ p : s, SchwartzBruhat (Gv p.1)) (hf : Integrable (restrictedSpectralTest F s U b f) ν),
        let R := rAct _ hf
        IsTraceClass R → (∀ x, R x ∈ S) →
        HasSum (fun Q : Fixed =>
          c Q * operatorTrace (E := (C Q).H) arch[C Q, b, hb] *
            ∏ p : (s ∪ bad Q : Finset Places),
              twistedDistribution (m p.1) ((C Q).ρ p.1) ((C Q).admissible p.1)
              (A Q p.1).toLinearMap (padRestrictedFiniteTests F U hUc f p))
          (operatorTrace (R ∘L (J).toContinuousLinearEquiv.toContinuousLinearMap))

set_option maxHeartbeats 6000000 in
theorem generalLinearDeterminantCuspidalSpectralExpansion :
    GeneralLinearDeterminantCuspidalSpectralExpansionStatement F n χ hχ hPD T i hi I e hc
      U m mInf ν hUc := by
  classical
  intro hHaar hInf hint hev hm
  let := hHaar
  obtain ⟨D⟩ := nonempty_generalLinearCharacterCuspidalSpectra F n hPD T i hi I e hc ω hΓ hω hU
  let := D.complete
  let Fixed := {Q : D.summands // D.perm Q = Q}
  have hP (Q : Fixed) := D.irreducible Q.val.val Q.val.property
  let C (Q : Fixed) : Factors Q.val.val :=
    (restrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U m mInf ν Q.val.val
      groupSchemeCuspidalRestrictedTraceFactorization hUc hint hev hm (hP Q)).choose
  have hfactors (Q : Fixed) : RestrictedCuspidalCharacterTraceFactorization F G hPD hG
      T i hi I e hc U m mInf ν Q.val.val (C Q) ω J₀ :=
    generalLinearDeterminantCuspidalTraceFactorization F n χ hχ hPD T i hi I e hc U m mInf ν
      hInf hUc hint hev Q.val.val (hP Q) ((D.perm_spec Q.val).trans (congrArg Subtype.val Q.property))
      (C Q)
  choose bad A c hbad hc₀ hcov hfix htrace using hfactors
  refine ⟨D, C, bad, A, c, fun Q => ⟨hbad Q, hc₀ Q⟩, hcov, hfix, ?_⟩
  intro s b hb hB f hf R hTC hRange
  have hExpansion := generalLinearCharacterCuspidalTraceExpansion F n hPD T i hi I e hc
    ω hΓ hω hU D ν (restrictedSpectralTest F s U b f) hf hTC hRange
  refine hExpansion.2.2.2.2.congr_fun fun Q => ?_
  let t := s ∪ bad Q
  let fp : ∀ p : t, SchwartzBruhat (Gv p.1) := padRestrictedFiniteTests F U hUc f
  have hEq : restrictedSpectralTest F t U b fp = restrictedSpectralTest F s U b f :=
    restrictedSpectralTest_pad F U hUc Finset.subset_union_left b f
  have hfp : Integrable (restrictedSpectralTest F t U b fp) ν := hEq.symm ▸ hf
  have hR : rCusp _ hfp = rCusp _ hf := by congr 1
  have hTrace := (htrace Q t Finset.subset_union_right b hb (hB Q) fp hfp).2
  rw [hR] at hTrace
  exact hTrace.symm

end Langlands.TraceFormula
