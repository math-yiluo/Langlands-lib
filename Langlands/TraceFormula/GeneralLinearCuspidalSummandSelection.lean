import Langlands.Automorphic.GeneralLinearCuspidalMultiplicityOneProof
import Langlands.Automorphic.GeneralLinearCuspidalRealizationSummandProof
import Langlands.Automorphic.OperatorArithmeticTransport
import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.TraceFormula.GeneralLinearCuspidalFormDescent
import Langlands.TraceFormula.UnitarySchurHilbertSumProof
import Langlands.TraceFormula.WeilGeneralLinearCuspidalTransport

/-! # Finding split-centre-trivial cuspidal realizations in an ordinary Hilbert sum -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open Langlands.Analysis Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.CuspidalPairPoles Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula

open WeilGeneralLinearCuspidalTransport

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _

variable (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

set_option maxHeartbeats 3000000 in
/-- Arithmetic pullback by a field automorphism preserves invariance under the positive split
centre. -/
theorem isTrivialOnSplitCentre_arithmeticComap (R : CuspidalOperatorRealization F r)
    (hR : IsTrivialOnSplitCentre R) (e : F ≃+* F) :
    IsTrivialOnSplitCentre (R.arithmeticComap e) := by
  intro a ha f x
  obtain ⟨haFin, t, ht, haInf⟩ := ha
  let tUnit : ℝ≥0ˣ := Units.mk0 ⟨t, ht.le⟩ (by exact pos_iff_ne_zero.mp ht)
  have heq : a = PositiveRealIdeles.full F tUnit := by
    apply Units.ext
    apply Prod.ext
    · funext p
      apply (InfinitePlace.Completion.extensionEmbedding p).injective
      rw [haInf p]
      exact (PositiveRealIdeles.extensionEmbedding_full F p tUnit).symm
    · exact haFin
  have hfixed : AdelicGLTransport.adelicEquiv (r + 1) e (AdelicGL.scalar F (r + 1) a) =
      AdelicGL.scalar F (r + 1) a := by
    rw [heq, AdelicGLTransport.adelicEquiv_scalar]
    congr 1
    apply Units.ext
    change adeleEquiv e ((PositiveRealIdeles.full F tUnit : Ideles F) : Adeles F) = _
    apply Prod.ext
    · have h := Rat.denseRange_cast.equalizer
        ((continuous_infiniteAdeleEquiv e).comp (PositiveRealIdeles.continuous_infiniteRealEmbedding F))
        (PositiveRealIdeles.continuous_infiniteRealEmbedding F) (by
          funext q
          change infiniteAdeleEquiv e (PositiveRealIdeles.infiniteRealEmbedding F (q : ℝ)) =
            PositiveRealIdeles.infiniteRealEmbedding F (q : ℝ)
          rw [infiniteRealEmbedding_ratCast, infiniteAdeleEquiv_diagonal, map_ratCast])
      exact congrFun h (tUnit : ℝ≥0)
    · exact map_one (finiteAdeleEquiv e)
  obtain ⟨v, rfl⟩ := (R.realization.arithmeticComapEquiv e).surjective f
  change ContinuousRationalFunctions.evaluate F (r + 1)
      ((R.realization.arithmeticComap e).toContinuous (R.realization.arithmeticComapEquiv e v))
      (AdelicGL.scalar F (r + 1) a * x) =
    ContinuousRationalFunctions.evaluate F (r + 1)
      ((R.realization.arithmeticComap e).toContinuous (R.realization.arithmeticComapEquiv e v)) x
  rw [OperatorRealization.evaluate_arithmeticComapEquiv, map_mul, hfixed]
  exact hR a ⟨haFin, t, ht, haInf⟩ v _

set_option hygiene false in
local notation "G" => cyclicBaseGroup F (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of F))
set_option hygiene false in
local notation "z" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of F)
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of F))
set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear F (Fin (r + 1))
set_option hygiene false in
local notation "hi" => scalarCharacter_injective F r
set_option hygiene false in
local notation "hc" => scalar_isCentral F r

private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r + 1)) (CommRingCat.of F)
private local instance : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin (r + 1)) (CommRingCat.of F)
private local instance : (characterRestrict z).range.FiniteIndex := scalarCharacter_finiteIndex F r
private local instance : (Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant :=
  normOneHaarRightInvariant F G (hG).smooth (hG).connectedSpace

set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G parabolicDynamic hG Z z hi PUnit zIso hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction F G parabolicDynamic hG Z z hi PUnit zIso hc

set_option maxHeartbeats 3000000 in
/-- Every realization trivial on the positive split centre has a dense form-class map into an
irreducible summand of any complete ordinary cuspidal Hilbert sum. -/
def GeneralLinearCuspidalSummandSelectionStatement : Prop :=
  ∀ (D : Set (Submodule ℂ S)) (complete : ∀ Q : D, CompleteSpace Q.val), letI := complete
    (∀ Q ∈ D, IsIrreducibleClosedSummand π Q) →
    IsHilbertSum ℂ (fun Q : D => Q.val) (fun Q : D => Q.val.subtypeₗᵢ) →
    ∀ R : CuspidalOperatorRealization F r, IsTrivialOnSplitCentre R →
      ∃ (Q : D) (Φ : R.Space →ₗ[ℂ] S),
        (∀ f, IsGeneralLinearFormClass F r Z z (Φ f).val (R.realization.toContinuous f)) ∧
        (LinearMap.range Φ).topologicalClosure = Q.val

set_option maxHeartbeats 8500000 in
set_option synthInstance.maxHeartbeats 600000 in
theorem generalLinearCuspidalSummandSelection : GeneralLinearCuspidalSummandSelectionStatement F r := by
  intro D complete hD hSum R hR
  let := complete
  have hdesc := generalLinearCuspidalForm_descends_of_splitCentre F r R hR
  obtain ⟨P, Φ, hP, hForms, hClosure⟩ :=
    generalLinearCuspidalRealizationSummand F r parabolicDynamic Z z hi PUnit zIso hc R hdesc
  have hnorm : ∀ g x, ‖π g x‖ = ‖x‖ :=
    norm_fullAEL2CuspidalBoundedRightAction F G parabolicDynamic hG Z z hi PUnit zIso hc
  obtain ⟨Q, hQ, U, hU⟩ := unitarySchurHilbertSum.2 S _ π hnorm D
    (fun Q hQ => ⟨(hD Q hQ).2.2.1, (hD Q hQ).2.2.2⟩) hSum
    P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  have hEq := generalLinearCuspidalMultiplicityOne F (r + 1) parabolicDynamic Z z hi PUnit zIso hc
    P Q hP (hD Q hQ) hP.2.2.1 U hU
  exact ⟨⟨Q, hQ⟩, Φ, hForms, hClosure.trans hEq⟩

end Langlands.TraceFormula
