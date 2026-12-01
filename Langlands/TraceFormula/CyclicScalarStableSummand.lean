import Langlands.TraceFormula.CyclicScalarCuspidalSpectralComparison
import Langlands.TraceFormula.WeilCuspidalStableSummandSelection
import Langlands.Automorphic.Unramified.CuspidalWeakBaseChangeGaloisStability
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof
import Langlands.TraceFormula.GeneralLinearCuspidalFormDescent

/-! # The fixed cuspidal summand of a split-centre-trivial weak base change -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Automorphic.Unramified Langlands.Global.CuspidalPairPoles Langlands.Analysis
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.BaseChange
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula

open WeilGeneralLinearCuspidalTransport GlobalizationTensor

universe u uV uW

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance scalarStableBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance scalarStableBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

private local instance scalarStableRationalGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance scalarStableContinuousGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance scalarStableSmoothGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance scalarStableFormsGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance scalarStableRealizationGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) (R : OperatorRealization F n) : AddCommGroup R.Space := Submodule.addCommGroup _

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "zE" => weilGeneralLinearScalarMap K L r
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "hGE" => cyclicWeilGroup_isConnectedReductive K L r

private local instance scalarStableWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance scalarStableWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance scalarStableWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance scalarStableWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem scalarStableWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcE" => scalarStableWeilCentral K L r
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

variable (σ : L ≃ₐ[K] L)

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  (D : CyclicScalarCuspidalSpectra K L r σ)
  (R : CuspidalOperatorRealization K r) (U : CuspidalOperatorRealization L r)

/-- A split-centre-trivial cuspidal weak base change determines a fixed index
of the Weil cuspidal spectrum, with its arithmetic form-class map. -/
def CyclicScalarStableSummandStatement : Prop :=
  CuspidalEulerConstituentRecoveryStatement.{u, uW} →
  CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW} U.isoClass R.isoClass →
  IsTrivialOnSplitCentre U →
  ∃! Q : D.twisted, D.perm Q = Q ∧ ∃ Φ : U.Space →ₗ[ℂ] SE,
    (∀ f, IsWeilFormClass K L r Z zE (Φ f).val (U.realization.toContinuous f)) ∧
    (LinearMap.range Φ).topologicalClosure = Q.val

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
set_option maxHeartbeats 11500000 in
theorem cyclicScalarStableSummand :
    CyclicScalarStableSummandStatement.{u, uV, uW} K L r σ D R U := by
  unfold CyclicScalarStableSummandStatement
  intro hRec hBC hU
  let : IsAffine (W).X.left := scalarStableWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := scalarStableWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := scalarStableWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    scalarStableWeilUnimodular K L r
  let : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  have hs := cuspidalWeakBaseChangeGaloisStability hRec K L r R.isoClass U.isoClass hBC σ
  have hpos := map_positiveImage K L r Z zE hiE PUnit zIso hcE
  have hdesc (f : U.Space) :=
    (descends_iff K L r Z zE hpos (U.realization.toContinuous f)).mpr
      (generalLinearCuspidalForm_descends_of_splitCentre L r U hU f)
  have h := weilCuspidalStableSummandSelection K L r parabolicDynamic hGE Z zE hiE PUnit zIso hcE
    σ D.hΘ D.hΘμ U hs hdesc D.twisted D.perm D.twisted_irreducible D.twisted_sum D.perm_spec
  with_reducible exact h

end Langlands.TraceFormula
