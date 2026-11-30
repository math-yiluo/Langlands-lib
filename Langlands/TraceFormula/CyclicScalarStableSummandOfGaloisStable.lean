import Langlands.TraceFormula.CyclicScalarStableSummand

/-! # The fixed cuspidal summand of a Galois-stable split-centre-trivial realization

For a cyclic extension `L/K` of number fields with generator `σ`, a cuspidal realization `U` of
`GL_(r+1)` over `L` whose class is fixed by `σ` and which is trivial on the split centre
determines a unique twist-fixed summand of the cuspidal spectrum of the Weil restriction of
`GL_(r+1)`, the closure of the `L²` classes of the vectors of `U`
(`CyclicScalarStableSummandOfGaloisStableStatement`). This is the selection of
`CyclicScalarStableSummand` with the Galois stability of the class supplied directly. See the
paired Markdown. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Automorphic.Unramified Langlands.Global.CuspidalPairPoles Langlands.Analysis
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.BaseChange
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula

open WeilGeneralLinearCuspidalTransport GlobalizationTensor

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance stableGaloisRationalGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance stableGaloisContinuousGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance stableGaloisSmoothGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance stableGaloisFormsGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance stableGaloisRealizationGroup (F : Type u) [Field F] [NumberField F]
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

private local instance stableGaloisWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance stableGaloisWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance stableGaloisWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance stableGaloisWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem stableGaloisWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcE" => stableGaloisWeilCentral K L r
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

variable (σ : L ≃ₐ[K] L)

variable [CompactSpace (AdeleQuotient L)]
  (D : CyclicScalarCuspidalSpectra K L r σ) (U : CuspidalOperatorRealization L r)

/-- **The fixed summand of a Galois-stable realization.** Let `U` be a cuspidal realization of
`GL_(r+1)` over `L` whose class is fixed by `σ` and which is trivial on the split centre. Then
there is exactly one summand `Q` of the decomposition `D` fixed by the twist permutation with a
linear map `Φ` from the space of `U` to the cuspidal `L²` space sending each vector to the class
of the function it induces on the positive rational quotient (`IsWeilFormClass`) and with the
closure of the image of `Φ` equal to `Q`. -/
def CyclicScalarStableSummandOfGaloisStableStatement : Prop :=
  U.isoClass.IsGaloisStable σ →
  IsTrivialOnSplitCentre U →
  ∃! Q : D.twisted, D.perm Q = Q ∧ ∃ Φ : U.Space →ₗ[ℂ] SE,
    (∀ f, IsWeilFormClass K L r Z zE (Φ f).val (U.realization.toContinuous f)) ∧
    (LinearMap.range Φ).topologicalClosure = Q.val

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
set_option maxHeartbeats 11500000 in
/-- The vectors of `U` descend to the positive quotient by triviality on the split centre
(`generalLinearCuspidalForm_descends_of_splitCentre`), and `weilCuspidalStableSummandSelection`
selects the summand. -/
theorem cyclicScalarStableSummandOfGaloisStable :
    CyclicScalarStableSummandOfGaloisStableStatement K L r σ D U := by
  unfold CyclicScalarStableSummandOfGaloisStableStatement
  intro hs hU
  let : IsAffine (W).X.left := stableGaloisWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := stableGaloisWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := stableGaloisWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    stableGaloisWeilUnimodular K L r
  let : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  have hpos := map_positiveImage K L r Z zE hiE PUnit zIso hcE
  have hdesc (f : U.Space) :=
    (descends_iff K L r Z zE hpos (U.realization.toContinuous f)).mpr
      (generalLinearCuspidalForm_descends_of_splitCentre L r U hU f)
  have h := weilCuspidalStableSummandSelection K L r parabolicDynamic hGE Z zE hiE PUnit zIso hcE
    σ D.hΘ D.hΘμ U hs hdesc D.twisted D.perm D.twisted_irreducible D.twisted_sum D.perm_spec
  with_reducible exact h

end Langlands.TraceFormula
