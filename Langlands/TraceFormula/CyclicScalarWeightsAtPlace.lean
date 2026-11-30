import Langlands.TraceFormula.CyclicScalarSphericalInsertion
import Langlands.TraceFormula.MatchedFiniteTestInsertion

/-! # The weights of the factored cyclic comparison at one place of the level

The lower and upper weights `cyclicScalarLowerWeight` and `cyclicScalarUpperWeight` of a
family of matched finite tests at a level `t` are products of local (twisted) traces. At a
place `v` of `t`, each weight is the trace factor at `v` times a coefficient that depends only
on the local test pairs at the other places of `t`.
-/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke Langlands.Unramified
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj BigOperators

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uV


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance weightsAtPlaceBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance weightsAtPlaceBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance weightsAtPlaceMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance weightsAtPlaceMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "zF" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
set_option hygiene false in
local notation "zE" => weilGeneralLinearScalarMap K L r
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "hGF" => isConnectedReductive_generalLinear K (Fin (r + 1))
set_option hygiene false in
local notation "hGE" => cyclicWeilGroup_isConnectedReductive K L r

private local instance weightsAtPlaceBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance weightsAtPlaceWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance weightsAtPlaceWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance weightsAtPlaceWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance weightsAtPlaceBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance weightsAtPlaceWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem weightsAtPlaceWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => weightsAtPlaceWeilCentral K L r

variable (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K
set_option hygiene false in
local notation "UF" => baseSpectralIntegralSubgroup K n
set_option hygiene false in
local notation "UE" => weilSpectralIntegralSubgroup K L n
set_option hygiene false in
local notation "μF" => baseSpectralFiniteHaar K n
set_option hygiene false in
local notation "μE" => weilSpectralFiniteHaar K L n
set_option hygiene false in
local notation "dF" => GeneralLinearGroupPoints.infiniteHomeomorph K n
set_option hygiene false in
local notation "dE" => cyclicWeilInfiniteHomeomorph K L r

private local instance weightsAtPlaceMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance weightsAtPlaceMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance weightsAtPlaceBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance weightsAtPlaceBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance weightsAtPlaceWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := by
  let Fv := v.adicCompletion K
  let Ev := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (generalLinear_locallyCompactSpace_of_finite Fv Ev n)

private local instance weightsAtPlaceWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let Fv := v.adicCompletion K
  let Ev := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev) :=
    generalLinear_totallyDisconnectedSpace_of_finite Fv Ev n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance weightsAtPlaceBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance weightsAtPlaceWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "m∞F" => infiniteAdelicProductHaar K n mF
set_option hygiene false in
local notation "m∞E" => infiniteAdelicProductHaar L n mL
set_option hygiene false in
local notation "μ∞F" => (m∞F).map (dF).symm
set_option hygiene false in
local notation "μ∞E" => (m∞E).map (dE).symm
set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance weightsAtPlaceBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance weightsAtPlaceWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

section Insertion

attribute [local instance] Classical.decEq

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  (l : ℕ) (A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL)
  (hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
  (hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))))

set_option hygiene false in
local notation "bF" => archimedeanConvolutionValue K n mF A.lower
set_option hygiene false in
local notation "bE" => archimedeanConvolutionValue L n mL A.upper

variable (hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F)
  (hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E)
  (H : CyclicLocalHaarData K L n)


set_option hygiene false in
local notation "DE[" Q "]" => fun (p : Vf) (φ : SchwartzBruhat (PlaceGroupPoints K W (.inr p))) =>
  twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
    ((C.twist Q).A p).toLinearMap φ
set_option hygiene false in
local notation "cE[" Q "]" => (C.twist Q).scale * operatorTrace (E := (C.upper Q).H)
  (integratedIsometricAction μ∞E (C.upper Q).σ (C.upper Q).archNorm (C.upper Q).archMeas _ hbE ∘L
    (C.twist Q).AInf)
set_option hygiene false in
local notation "DF[" Q "]" => fun (p : Vf) (f : SchwartzBruhat (PlaceGroupPoints K G (.inr p))) =>
  Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p) f
set_option hygiene false in
local notation "cF[" Q "]" => ((C.lower Q).scale : ℂ) * operatorTrace (E := (C.lower Q).H)
  (integratedIsometricAction μ∞F (C.lower Q).σ (C.lower Q).archNorm (C.lower Q).archMeas _ hbF)

variable (t : Finset Vf) (v : t)
  (F : ∀ p : {p : t // p ≠ v}, CyclicFiniteTestPair K L r σ l H p.1.1)

/-- The upper local test at a finite place `p` determined by test pairs `F` at the places of
`t` other than `v`: the grouped upper test of `F` at the places of `t` other than `v`, and the
indicator of the integral subgroup elsewhere (in particular at `v`). -/
def cyclicScalarUpperAwayTest (p : Vf) : SchwartzBruhat (PlaceGroupPoints K W (.inr p)) :=
  if hp : p ∈ t then
    if hv : (⟨p, hp⟩ : t) = v then TestFunction.characteristic (UE p).isClopen (hUE p)
    else weilSpectralFiniteTest K L r p (finiteWeilProductTest K L n p (F ⟨⟨p, hp⟩, hv⟩).upper)
  else TestFunction.characteristic (UE p).isClopen (hUE p)

/-- The lower local test at a finite place `p` determined by test pairs `F` at the places of
`t` other than `v`: the lower test of `F` at the places of `t` other than `v`, and the
indicator of the integral subgroup elsewhere (in particular at `v`). -/
def cyclicScalarLowerAwayTest (p : Vf) : SchwartzBruhat (PlaceGroupPoints K G (.inr p)) :=
  if hp : p ∈ t then
    if hv : (⟨p, hp⟩ : t) = v then TestFunction.characteristic (UF p).isClopen (hUF p)
    else baseSpectralFiniteTest K n p (F ⟨⟨p, hp⟩, hv⟩).lower
  else TestFunction.characteristic (UF p).isClopen (hUF p)

/-- The coefficient of the trace factor at `v` in the twisted weight of a fixed upper summand:
the summand scale times its archimedean twisted trace times its local twisted traces at the
places of `t ∪ exceptional` other than `v`, on the tests determined by `F`. -/
def cyclicScalarUpperAwayWeight (Q : Fixed) : ℂ :=
  cE[Q] * ∏ p ∈ (t ∪ (C.twist Q).exceptional).erase v.1,
    DE[Q] p (cyclicScalarUpperAwayTest K L r σ l hUE H t v F p)

/-- The coefficient of the trace factor at `v` in the ordinary weight of a lower summand: the
summand scale times its archimedean trace times its local traces at the places of
`t ∪ exceptional` other than `v`, on the tests determined by `F`. -/
def cyclicScalarLowerAwayWeight (Q : D.ordinary) : ℂ :=
  cF[Q] * ∏ p ∈ (t ∪ (C.lower Q).exceptional).erase v.1,
    DF[Q] p (cyclicScalarLowerAwayTest K L r σ l hUF H t v F p)

/-- The grouped upper test of matched finite tests at a place of their level is the product
test of their local pair there. -/
private theorem finiteWeilLocalTensorTest_eq_localPair
    (P : CyclicMatchedFiniteTests K L r σ l H t) (p : t) :
    finiteWeilLocalTensorTest K L n t P.upper p =
      finiteWeilProductTest K L n p.1 (P.localPair p).upper :=
  rfl

/-- At a place `v` of the level `t`, the twisted weight of a fixed upper summand is its
coefficient at `v`, determined by the local pairs at the other places of `t`, times its
twisted trace factor at `v`. -/
theorem cyclicScalarUpperWeight_eq_away (P : CyclicMatchedFiniteTests K L r σ l H t)
    (hP : ∀ p : {p : t // p ≠ v}, P.localPair p.1 = F p) (Q : Fixed) :
    cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t P Q =
      cyclicScalarUpperAwayWeight K L r σ mF mL D C l A hUE hbE H t v F Q *
        DE[Q] v.1 (weilSpectralFiniteTest K L r v.1
          (finiteWeilProductTest K L n v.1 (P.localPair v).upper)) := by
  have hmem : v.1 ∈ t ∪ (C.twist Q).exceptional := Finset.mem_union_left _ v.2
  let k : Vf → ℂ := fun p => if p = v.1 then
      DE[Q] v.1 (weilSpectralFiniteTest K L r v.1
        (finiteWeilProductTest K L n v.1 (P.localPair v).upper))
    else DE[Q] p (cyclicScalarUpperAwayTest K L r σ l hUE H t v F p)
  have hpt (p : ↥(t ∪ (C.twist Q).exceptional)) :
      DE[Q] p.1 (padRestrictedFiniteTests K UE hUE
        (fun p : t => weilSpectralFiniteTest K L r p.1
          (finiteWeilLocalTensorTest K L n t P.upper p)) p) = k p.1 := by
    obtain ⟨p, hpu⟩ := p
    by_cases hpv : p = v.1
    · subst hpv
      have e1 : padRestrictedFiniteTests K UE hUE
          (fun p : t => weilSpectralFiniteTest K L r p.1
            (finiteWeilLocalTensorTest K L n t P.upper p)) ⟨v.1, hpu⟩ =
          weilSpectralFiniteTest K L r v.1 (finiteWeilLocalTensorTest K L n t P.upper v) := by
        simp only [padRestrictedFiniteTests, v.2, ↓reduceDIte]
      have hk : k v.1 = DE[Q] v.1 (weilSpectralFiniteTest K L r v.1
          (finiteWeilProductTest K L n v.1 (P.localPair v).upper)) :=
        ite_eq_left_of_eq_true _ _ (eq_true rfl)
      exact (congrArg (DE[Q] v.1) (e1.trans (congrArg (weilSpectralFiniteTest K L r v.1)
        (finiteWeilLocalTensorTest_eq_localPair K L r σ l H t P v)))).trans hk.symm
    · have hk : k p = DE[Q] p (cyclicScalarUpperAwayTest K L r σ l hUE H t v F p) :=
        ite_eq_right_of_eq_false _ _ (eq_false hpv)
      by_cases hpt : p ∈ t
      · have hne : (⟨p, hpt⟩ : t) ≠ v := fun h => hpv (congrArg Subtype.val h)
        have hF := hP ⟨⟨p, hpt⟩, hne⟩
        have e1 : padRestrictedFiniteTests K UE hUE
            (fun p : t => weilSpectralFiniteTest K L r p.1
              (finiteWeilLocalTensorTest K L n t P.upper p)) ⟨p, hpu⟩ =
            weilSpectralFiniteTest K L r p (finiteWeilLocalTensorTest K L n t P.upper ⟨p, hpt⟩) := by
          simp only [padRestrictedFiniteTests, hpt, ↓reduceDIte]
        have e2 : cyclicScalarUpperAwayTest K L r σ l hUE H t v F p =
            weilSpectralFiniteTest K L r p
              (finiteWeilProductTest K L n p (F ⟨⟨p, hpt⟩, hne⟩).upper) := by
          simp only [cyclicScalarUpperAwayTest, hpt, hne, ↓reduceDIte]
        have e3 : finiteWeilLocalTensorTest K L n t P.upper ⟨p, hpt⟩ =
            finiteWeilProductTest K L n p (F ⟨⟨p, hpt⟩, hne⟩).upper :=
          (finiteWeilLocalTensorTest_eq_localPair K L r σ l H t P ⟨p, hpt⟩).trans
            (congrArg (fun B : CyclicFiniteTestPair K L r σ l H p =>
              finiteWeilProductTest K L n p B.upper) hF)
        exact (congrArg (DE[Q] p) (e1.trans (congrArg (weilSpectralFiniteTest K L r p) e3))).trans
          ((congrArg (DE[Q] p) e2).symm.trans hk.symm)
      · have e1 : padRestrictedFiniteTests K UE hUE
            (fun p : t => weilSpectralFiniteTest K L r p.1
              (finiteWeilLocalTensorTest K L n t P.upper p)) ⟨p, hpu⟩ =
            TestFunction.characteristic (UE p).isClopen (hUE p) := by
          simp only [padRestrictedFiniteTests, hpt, ↓reduceDIte]
        have e2 : cyclicScalarUpperAwayTest K L r σ l hUE H t v F p =
            TestFunction.characteristic (UE p).isClopen (hUE p) := by
          simp only [cyclicScalarUpperAwayTest, hpt, ↓reduceDIte]
        exact (congrArg (DE[Q] p) (e1.trans e2.symm)).trans hk.symm
  have hprod : (∏ p : ↥(t ∪ (C.twist Q).exceptional), DE[Q] p.1 (padRestrictedFiniteTests K UE hUE
        (fun p : t => weilSpectralFiniteTest K L r p.1
          (finiteWeilLocalTensorTest K L n t P.upper p)) p)) =
      (∏ p ∈ (t ∪ (C.twist Q).exceptional).erase v.1, DE[Q] p (cyclicScalarUpperAwayTest K L r σ l hUE H t v F p)) *
        DE[Q] v.1 (weilSpectralFiniteTest K L r v.1
          (finiteWeilProductTest K L n v.1 (P.localPair v).upper)) := by
    calc _ = ∏ p : ↥(t ∪ (C.twist Q).exceptional), k p.1 := Finset.prod_congr rfl fun p _ => hpt p
      _ = ∏ p ∈ t ∪ (C.twist Q).exceptional, k p := Finset.prod_coe_sort (t ∪ (C.twist Q).exceptional) k
      _ = k v.1 * ∏ p ∈ (t ∪ (C.twist Q).exceptional).erase v.1, k p := (Finset.mul_prod_erase (t ∪ (C.twist Q).exceptional) k hmem).symm
      _ = (∏ p ∈ (t ∪ (C.twist Q).exceptional).erase v.1, k p) * k v.1 := mul_comm _ _
      _ = _ := congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun p hp => by
            simp only [k, Finset.ne_of_mem_erase hp, ↓reduceIte])
          (by simp only [k, ↓reduceIte])
  simp only [cyclicScalarUpperWeight, cyclicScalarUpperAwayWeight]
  exact (congrArg (fun x => cE[Q] * x) hprod).trans (mul_assoc _ _ _).symm

/-- At a place `v` of the level `t`, the ordinary weight of a lower summand is its
coefficient at `v`, determined by the local pairs at the other places of `t`, times its
trace factor at `v`. -/
theorem cyclicScalarLowerWeight_eq_away (P : CyclicMatchedFiniteTests K L r σ l H t)
    (hP : ∀ p : {p : t // p ≠ v}, P.localPair p.1 = F p) (Q : D.ordinary) :
    cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P Q =
      cyclicScalarLowerAwayWeight K L r σ mF mL D C l A hUF hbF H t v F Q *
        DF[Q] v.1 (baseSpectralFiniteTest K n v.1 (P.localPair v).lower) := by
  have hmem : v.1 ∈ t ∪ (C.lower Q).exceptional := Finset.mem_union_left _ v.2
  let k : Vf → ℂ := fun p => if p = v.1 then
      DF[Q] v.1 (baseSpectralFiniteTest K n v.1 (P.localPair v).lower)
    else DF[Q] p (cyclicScalarLowerAwayTest K L r σ l hUF H t v F p)
  have hpt (p : ↥(t ∪ (C.lower Q).exceptional)) :
      DF[Q] p.1 (padRestrictedFiniteTests K UF hUF
        (fun p : t => baseSpectralFiniteTest K n p.1 (P.lower p)) p) = k p.1 := by
    obtain ⟨p, hpu⟩ := p
    by_cases hpv : p = v.1
    · subst hpv
      simp only [k, padRestrictedFiniteTests, v.2, ↓reduceDIte, ↓reduceIte]
      rfl
    · by_cases hpt : p ∈ t
      · have hne : (⟨p, hpt⟩ : t) ≠ v := fun h => hpv (congrArg Subtype.val h)
        have hF := hP ⟨⟨p, hpt⟩, hne⟩
        simp only [k, padRestrictedFiniteTests, cyclicScalarLowerAwayTest, hpt, hne, hpv,
          ↓reduceDIte, ↓reduceIte]
        rw [← hF]
        rfl
      · simp only [k, padRestrictedFiniteTests, cyclicScalarLowerAwayTest, hpt, hpv,
          ↓reduceDIte, ↓reduceIte]
  have hprod : (∏ p : ↥(t ∪ (C.lower Q).exceptional), DF[Q] p.1 (padRestrictedFiniteTests K UF hUF
        (fun p : t => baseSpectralFiniteTest K n p.1 (P.lower p)) p)) =
      (∏ p ∈ (t ∪ (C.lower Q).exceptional).erase v.1, DF[Q] p (cyclicScalarLowerAwayTest K L r σ l hUF H t v F p)) *
        DF[Q] v.1 (baseSpectralFiniteTest K n v.1 (P.localPair v).lower) := by
    calc _ = ∏ p : ↥(t ∪ (C.lower Q).exceptional), k p.1 := Finset.prod_congr rfl fun p _ => hpt p
      _ = ∏ p ∈ t ∪ (C.lower Q).exceptional, k p := Finset.prod_coe_sort (t ∪ (C.lower Q).exceptional) k
      _ = k v.1 * ∏ p ∈ (t ∪ (C.lower Q).exceptional).erase v.1, k p := (Finset.mul_prod_erase (t ∪ (C.lower Q).exceptional) k hmem).symm
      _ = (∏ p ∈ (t ∪ (C.lower Q).exceptional).erase v.1, k p) * k v.1 := mul_comm _ _
      _ = _ := congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun p hp => by
            simp only [k, Finset.ne_of_mem_erase hp, ↓reduceIte])
          (by simp only [k, ↓reduceIte])
  simp only [cyclicScalarLowerWeight, cyclicScalarLowerAwayWeight]
  exact (congrArg (fun x => cF[Q] * x) hprod).trans (mul_assoc _ _ _).symm

/-- **The weights at one place of the level.** For matched finite tests `P` at the level `t`
whose local pairs at the places of `t` other than `v` are the given pairs `F`, the twisted
weight of every fixed upper summand and the ordinary weight of every lower summand are their
coefficients determined by `F` (`cyclicScalarUpperAwayWeight`, `cyclicScalarLowerAwayWeight`)
times their (twisted) trace factors at `v`. -/
def CyclicScalarWeightsAtPlaceStatement : Prop :=
  ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
    (∀ p : {p : t // p ≠ v}, P.localPair p.1 = F p) →
    (∀ Q : Fixed, cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t P Q =
      cyclicScalarUpperAwayWeight K L r σ mF mL D C l A hUE hbE H t v F Q *
        DE[Q] v.1 (weilSpectralFiniteTest K L r v.1
          (finiteWeilProductTest K L n v.1 (P.localPair v).upper))) ∧
    (∀ Q : D.ordinary, cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P Q =
      cyclicScalarLowerAwayWeight K L r σ mF mL D C l A hUF hbF H t v F Q *
        DF[Q] v.1 (baseSpectralFiniteTest K n v.1 (P.localPair v).lower))

/-- Proof of `CyclicScalarWeightsAtPlaceStatement`. -/
theorem cyclicScalarWeightsAtPlace :
    CyclicScalarWeightsAtPlaceStatement K L r σ mF mL D C l A hUF hUE hbF hbE H t v F :=
  fun P hP => ⟨fun Q => cyclicScalarUpperWeight_eq_away K L r σ mF mL D C l A hUE hbE H t v F P hP Q,
    fun Q => cyclicScalarLowerWeight_eq_away K L r σ mF mL D C l A hUF hbF H t v F P hP Q⟩

end Insertion

end Langlands.TraceFormula
