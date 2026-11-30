import Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonAssembly
import Langlands.TraceFormula.CyclicScalarSplitAuxiliaryTests

/-! # Premises of the spherical trace comparison assembly

Four of the premises of `CyclicScalarSphericalTraceComparisonAssemblyStatement` in terms of
the data the factored comparison and the split auxiliary tests provide: the insertion of every
concordant pair at the distinguished place `v`, the volume normalization of the local Haar
data, membership of a fixed upper summand in the upper unit support, and nonvanishing of its
coefficient at `v`.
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

universe u uV uW


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance assemblyPremisesBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance assemblyPremisesBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance assemblyPremisesMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance assemblyPremisesMatrixBorel {R : Type*} [CommRing R]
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

private local instance assemblyPremisesBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance assemblyPremisesWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance assemblyPremisesWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance assemblyPremisesWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance assemblyPremisesBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance assemblyPremisesWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem assemblyPremisesWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => assemblyPremisesWeilCentral K L r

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

private local instance assemblyPremisesMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance assemblyPremisesMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance assemblyPremisesBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance assemblyPremisesBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance assemblyPremisesWeilLC (v : Vf) :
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

private local instance assemblyPremisesWeilTD (v : Vf) :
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

private local instance assemblyPremisesBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance assemblyPremisesWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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

private local instance assemblyPremisesBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance assemblyPremisesWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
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

set_option hygiene false in
local notation "UHA[" p "," q "]" => SphericalHeckeAlgebra (towerPadicField (p).1 (q).1) r

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] stableComparisonLocalSpaceAddCommGroup

private local instance assemblyPremisesUpperAlgebra (p : Vf) :
    Algebra (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance assemblyPremisesUpperModuleFinite (p : Vf) :
    Module.Finite (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr p)
private local instance assemblyPremisesUpperModuleTopology (p : Vf) :
    IsModuleTopology (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr p)
private local instance assemblyPremisesUpperT2 (p : Vf) :
    T2Space (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_t2Space_of_finite (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance assemblyPremisesUpperLC (p : Vf) :
    LocallyCompactSpace (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
    (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance assemblyPremisesUpperTD (p : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
    (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance assemblyPremisesLowerT2 (p : Vf) :
    T2Space (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) n
private local instance assemblyPremisesLowerLC (p : Vf) :
    LocallyCompactSpace (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) n
private local instance assemblyPremisesLowerTD (p : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) n

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  (s : Finset Vf) (v : s) (F : ∀ p : {p : s // p ≠ v}, CyclicFiniteTestPair K L r σ l H p.1.1)
  (c : ℝ) (q : FinitePlacesAbove L v.1) (hq : ∀ q' : FinitePlacesAbove L v.1, q' = q)
  (U : Langlands.Automorphic.CuspidalOperatorRealization L r)
  (Pu : Langlands.Automorphic.CuspidalSpectralPresentation.{u, uW} U)

set_option hygiene false in
local notation "Tail" => {p : Vf // p ∉ s}
set_option hygiene false in
local notation "Fv" => (v.1).adicCompletion K
set_option hygiene false in
local notation "Ev" => LocalBaseChangeAlgebra K L (.inr v.1)
set_option hygiene false in
local notation "αv" => localGalois K L σ (.inr v.1)
set_option hygiene false in
local notation "τw" => (Pu.localComponent q.1).representation.comp
  (uniqueFiniteLocalMatrixEquiv K L n v.1 q hq).toMonoidHom
set_option hygiene false in
local notation "Xv" => RegularNormConcordantPair (K := Fv) (L := Ev) (αv) l
  (finiteIntegralHaar K n v.1) (finiteWeilProductHaar K L n v.1)
set_option hygiene false in
local notation "SU" => cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s
set_option hygiene false in
local notation "SF" => cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s

omit [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] in
/-- Local Haar data equal to the normalized finite Haar measures at every finite place give
the integral subgroups mass one. -/
theorem cyclicFiniteHaarNormalization_of_normalized
    (hH : ∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
      H.upper (.inr p) = finiteWeilProductHaar K L n p) :
    CyclicFiniteHaarNormalization K L r H := by
  intro p
  rw [(hH p).1, (hH p).2]
  exact ⟨finiteIntegralHaar_self K n p, finiteWeilProductHaar_self K L n p⟩

omit [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] in
include q hq in
/-- With the local Haar data normalized at `v`, a cusp-form pair at `v₁` and an elliptic pair
at `v₂` among the fixed pairs `F` off `v`, every concordant regularly supported pair at `v` is
the local pair at `v` of matched finite tests at `s` whose local pairs off `v` are `F`. -/
theorem cyclicScalarAssembly_insert
    (hH : H.base (.inr v.1) = finiteIntegralHaar K n v.1 ∧
      H.upper (.inr v.1) = finiteWeilProductHaar K L n v.1)
    (v₁ v₂ : s) (h₁ : v₁ ≠ v) (h₂ : v₂ ≠ v) (q₁ : FinitePlacesAbove L v₁.1)
    (hF : HasVanishingConstantTerms ((F ⟨v₁, h₁⟩).lower : FiniteLocalGL K n v₁.1 → ℂ))
    (hE : HasVanishingConstantTerms ((F ⟨v₁, h₁⟩).upper q₁ : FiniteLocalGL L n q₁.1 → ℂ))
    (heF : IsEllipticSupported (F := v₂.1.adicCompletion K) (F ⟨v₂, h₂⟩).lower)
    (heE : IsSigmaEllipticSupported (localGalois K L σ (.inr v₂.1)) l
      (finiteWeilProductTest K L n v₂.1 (F ⟨v₂, h₂⟩).upper)) :
    ∀ x : Xv, ∃ P : CyclicMatchedFiniteTests K L r σ l H s,
      (P.localPair v).lower = x.val.2 ∧
      finiteWeilProductTest K L n v.1 (P.localPair v).upper = x.val.1 ∧
      ∀ p : {p : s // p ≠ v}, P.localPair p.1 = F p := by
  intro x
  obtain ⟨B, hBl, hBu⟩ := uniquePlaceCyclicFiniteTestPair σ l v.1 r H ⟨q, hq⟩ hH.1 hH.2
    x.val.1 x.val.2 x.property.1
  obtain ⟨P, -, -, -, hPv, hPoff⟩ := exists_matchedFiniteTests_insert_split K L r σ l H s v v₁ v₂
    h₁ h₂ q₁ F B hF hE heF heE
  exact ⟨P, (congrArg CyclicFiniteTestPair.lower hPv).trans hBl,
    (congrArg (fun B' : CyclicFiniteTestPair K L r σ l H v.1 =>
      finiteWeilProductTest K L n v.1 B'.upper) hPv).trans hBu, hPoff⟩

omit [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] in
/-- A fixed upper summand belongs to the upper unit support at every level `s` containing the
exceptional set of its twist factors. -/
def CyclicScalarUpperUnitSupportStatement (Q : Fixed) : Prop :=
  (C.twist Q).exceptional ⊆ s → Q ∈ SU

omit [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] in
/-- Proof of `CyclicScalarUpperUnitSupportStatement`: off the exceptional set of the twist
factors the integral subgroup has mass one, its fixed vectors form a line, and the twisting
operator fixes them, so the unit twisted trace is one. -/
theorem mem_cyclicScalarUpperUnitSupport (Q : Fixed) :
    CyclicScalarUpperUnitSupportStatement K L r σ mF mL D C hUE s Q := by
  intro hQ p hp
  have hpT : p ∉ (C.twist Q).exceptional := fun h => hp (hQ h)
  have hpU : p ∉ (C.upper Q).exceptional := fun h => hpT ((C.twist Q).exceptional_mono h)
  obtain ⟨hmass, hline⟩ := (C.upper Q).unitFixedLine p hpU
  have hfix := ((C.twist Q).unitNormalized p hpT).2
  rw [twistedDistribution_characteristic_of_fixes (μE p) (UE p) (hUE p) ((C.upper Q).ρ p)
    ((C.upper Q).admissible p) hmass ((C.twist Q).A p).toLinearMap hfix, hline]
  exact Nat.cast_ne_zero.mpr one_ne_zero

omit [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] in
/-- The coefficient at `v` of a fixed upper summand is nonzero when its archimedean twisted
trace and its local twisted traces at the places of `s` other than `v` on the pairs `F` are
nonzero and its twist factors are unexceptional outside `s`. -/
theorem cyclicScalarUpperAwayWeight_ne_zero (Q : Fixed) (hQ : (C.twist Q).exceptional ⊆ s)
    (harch : operatorTrace (E := (C.upper Q).H)
      (integratedIsometricAction μ∞E (C.upper Q).σ (C.upper Q).archNorm (C.upper Q).archMeas _
        hbE ∘L (C.twist Q).AInf) ≠ 0)
    (hloc : ∀ p : {p : s // p ≠ v},
      DE[Q] p.1.1 (weilSpectralFiniteTest K L r p.1.1
        (finiteWeilProductTest K L n p.1.1 (F p).upper)) ≠ 0) :
    cyclicScalarUpperAwayWeight K L r σ mF mL D C l A hUE hbE H s v F Q ≠ 0 := by
  have hu : s ∪ (C.twist Q).exceptional = s := Finset.union_eq_left.mpr hQ
  have hprod : (∏ p ∈ (s ∪ (C.twist Q).exceptional).erase v.1,
      DE[Q] p (cyclicScalarUpperAwayTest K L r σ l hUE H s v F p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hps : p ∈ s := by
      have := Finset.mem_of_mem_erase hp
      rwa [hu] at this
    have hne : (⟨p, hps⟩ : s) ≠ v := fun h => Finset.ne_of_mem_erase hp (congrArg Subtype.val h)
    have e : cyclicScalarUpperAwayTest K L r σ l hUE H s v F p =
        weilSpectralFiniteTest K L r p
          (finiteWeilProductTest K L n p (F ⟨⟨p, hps⟩, hne⟩).upper) := by
      simp only [cyclicScalarUpperAwayTest, hps, hne, ↓reduceDIte]
    exact fun h0 => hloc ⟨⟨p, hps⟩, hne⟩ ((congrArg (DE[Q] p) e).symm.trans h0)
  exact mul_ne_zero (mul_ne_zero (C.twist Q).scale_ne_zero harch) hprod

end Insertion

end Langlands.TraceFormula
