import Langlands.BaseChange.RegularNormTraceNonvanishing
import Langlands.BaseChange.RegularTransfer
import Langlands.BaseChange.CuspFormRingEquiv
import Langlands.BaseChange.SupercuspidalEllipticNormTest
import Langlands.BaseChange.SupercuspidalUnstableCuspTests
import Langlands.JacquetLanglands.PadicSquareIntegrabilityComparison
import Langlands.TraceFormula.CyclicSplitFiniteTest
import Langlands.TraceFormula.CyclicScalarLiftFromLowerFibre
import Langlands.TraceFormula.CyclicScalarUniquePlaceBridge
import Langlands.TraceFormula.PrimeCyclicFinitePlaceDichotomy
import Langlands.TraceFormula.RationalAuxiliaryNeighborhoods

/-! # Local matched finite tests for a lower cuspidal trace

At each finite place of a cyclic extension of prime degree the upper tests can be chosen
as tensors in the actual completion coordinates. A lower test detecting the local trace
can be chosen with regular support, and with elliptic support when it is supercuspidal.
It can be chosen with vanishing constant terms at a split supercuspidal place, and also at
a twist-unstable supercuspidal place with one place above it, assuming the local statements
`DiscreteSeriesSigmaLiftStatement`, `SigmaLiftSelfPairLFactorStatement` and
`CuspidalSigmaLiftExistenceStatement`. This module takes those three statements as premises
and does not prove them.
-/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.Hecke
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped Langlands.TraceFormula.PlaceCompletion

universe u uV uW

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

private local instance lowerTestMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance lowerTestMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ) (σ : L ≃ₐ[K] L) (l : ℕ)
  (H : CyclicLocalHaarData K L (r + 1)) (p : FinitePlace K)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Fv" => p.adicCompletion K
set_option hygiene false in
local notation "Ev" => LocalBaseChangeAlgebra K L (Sum.inr p)
set_option hygiene false in
local notation "Q" => FinitePlacesAbove L p
set_option hygiene false in
local notation "G" => GeneralLinear n Fv
set_option hygiene false in
local notation "GE" => GeneralLinear n Ev
set_option hygiene false in
local notation "α" => localGalois K L σ (Sum.inr p)
set_option hygiene false in
local notation "μF" => finiteIntegralHaar K n p
set_option hygiene false in
local notation "μE" => finiteWeilProductHaar K L n p
set_option hygiene false in
local notation "Pair" => CyclicFiniteTestPair K L r σ l H p

private local instance lowerTestAlgebra : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance lowerTestModuleTopology : IsModuleTopology Fv Ev :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr p)
private local instance lowerTestModuleFinite : Module.Finite Fv Ev :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr p)
private local instance lowerTestValuativeRel : ValuativeRel Fv :=
  (CompletionPadic.topologicalData p).valuativeRel
private local instance lowerTestLocalField : IsNonarchimedeanLocalField Fv :=
  (CompletionPadic.topologicalData p).localField
private local instance lowerTestCharZero : CharZero Fv :=
  charZero_of_injective_algebraMap (algebraMap K Fv).injective
private local instance lowerTestT2 : T2Space G := LocalFieldTopology.generalLinear_t2Space Fv n
private local instance lowerTestLC : LocallyCompactSpace G :=
  LocalFieldTopology.generalLinear_locallyCompactSpace Fv n
private local instance lowerTestTD : TotallyDisconnectedSpace G :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv n
private local instance lowerTestBaseHaar : (μF).IsHaarMeasure := finiteIntegralHaar_isHaar K n p
private local instance lowerTestWeilHaar : (μE).IsHaarMeasure := finiteWeilProductHaar_isHaar K L n p

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ G V) (hπ : IsAdmissible π)

variable {K L r σ l H p} in
/-- The lower test in a finite pair is supported on norm determinants and detects `π`. -/
def CyclicFiniteTestPair.DetectsLower (B : Pair) : Prop :=
  (∀ g : G, B.lower g ≠ 0 →
    GeneralLinear.determinant g ∈ (Units.map (Algebra.norm Fv : Ev →* Fv)).range) ∧
  Character.distribution μF π hπ B.lower ≠ 0

private abbrev lowerTestField_of_unique (q : Q) (hq : ∀ q' : Q, q' = q) : Field Ev := by
  let e := localPlaceAboveEquiv K L p q hq
  let hfield : IsField Ev := e.toRingEquiv.toMulEquiv.isField (Field.toIsField _)
  let ringEv : CommRing Ev := inferInstance
  exact { ringEv, hfield.toSemifield with
    qsmul := _
    qsmul_def := fun _ _ => rfl }

private theorem splitLowerPair (hH : H.base (.inr p) = μF ∧ H.upper (.inr p) = μE)
    (hl : l.Prime) (hs : IsCyclicShiftSplit K L Fv σ l)
    (f : SchwartzBruhat G) :
    ∃ B : Pair, B.lower = f ∧
      (HasVanishingConstantTerms (f : G → ℂ) →
        ∃ q : Q, HasVanishingConstantTerms (B.upper q : FiniteLocalGL L n q.1 → ℂ)) ∧
      (IsEllipticSupported (f : G → ℂ) →
        IsSigmaEllipticSupported α l (finiteWeilProductTest K L n p B.upper)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne_zero
  obtain ⟨X⟩ := nonempty_cyclicSplitFiniteCoordinates K L p σ m hs
  obtain ⟨A⟩ := nonempty_cyclicSplitFiniteTest K L p σ m n X f
  exact ⟨CyclicSplitFiniteTest.toPair K L p σ m X H hH A, rfl,
    fun hf => ⟨X.place 0, A.cusp hf⟩, A.elliptic⟩

omit [NumberField L] in
private theorem normDeterminant_of_split (hσ : IsCyclicAlgebra σ l) (hl : l.Prime)
    (hs : IsCyclicShiftSplit K L Fv σ l) (g : G) :
    GeneralLinear.determinant g ∈ (Units.map (Algebra.norm Fv : Ev →* Fv)).range := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne_zero
  obtain ⟨δ, ha⟩ := isNorm_localGalois_of_cyclicShiftSplit K L σ p m n hs g
  exact ⟨GeneralLinear.determinant δ,
    ha.norm_determinant_units_eq (isCyclicAlgebra_localGalois K L σ (m + 1) (.inr p) hσ)⟩

private theorem uniqueLowerPair (hH : H.base (.inr p) = μF ∧ H.upper (.inr p) = μE)
    (q : Q) (hq : ∀ q' : Q, q' = q)
    (φ : SchwartzBruhat GE) (f : SchwartzBruhat G) (hm : AreConcordant α l μF μE φ f) :
    ∃ B : Pair, B.lower = f ∧ finiteWeilProductTest K L n p B.upper = φ ∧
      (HasVanishingConstantTerms (φ : GE → ℂ) →
        HasVanishingConstantTerms (B.upper q : FiniteLocalGL L n q.1 → ℂ)) := by
  classical
  obtain ⟨B, hf, hφ⟩ := uniquePlaceCyclicFiniteTestPair (F := K) (E := L) σ l p r H
    ⟨q, hq⟩ hH.1 hH.2 φ f hm
  refine ⟨B, hf, hφ, ?_⟩
  intro hc
  let c := uniqueFiniteLocalMatrixEquiv K L n p q hq
  have hB : (B.upper q : FiniteLocalGL L n q.1 → ℂ) = (φ : GE → ℂ) ∘ c.symm := by
    funext g
    let : Unique Q := ⟨⟨q⟩, hq⟩
    have he := congrArg (fun f : SchwartzBruhat GE => f (c.symm g)) hφ
    change (∏ j, B.upper j (finiteTensorGLCoordinates K L p n (c.symm g) j)) = φ (c.symm g) at he
    rw [Fintype.prod_unique] at he
    change B.upper q (finiteTensorGLCoordinates K L p n (c.symm g) q) = φ (c.symm g) at he
    rw [← uniqueFiniteLocalMatrixEquiv_apply K L n p q hq] at he
    change B.upper q (c (c.symm g)) = φ (c.symm g) at he
    simpa only [c.apply_symm_apply, Function.comp_apply] using he
  rw [hB]
  let e := localPlaceAboveEquiv K L p q hq
  exact hasVanishingConstantTerms_comp_ringEquiv e.toRingEquiv.symm
    (continuous_localPlaceAboveEquiv_symm K L p q hq) (continuous_localPlaceAboveEquiv K L p q hq) hc

/-- A regularly supported, concordant finite test pair whose lower norm test detects `π`. -/
def CyclicLowerRegularNormPairStatement : Prop :=
  IsCyclicAlgebra σ l → l.Prime →
  H.base (.inr p) = μF ∧ H.upper (.inr p) = μE → π.IsIrreducible →
  ∃ B : Pair, B.DetectsLower π hπ ∧ IsRegularSupported (B.lower : G → ℂ)

theorem cyclicLowerRegularNormPair : CyclicLowerRegularNormPairStatement K L r σ l H p π hπ := by
  intro hσ hl hH hi
  have hα := isCyclicAlgebra_localGalois K L σ l (.inr p) hσ
  obtain ⟨f, hf, hoff, hnorm, htr⟩ := regularNormTraceNonvanishing Fv Ev α l n hα
    (Nat.succ_pos r) π hπ hi μF
  have hex : ∃ B : Pair, B.lower = f := by
    rcases primeCyclicFinitePlaceDichotomy K L σ l hl hσ p with ⟨hs, _⟩ | ⟨q, hq, _⟩
    · obtain ⟨B, he, _⟩ := splitLowerPair K L r σ l H p hH hl hs f
      exact ⟨B, he⟩
    · obtain ⟨φ, _, hm⟩ := (regularTransfer Fv Ev α l n hα μF μE).2 f hf hoff
      obtain ⟨B, he, _⟩ := uniqueLowerPair K L r σ l H p hH q hq φ f hm
      exact ⟨B, he⟩
  obtain ⟨B, he⟩ := hex
  exact ⟨B, ⟨he.symm ▸ hnorm, he.symm ▸ htr⟩, he.symm ▸ hf⟩

/-- A lower supercuspidal factor admits a detecting elliptic pair, including at the
non-split places where it has a norm-trivial self-twist. -/
def CyclicLowerEllipticNormPairStatement : Prop :=
  IsCyclicAlgebra σ l → l.Prime →
  H.base (.inr p) = μF ∧ H.upper (.inr p) = μE →
  GeneralLinear.IsSupercuspidal π → π.IsIrreducible →
  ∃ B : Pair, B.DetectsLower π hπ ∧ IsEllipticSupported (B.lower : G → ℂ) ∧
    IsSigmaEllipticSupported α l (finiteWeilProductTest K L n p B.upper)

theorem cyclicLowerEllipticNormPair : CyclicLowerEllipticNormPairStatement K L r σ l H p π hπ := by
  intro hσ hl hH hsc hi
  rcases primeCyclicFinitePlaceDichotomy K L σ l hl hσ p with ⟨hs, _⟩ | ⟨q, hq, _⟩
  · have hnorm := normDeterminant_of_split K L r σ l p hσ hl hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne_zero
    obtain ⟨X⟩ := nonempty_cyclicSplitFiniteCoordinates K L p σ m hs
    obtain ⟨f, ⟨A⟩, hf, htr⟩ :=
      (cyclicSplitFiniteAuxiliaryTests K L p σ m n X (Nat.succ_pos r) π hsc hi).2
    exact ⟨CyclicSplitFiniteTest.toPair K L p σ m X H hH A,
      ⟨fun g _ => hnorm g, htr⟩, hf, A.elliptic hf⟩
  · let : Field Ev := lowerTestField_of_unique K L p q hq
    have hα := isCyclicAlgebra_localGalois K L σ l (.inr p) hσ
    obtain ⟨f, φ, hf, hφ, hm, hnorm, htr⟩ := supercuspidalEllipticNormTest Fv Ev α l n hα
      (Nat.succ_pos r) π hsc hi μF μE
    obtain ⟨B, he, hgroup, _⟩ := uniqueLowerPair K L r σ l H p hH q hq φ f hm
    exact ⟨B, ⟨he.symm ▸ hnorm, he.symm ▸ htr⟩, he.symm ▸ hf, hgroup.symm ▸ hφ⟩

/-- The cuspidal auxiliary pair at a split or twist-unstable place, assuming the three local
sigma-lift statements. At a place with a single place above it, the hypothesis on `κ` gives a
norm-trivial character outside the self-twist stabilizer of `π`; that case uses the three
premises. -/
def CyclicLowerCuspidalNormPairStatement : Prop :=
  DiscreteSeriesSigmaLiftStatement.{u, u, uV, uW} →
  SigmaLiftSelfPairLFactorStatement.{u, u, uV, uW} →
  CuspidalSigmaLiftExistenceStatement.{u, u, uV, uW} →
  IsCyclicAlgebra σ l → l.Prime →
  H.base (.inr p) = μF ∧ H.upper (.inr p) = μE →
  GeneralLinear.IsSupercuspidal π → π.IsIrreducible →
  (∀ q : Q, (∀ q' : Q, q' = q) →
    ∃ κ : Fvˣ →* ℂˣ, IsNormTrivial Ev κ ∧
      ¬ Nonempty (π.Equiv (twist (κ.comp GeneralLinear.determinant) π))) →
  ∃ B : Pair, B.DetectsLower π hπ ∧ HasVanishingConstantTerms (B.lower : G → ℂ) ∧
    ∃ q : Q, HasVanishingConstantTerms (B.upper q : FiniteLocalGL L n q.1 → ℂ)

theorem cyclicLowerCuspidalNormPair :
    CyclicLowerCuspidalNormPairStatement.{u, uV, uW} K L r σ l H p π hπ := by
  intro hExist hSelf hConverse hσ hl hH hsc hi hκ
  rcases primeCyclicFinitePlaceDichotomy K L σ l hl hσ p with ⟨hs, _⟩ | ⟨q, hq, _⟩
  · have hnorm := normDeterminant_of_split K L r σ l p hσ hl hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne_zero
    obtain ⟨X⟩ := nonempty_cyclicSplitFiniteCoordinates K L p σ m hs
    obtain ⟨f, ⟨A⟩, hf, htr⟩ :=
      (cyclicSplitFiniteAuxiliaryTests K L p σ m n X (Nat.succ_pos r) π hsc hi).1
    exact ⟨CyclicSplitFiniteTest.toPair K L p σ m X H hH A,
      ⟨fun g _ => hnorm g, ne_of_eq_of_ne htr one_ne_zero⟩,
      hf, X.place 0, A.cusp hf⟩
  · let : Field Ev := lowerTestField_of_unique K L p q hq
    let := LocalField.FiniteExtension.valuativeRel Fv Ev
    have := LocalField.FiniteExtension.isLocalField_of_isModuleTopology Fv Ev
    have hα := isCyclicAlgebra_localGalois K L σ l (.inr p) hσ
    obtain ⟨κ, hnormκ, hunstable⟩ := hκ q hq
    have hes := padicSupercuspidalEssentialSquareIntegrability _ (CompletionPadic.padicField p)
      (CompletionPadic.topologicalData p) n (Nat.succ_pos r) V π hi hsc
    obtain ⟨f, φ, hf, hφ, hm, hn, htr⟩ :=
      supercuspidalUnstableCuspTests hExist hSelf hConverse Fv Ev α l n hα hl
        (Nat.succ_pos r) π hsc hi hes κ hnormκ hunstable μF μE
    obtain ⟨B, he, _, hB⟩ := uniqueLowerPair K L r σ l H p hH q hq φ f hm
    exact ⟨B, ⟨he.symm ▸ hn, he.symm ▸ htr⟩, he.symm ▸ hf, q, hB hφ⟩

section Presentation

open Langlands.Automorphic

private local instance lowerTestRationalGroup {F : Type u} [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (RationalInvariantFunctions F m) := Submodule.addCommGroup _
private local instance lowerTestContinuousGroup {F : Type u} [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F m) := Submodule.addCommGroup _
private local instance lowerTestSmoothGroup {F : Type u} [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F m) := Submodule.addCommGroup _
private local instance lowerTestFormsGroup {F : Type u} [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance lowerTestLocalGroup {F : Type u} [Field F] [NumberField F] {m : ℕ}
    {v : FinitePlace F} (A : LocalRealization F m v) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient K)]

attribute [local instance] Classical.decEq

/-- Assuming the three local sigma-lift statements, assemble the detecting cusp pair at `a`,
the elliptic pair at `b`, and regular pairs at the remaining finite places of the level. -/
theorem hasCyclicScalarDetectingFiniteTests
    (hExist : DiscreteSeriesSigmaLiftStatement.{u, u, u, uW})
    (hSelf : SigmaLiftSelfPairLFactorStatement.{u, u, u, uW})
    (hConverse : CuspidalSigmaLiftExistenceStatement.{u, u, u, uW})
    (hσ : IsCyclicAlgebra σ l) (hl : l.Prime)
    {S : CuspidalOperatorRealization K r} (P : CuspidalSpectralPresentation.{u, uV} S)
    (hi : ∀ v, (P.localComponent v).IsIrreducible)
    (a b : FinitePlace K) (hab : a ≠ b)
    (ha : (P.localComponent a).IsSupercuspidal)
    (hb : (P.localComponent b).IsSupercuspidal)
    (hκ : ∀ q : FinitePlacesAbove L a, (∀ q' : FinitePlacesAbove L a, q' = q) →
      ∃ κ : (a.adicCompletion K)ˣ →* ℂˣ,
        IsNormTrivial (LocalBaseChangeAlgebra K L (.inr a)) κ ∧
          ¬ Nonempty ((P.localComponent a).representation.Equiv
            (twist (κ.comp GeneralLinear.determinant) (P.localComponent a).representation))) :
    HasCyclicScalarDetectingFiniteTests K L r σ l S P {a, b} := by
  intro hadm t ht H hH
  let a' : t := ⟨a, ht (by simp)⟩
  let b' : t := ⟨b, ht (by simp)⟩
  have hab' : a' ≠ b' := fun e => hab (congrArg Subtype.val e)
  have hSCa := ((P.localComponent a).isSupercuspidal_iff_representation).mp ha
  have hSCb := ((P.localComponent b).isSupercuspidal_iff_representation).mp hb
  obtain ⟨Ba, hBa, hCa, q, hCq⟩ := cyclicLowerCuspidalNormPair K L r σ l H a
    (P.localComponent a).representation (hadm a)
    hExist hSelf hConverse hσ hl (hH a) hSCa.2 hSCa.1 hκ
  obtain ⟨Bb, hBb, hEb, hEupper⟩ := cyclicLowerEllipticNormPair K L r σ l H b
    (P.localComponent b).representation (hadm b) hσ hl (hH b) hSCb.2 hSCb.1
  have hreg (v : t) : ∃ B : CyclicFiniteTestPair K L r σ l H v.1,
      B.DetectsLower (P.localComponent v.1).representation (hadm v.1) := by
    obtain ⟨B, hB, _⟩ := cyclicLowerRegularNormPair K L r σ l H v.1
      (P.localComponent v.1).representation (hadm v.1) hσ hl (hH v.1) (hi v.1)
    exact ⟨B, hB⟩
  choose R hR using hreg
  let A (v : t) : CyclicFiniteTestPair K L r σ l H v.1 :=
    if h : v = a' then h.symm ▸ Ba else if h : v = b' then h.symm ▸ Bb else R v
  have hA₁ : A a' = Ba := by simp [A]
  have hA₂ : A b' = Bb := by simp [A, hab'.symm]
  have hA (v : t) : (A v).DetectsLower (P.localComponent v.1).representation (hadm v.1) := by
    by_cases h : v = a'
    · subst v
      rw [hA₁]
      exact hBa
    by_cases h' : v = b'
    · subst v
      rw [hA₂]
      exact hBb
    · simpa only [A, dite_eq_right h, dite_eq_right h'] using hR v
  obtain ⟨B, _, _, _, hpair⟩ := exists_matchedFiniteTests_of_localPairs A b' a' q
    (hA₂.symm ▸ hEb) (hA₂.symm ▸ hEupper) (hA₁.symm ▸ hCa) (hA₁.symm ▸ hCq)
  have he (v : t) : B.lower v = (A v).lower := congrArg CyclicFiniteTestPair.lower (hpair v)
  refine ⟨B, fun v g hg => (hA v).1 g ?_, fun v => ?_⟩
  · rwa [← he v]
  · rw [he v]
    exact (hA v).2

end Presentation

end Langlands.TraceFormula
