import Langlands.TraceFormula.CyclicSplitFiniteTest
import Langlands.TraceFormula.CyclicPureFiniteNormTest
import Langlands.TraceFormula.CyclicFibreNormTrace
import Langlands.Automorphic.SupercuspidalComponentRepresentation

/-! # Norm-supported matched finite tests for the cyclic lift -/

noncomputable section

universe u

open MeasureTheory
open Langlands.Automorphic Langlands.BaseChange Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 350000

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ) (σ : L ≃ₐ[K] L) (m : ℕ)
  (H : CyclicLocalHaarData K L (r + 1))

local notation "n" => (r + 1)
set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K

private local instance (p : Vf) : Algebra (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)

private local instance (p : Vf) : T2Space (FiniteLocalGL K n p) :=
  (FiniteAdelicGL.localGL_flathTopology p r).1
private local instance (p : Vf) : LocallyCompactSpace (FiniteLocalGL K n p) :=
  (FiniteAdelicGL.localGL_flathTopology p r).2.1
private local instance (p : Vf) : TotallyDisconnectedSpace (FiniteLocalGL K n p) :=
  (FiniteAdelicGL.localGL_flathTopology p r).2.2.1
private local instance (p : Vf) : (finiteWeilProductHaar K L n p).IsHaarMeasure :=
  finiteWeilProductHaar_isHaar K L n p

private local instance : AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance : AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance : AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance : AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance {p : Vf} (R : LocalRealization K n p) : AddCommGroup R.Space :=
  Submodule.addCommGroup _

/-- The nonzero values of a finite local test occur at matrices with norm determinant. -/
def CyclicNormSupported (p : Vf) (f : SchwartzBruhat (FiniteLocalGL K n p)) : Prop :=
  ∀ g, f g ≠ 0 → GeneralLinear.determinant g ∈ (Units.map (Algebra.norm (p.adicCompletion K) :
    (p.adicCompletion K ⊗[K] L) →* p.adicCompletion K)).range

omit [FiniteDimensional K L] in
/-- Every test is norm-supported at a place with cyclic shift split coordinates. -/
theorem cyclicNormSupported_of_split (p : Vf)
    (X : CyclicSplitFiniteCoordinates K L p σ m) (f : SchwartzBruhat (FiniteLocalGL K n p)) :
    CyclicNormSupported K L r p f := by
  intro g _
  let q := X.place 0
  let : q.1.asIdeal.LiesOver p.asIdeal := q.2
  exact mem_range_tensorNorm_of_bijective p q
    ⟨(FiniteExtension.completionMap p q.1).injective,
      algebraMap_surjective_of_coordinates p X.place X.algebraEquiv X.component q⟩
    (GeneralLinear.determinant g)

variable (s : Finset Vf)

set_option hygiene false in
local notation "HM" => ∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
  H.upper (.inr p) = finiteWeilProductHaar K L n p
set_option hygiene false in
local notation "Pair[" p "]" => CyclicFiniteTestPair K L r σ (m + 1) H (p).1
set_option hygiene false in
local notation "Arrays" => CyclicMatchedFiniteTests K L r σ (m + 1) H s

/-- The finite reference tests have nonzero trace against the supplied lower components.
The two split supercuspidal components provide the cusp-form and elliptic pairs. -/
def CyclicLiftMatchedFiniteTestsStatement : Prop :=
  IsCyclicAlgebra σ (m + 1) → (HM) →
  ∀ (cp ep : s), cp ≠ ep →
    IsCyclicShiftSplit K L (cp.1.adicCompletion K) σ (m + 1) →
    IsCyclicShiftSplit K L (ep.1.adicCompletion K) σ (m + 1) →
    ∀ (Λ : ∀ p : Vf, LocalRealization K n p)
      (hΛ : ∀ p, (Λ p).IsIrreducible ∧ (Λ p).IsAdmissible),
      (Λ cp.1).IsSupercuspidal → (Λ ep.1).IsSupercuspidal →
      ∃ (P : Arrays) (q : FinitePlacesAbove (K := K) L cp.1),
        P.ellipticPlace = ep ∧ P.lowerCuspidalPlace = cp ∧
        P.upperCuspidalPlace = finitePreimagePlace K L s cp q ∧
        (∀ p : s, CyclicNormSupported K L r p.1 (P.lower p)) ∧
        (∀ p : s, Character.distribution (finiteIntegralHaar K n p.1)
          (Λ p.1).representation (hΛ p.1).2 (P.lower p) ≠ 0)

set_option maxHeartbeats 13500000 in
/-- Choose pure norm pairs at all other places and assemble the auxiliary pairs. -/
theorem cyclicLiftMatchedFiniteTests : CyclicLiftMatchedFiniteTestsStatement K L r σ m H s := by
  classical
  intro hσ hH cp ep hne hsC hsE Λ hΛ hC hE
  obtain ⟨XC⟩ := nonempty_cyclicSplitFiniteCoordinates K L cp.1 σ m hsC
  obtain ⟨XE⟩ := nonempty_cyclicSplitFiniteCoordinates K L ep.1 σ m hsE
  let π := fun p : Vf => (Λ p).representation
  let tr := fun (p : Vf) (f : SchwartzBruhat (FiniteLocalGL K n p)) =>
    Character.distribution (finiteIntegralHaar K n p) (π p) (hΛ p).2 f
  have hC' : GeneralLinear.IsSupercuspidal (π cp.1) :=
    ((Λ cp.1).isSupercuspidal_iff_representation.mp hC).2
  have hE' : GeneralLinear.IsSupercuspidal (π ep.1) :=
    ((Λ ep.1).isSupercuspidal_iff_representation.mp hE).2
  obtain ⟨fC, ⟨MC⟩, hFC, htC⟩ := (cyclicSplitFiniteAuxiliaryTests K L cp.1 σ m n XC
    (Nat.succ_pos r) (π cp.1) hC' (hΛ cp.1).1).1
  obtain ⟨fE, ⟨ME⟩, hFE, htE⟩ := (cyclicSplitFiniteAuxiliaryTests K L ep.1 σ m n XE
    (Nat.succ_pos r) (π ep.1) hE' (hΛ ep.1).1).2
  let QC := MC.toPair K L cp.1 σ m XC H (hH cp.1)
  let QE := ME.toPair K L ep.1 σ m XE H (hH ep.1)
  have hrest (p : s) : ∃ T : Pair[p], CyclicNormSupported K L r p.1 T.lower ∧ tr p.1 T.lower ≠ 0 := by
    obtain ⟨f, a, _, hmatch, hf, ht⟩ := cyclicPureFiniteNormTest K L n p.1 σ (m + 1)
      hσ (Nat.succ_pos r) (finiteIntegralHaar K n p.1) (finiteWeilProductHaar K L n p.1)
      (π p.1) (hΛ p.1).2 (hΛ p.1).1
    let T : Pair[p] := ⟨f, a, by rw [(hH p.1).1, (hH p.1).2]; exact hmatch⟩
    exact ⟨T, hf, ht⟩
  choose C hCnorm hCtr using hrest
  let B := Function.update (Function.update C cp QC) ep QE
  have hBC : B cp = QC := by simp [B, hne]
  have hBE : B ep = QE := Function.update_self _ _ _
  obtain ⟨P, hPe, hPc, hPq, hP⟩ := exists_matchedFiniteTests_of_localPairs B ep cp (XC.place 0)
    (by rw [hBE]; exact hFE) (by rw [hBE]; exact ME.elliptic hFE)
    (by rw [hBC]; exact hFC) (by rw [hBC]; exact MC.cusp hFC)
  have hBP (p : s) : CyclicNormSupported K L r p.1 (B p).lower ∧ tr p.1 (B p).lower ≠ 0 := by
    by_cases hc : p = cp
    · subst p
      rw [hBC]
      refine ⟨cyclicNormSupported_of_split K L r σ m cp.1 XC fC, ?_⟩
      change tr cp.1 fC ≠ 0
      rw [show tr cp.1 fC = 1 from htC]
      exact one_ne_zero
    by_cases he : p = ep
    · subst p
      rw [hBE]
      exact ⟨cyclicNormSupported_of_split K L r σ m ep.1 XE fE, htE⟩
    simp only [B, Function.update_of_ne hc, Function.update_of_ne he]
    exact ⟨hCnorm p, hCtr p⟩
  refine ⟨P, XC.place 0, hPe, hPc, hPq, fun p => ?_, fun p => ?_⟩
  · change CyclicNormSupported K L r p.1 (P.localPair p).lower
    rw [hP p]
    exact (hBP p).1
  · change tr p.1 (P.localPair p).lower ≠ 0
    rw [hP p]
    exact (hBP p).2

/-- Replace a split test away from the lower cusp-form place. If the test is at the
elliptic place, preserve elliptic support. The other local pairs stay fixed. -/
theorem exists_cyclicLiftMatchedFiniteTests_replace_split
    (hH : HM) (P : Arrays) (q : FinitePlacesAbove (K := K) L P.lowerCuspidalPlace.1)
    (hq : P.upperCuspidalPlace = finitePreimagePlace K L s P.lowerCuspidalPlace q)
    (p : s) (hp : p ≠ P.lowerCuspidalPlace) (X : CyclicSplitFiniteCoordinates K L p.1 σ m)
    {f : SchwartzBruhat (FiniteLocalGL K n p.1)} (M : CyclicSplitFiniteTest K L p.1 σ m n X f)
    (he : p = P.ellipticPlace → IsEllipticSupported (f : FiniteLocalGL K n p.1 → ℂ))
    (hN : ∀ a : s, CyclicNormSupported K L r a.1 (P.lower a)) :
    ∃ T : Arrays, T.localPair p = M.toPair K L p.1 σ m X H (hH p.1) ∧
      (∀ a : {a : s // a ≠ p}, T.localPair a.1 = P.localPair a.1) ∧
      ∀ a : s, CyclicNormSupported K L r a.1 (T.lower a) := by
  classical
  let B := Function.update P.localPair p (M.toPair K L p.1 σ m X H (hH p.1))
  have hBC : B P.lowerCuspidalPlace = P.localPair P.lowerCuspidalPlace := Function.update_of_ne hp.symm _ _
  have hC : HasVanishingConstantTerms ((B P.lowerCuspidalPlace).upper q : FiniteLocalGL L n q.1 → ℂ) := by
    rw [hBC]
    change HasVanishingConstantTerms (P.upper (finitePreimagePlace K L s P.lowerCuspidalPlace q) : _ → ℂ)
    rw [← hq]
    exact P.upper_cuspidal
  have hE : IsEllipticSupported (F := P.ellipticPlace.1.adicCompletion K) (B P.ellipticPlace).lower ∧
      IsSigmaEllipticSupported (F := P.ellipticPlace.1.adicCompletion K)
        (localGalois K L σ (.inr P.ellipticPlace.1)) (m + 1)
        (finiteWeilProductTest K L n P.ellipticPlace.1 (B P.ellipticPlace).upper) := by
    by_cases h : p = P.ellipticPlace
    · subst p
      simp only [B, Function.update_self]
      exact ⟨he rfl, M.elliptic (he rfl)⟩
    · rw [show B P.ellipticPlace = P.localPair P.ellipticPlace from Function.update_of_ne (Ne.symm h) _ _]
      exact ⟨P.lower_elliptic, P.upper_elliptic⟩
  obtain ⟨T, _, _, _, hT⟩ := exists_matchedFiniteTests_of_localPairs B P.ellipticPlace P.lowerCuspidalPlace q
    hE.1 hE.2 (by rw [hBC]; exact P.lower_cuspidal) hC
  refine ⟨T, (hT p).trans (Function.update_self _ _ _), fun a =>
    (hT a.1).trans (Function.update_of_ne a.2 _ _), fun a => ?_⟩
  change CyclicNormSupported K L r a.1 (T.localPair a).lower
  rw [hT a]
  by_cases ha : a = p
  · subst a
    simp only [B, Function.update_self]
    exact cyclicNormSupported_of_split K L r σ m p.1 X f
  · rw [show B a = P.localPair a from Function.update_of_ne ha _ _]
    exact hN a

end Langlands.TraceFormula
