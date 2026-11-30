import Langlands.TraceFormula.CyclicAdelicTestTensor
import Langlands.TraceFormula.WeilCuspidalSpectralTransport
import Langlands.TraceFormula.GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank
import Langlands.TraceFormula.GeneralLinearRadicalIntegralVanishingProof
import Langlands.TraceFormula.GroupSchemeCuspidalImageProof
import Langlands.Analysis.HilbertSchmidtIdealProof

/-! # Spectral conditions for pulled-back tests on Weil-restricted `GL_n`

See `CyclicAdelicSpectralConditions.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj CompactlySupported NNReal ENNReal

namespace Langlands.TraceFormula

open Langlands.Global AdelicGroupPoints AdelicWeilRestriction PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis
open Langlands.Automorphic.GroupSchemeFunctions.WeilCuspidalTransport
open WeilGeneralLinearCuspidalTransport AdelicGroupAutomorphism
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

/-- A Hilbert–Schmidt integrated operator stays Hilbert–Schmidt under a continuous group
isomorphism of the acting groups and an intertwining continuous linear equivalence. -/
theorem isHilbertSchmidt_of_haar_intertwining
    {A B X Y : Type*}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
    [MeasurableSpace A] [BorelSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (a : B ≃ₜ* A) (U : X ≃L[ℂ] Y)
    (ρ : A → X →L[ℂ] X) (π : B → Y →L[ℂ] Y)
    (hU : ∀ b x, U (ρ (a b) x) = π b (U x))
    (mA : Measure A) [mA.IsHaarMeasure] [mA.Regular]
    (mB : Measure B) [mB.IsHaarMeasure] [mB.Regular]
    (f : B → ℂ) (R : X →L[ℂ] X) (T : Y →L[ℂ] Y)
    (hR : ∀ x, R x = ∫ t, f (a.symm t) • ρ t x ∂mA)
    (hT : ∀ y, T y = ∫ t, f t • π t y ∂mB)
    (hHS : IsHilbertSchmidt R) : IsHilbertSchmidt T := by
  let : (Measure.map a mB).IsHaarMeasure := a.isHaarMeasure_map mB
  let : (Measure.map a mB).Regular := Measure.Regular.map a.toHomeomorph
  let c : ℝ≥0∞ := haarScalarFactor (Measure.map a mB) mA
  have hm : MeasurePreserving a mB (c • mA) :=
    ⟨a.continuous.measurable, isMulLeftInvariant_eq_smul_of_regular (Measure.map a mB) mA⟩
  let M : Y →L[ℂ] Y := U.toContinuousLinearMap ∘L R ∘L U.symm.toContinuousLinearMap
  have hEq : T = ((c.toReal : ℂ) • M) := by
    ext y : 1
    obtain ⟨x, rfl⟩ := U.surjective y
    change T (U x) = (c.toReal : ℂ) • U (R (U.symm (U x)))
    rw [U.symm_apply_apply, hT, hR, Complex.coe_smul]
    calc
      (∫ b, f b • π b (U x) ∂mB) =
          ∫ b, U (f (a.symm (a b)) • ρ (a b) x) ∂mB := by
        apply integral_congr_ae
        filter_upwards with b
        rw [map_smul, a.symm_apply_apply, hU]
      _ = ∫ t, U (f (a.symm t) • ρ t x) ∂c • mA :=
        hm.integral_comp a.toHomeomorph.toMeasurableEquiv.measurableEmbedding
          (fun t : A => U (f (a.symm t) • ρ t x))
      _ = c.toReal • U (∫ t, f (a.symm t) • ρ t x ∂mA) := by
        rw [integral_smul_measure, U.integral_comp_comm]
  rw [hEq]
  exact isHilbertSchmidt_smul _ _
    (isHilbertSchmidt_postcomp _ _ (isHilbertSchmidt_precomp _ _ hHS))

section Transport

set_option backward.isDefEq.respectTransparency false

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  (w : H ≅ AffineWeil.groupScheme K L G)
  {T : CommGroupScheme (Spec (CommRingCat.of K))} {i : T.toGrp ⟶ H}
  {Z : CommGroupScheme (Spec (CommRingCat.of L))} {j : Z.toGrp ⟶ G}
  (hw : (imageSubgroup K T H i).map (ambientEquiv K L w).toMonoidHom = imageSubgroup L Z G j)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i)
  (hj : Function.Injective (characterRestrict j)) [(characterRestrict j).range.FiniteIndex]
  (J : Type u) [Fintype J] (ez : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) J)
  (hz : IsCentral j)
  (hPD : ParabolicDynamicStatement.{u}) (hH : IsConnectedReductive H)
  (hG : IsConnectedReductive G)
  [(Measure.haar : Measure (normOneSubgroup K H)).IsMulRightInvariant]
  [(Measure.haar : Measure (normOneSubgroup L G)).IsMulRightInvariant]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
include hw in
/-- **Hilbert–Schmidt transport along a Weil restriction.** If the cuspidal integrated
operator of `g = f ∘ w⁻¹` on the upper group is Hilbert–Schmidt, then so is the cuspidal
integrated operator of `f` on the Weil restriction. -/
theorem fullAEL2CuspidalIntegratedAction_isHilbertSchmidt_transport
    (f : AdelicGroupPoints K H → ℂ) (hf : Integrable f Measure.haar)
    (g : AdelicGroupPoints L G → ℂ) (hg : Integrable g Measure.haar)
    (hgf : ∀ t, g t = f ((ambientEquiv K L w).symm t))
    (hHS : IsHilbertSchmidt
      (fullAEL2CuspidalIntegratedAction L G hPD hG Z j hj J ez hz Measure.haar g hg)) :
    IsHilbertSchmidt
      (fullAEL2CuspidalIntegratedAction K H hPD hH T i hi I e hc Measure.haar f hf) := by
  obtain rfl : g = fun t => f ((ambientEquiv K L w).symm t) := funext hgf
  exact isHilbertSchmidt_of_haar_intertwining (ambientEquiv K L w)
    (cuspidalEquiv K L w hw hi I e hc hj J ez hz hPD hH hG)
    (⇑(fullAEL2CuspidalBoundedRightAction L G hPD hG Z j hj J ez hz))
    (⇑(fullAEL2CuspidalBoundedRightAction K H hPD hH T i hi I e hc))
    (cuspidalEquiv_rightAction K L w hw hi I e hc hj J ez hz hPD hH hG)
    Measure.haar Measure.haar f _ _ (fun _ => rfl) (fun _ => rfl) hHS

end Transport

section TwoBlock

variable (L : Type u) [Field L] [NumberField L] (n : ℕ)

/-- A finite tensor test with a cuspidal factor at `v ∈ S`, multiplied by an arbitrary
archimedean factor, integrates to zero along every two-sided translate of every two-block
unipotent radical at `v`. -/
theorem archimedeanFiniteTensor_twoBlock_vanishing (S : Finset (FinitePlace L))
    (F : ∀ v : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n v))
    (c : InfiniteAdelicGL L n → ℂ) (v : FinitePlace L) (hv : v ∈ S)
    (hF : BaseChange.HasVanishingConstantTerms (F v : FiniteLocalGL L n v → ℂ))
    (p q : ℕ) (hpq : p + q = n) (hp : 0 < p) (hq : 0 < q) :
    letI : MeasurableSpace (Matrix (Fin p) (Fin q) (FiniteCompletion L v)) := borel _
    ∀ ν : Measure (Matrix (Fin p) (Fin q) (FiniteCompletion L v)),
      ν.IsAddHaarMeasure → ∀ x y : AdelicGL L n,
        ∫ Z, archimedeanFiniteTensor L n c (GlobalizationTensor.finiteTest L n S F)
          (x * AdelicGL.ofFinite L n
            (FiniteAdelicGL.localInclusion L n v (GeneralLinear.blockUnipotent hpq Z)) * y)
            ∂ν = 0 := by
  intro ν hν x y
  have h (Z : Matrix (Fin p) (Fin q) (FiniteCompletion L v)) :
      archimedeanFiniteTensor L n c (GlobalizationTensor.finiteTest L n S F)
          (x * AdelicGL.ofFinite L n
            (FiniteAdelicGL.localInclusion L n v (GeneralLinear.blockUnipotent hpq Z)) * y) =
        c (AdelicGL.infinite L n (x * y)) *
          (GlobalizationTensor.finiteTest L n S F).val (AdelicGL.finite L n x *
            FiniteAdelicGL.localInclusion L n v (GeneralLinear.blockUnipotent hpq Z) *
              AdelicGL.finite L n y) := by
    unfold archimedeanFiniteTensor
    rw [map_mul (AdelicGL.infinite L n), map_mul (AdelicGL.infinite L n),
      AdelicGL.infinite_ofFinite, mul_one, map_mul (AdelicGL.finite L n),
      map_mul (AdelicGL.finite L n), AdelicGL.finite_ofFinite, map_mul (AdelicGL.infinite L n)]
  simp only [h]
  rw [integral_const_mul, GlobalizationTensor.finiteTest_twoBlock_vanishing L n S F v hv hF
    p q hpq hp hq ν hν, mul_zero]

end TwoBlock

section Weil

local instance (F : Type u) [Field F] (n : ℕ) :
    IsAffine (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance (F : Type u) [Field F] (n : ℕ) :
    Smooth (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "GLL" => GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of L)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Φ" => cyclicWeilAdelicMap K L (r + 1)
set_option hygiene false in
local notation "GLA" => GeneralLinearGroupPoints.adelicHomeomorph L (r + 1)

theorem cyclicWeilAdelicMap_eq_ambientEquiv (g : AdelicGroupPoints K W) :
    Φ g = GLA (ambientEquiv K L (weilIso K L r) g) :=
  matrixPoint_eq K L r g

variable (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cuspidal operator of the pullback of an upper adelic tensor to the Weil restriction is
Hilbert–Schmidt. -/
theorem cyclicAdelicTensor_isHilbertSchmidt
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ W)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant]
    (a : ArchimedeanGL.SmoothCompactKernel L (r + 1)) (b : CompactFiniteGLTest L (r + 1))
    (h : Integrable (cyclicAdelicTensor K L (r + 1) a b) Measure.haar) :
    IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction K W hPD hW T i hi I e hc Measure.haar
      (cyclicAdelicTensor K L (r + 1) a b) h) := by
  let hG := isConnectedReductive_generalLinear L (Fin (r + 1))
  let Z := Gm (Spec (CommRingCat.of L))
  let z := GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of L)
  let hj := scalarCharacter_injective L r
  let hc' := scalar_isCentral L r
  let ez := splitTorus.gmIso (Spec (CommRingCat.of L))
  let : (characterRestrict z).range.FiniteIndex := scalarCharacter_finiteIndex L r
  let w := weilIso K L r
  let hw := map_positiveImage K L r T i hi I e hc
  let : (Measure.haar : Measure (normOneSubgroup L GLL)).IsMulRightInvariant :=
    normOneHaar_rightInvariant K L w
  let f := CompactSmoothAdelicGLTest.tensor L (r + 1) a b
  let F : AdelicGroupPoints L GLL → ℂ := fun g => adelicTestTensor L (r + 1) a b (GLA g)
  have hFc : Continuous F :=
    (CompactSmoothAdelicGLTest.continuous L (r + 1) f).comp (GLA).continuous
  have hFs : HasCompactSupport F :=
    (CompactSmoothAdelicGLTest.hasCompactSupport L (r + 1) f).comp_homeomorph
      (GLA).toHomeomorph
  have hF : Integrable F Measure.haar := hFc.integrable_of_hasCompactSupport hFs
  have hHS := generalLinearTensorCuspidalHilbertSchmidt_of_pos L (r + 1) (Nat.succ_pos r) hPD
    hG Z z hj PUnit ez hc' a b hF
  refine fullAEL2CuspidalIntegratedAction_isHilbertSchmidt_transport K L w hw hi I e hc hj
    PUnit ez hc' hPD hW hG _ h F hF (fun t => ?_) hHS
  show adelicTestTensor L (r + 1) a b (GLA t) = _
  rw [cyclicAdelicTensor_apply, cyclicWeilAdelicMap_eq_ambientEquiv K L r,
    (ambientEquiv K L w).apply_symm_apply]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- **Radical integrals under the Weil comparison.** If a compactly supported test on the
Weil restriction is the pullback of a function on `GL_n(𝔸_L)` whose integrals along all
two-sided translates of the two-block unipotent radicals at one finite place of `L` vanish,
then its integrals along all two-sided translates of every proper rational parabolic radical
of the Weil restriction vanish. -/
theorem cyclicWeil_radicalIntegral_eq_zero
    (f : C_c(AdelicGroupPoints K W, ℂ)) (F : AdelicGL L (r + 1) → ℂ)
    (hfF : ∀ g, f g = F (Φ g)) (v : FinitePlace L)
    (hv : ∀ (a b : ℕ) (h : a + b = r + 1), 0 < a → 0 < b →
      letI : MeasurableSpace (Matrix (Fin a) (Fin b) (FiniteCompletion L v)) := borel _
      ∀ ν : Measure (Matrix (Fin a) (Fin b) (FiniteCompletion L v)), ν.IsAddHaarMeasure →
        ∀ x y : AdelicGL L (r + 1),
          ∫ Z, F (x * AdelicGL.ofFinite L (r + 1)
            (FiniteAdelicGL.localInclusion L (r + 1) v (GeneralLinear.blockUnipotent h Z)) * y)
              ∂ν = 0)
    (Q : ProperRationalParabolic W) (x y : AdelicGroupPoints K W) :
    ∫ m, f (x * (m : AdelicGroupPoints K W) * y) ∂properParabolicHaarMeasure K W hPD hW Q = 0 := by
  let hG := isConnectedReductive_generalLinear L (Fin (r + 1))
  let w := weilIso K L r
  let A := ambientEquiv K L w
  let E := cyclicWeilAdelicEquiv K L (r + 1)
  have hFE : F = fun M => f (E.symm M) := by
    funext M
    rw [hfF, ← cyclicWeilAdelicEquiv_coe K L (r + 1), E.apply_symm_apply]
  have hFc : Continuous F := by
    rw [hFE]
    exact f.continuous.comp E.symm.continuous
  have hFs : HasCompactSupport F := by
    rw [hFE]
    exact f.hasCompactSupport.comp_homeomorph E.symm.toHomeomorph
  obtain ⟨P, hm⟩ := exists_upper_parabolicRadical K L w hPD hW hG Q
  have hup := generalLinearRadicalIntegralVanishing L (r + 1) hPD hG v F hFc hFs hv P (A x) (A y)
  let D := properRationalParabolicRadicals hPD hW Q
  let D' := properRationalParabolicRadicals hPD hG P
  let a := weilRadicalAdelicEquiv K L w hPD hW hG Q P hm
  let mK : Measure (AdelicSubgroupPoints.adelicPoints K W D) := Measure.haar
  let mL : Measure (AdelicSubgroupPoints.adelicPoints L GLL D') := Measure.haar
  let c := haarScalarFactor (Measure.map a mK) mL
  let : (Measure.map a mK).IsHaarMeasure := a.isHaarMeasure_map mK
  let : (Measure.map a mK).Regular := Measure.Regular.map a.toHomeomorph
  have hmap : Measure.map a mK = (c : ℝ≥0∞) • mL := isMulLeftInvariant_eq_smul_of_regular _ _
  let G' : AdelicSubgroupPoints.adelicPoints L GLL D' → ℂ := fun m =>
    F (GLA (A x * (m : AdelicGroupPoints L GLL) * A y))
  have hint : ∀ m : AdelicSubgroupPoints.adelicPoints K W D,
      f (x * (m : AdelicGroupPoints K W) * y) = G' (a m) := by
    intro m
    rw [hfF, cyclicWeilAdelicMap_eq_ambientEquiv K L r, map_mul A, map_mul A]
    rfl
  let dL := AdelicSubgroupPoints.quotientMassNormalizer L GLL D'
  have hdL0 : dL ≠ 0 := by
    intro h0
    have h1 : properParabolicQuotientMeasure L GLL hPD hG P Set.univ = 1 := measure_univ
    change (dL • AdelicSubgroupPoints.rationalQuotientHaarMeasure L GLL D') Set.univ = 1 at h1
    rw [h0, zero_smul, Measure.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  have hdLt : dL ≠ ∞ := AdelicSubgroupPoints.quotientMassNormalizer_ne_top L GLL D'
  have hupL : ∫ m, G' m ∂mL = 0 := by
    change ∫ m, G' m ∂(dL • mL) = 0 at hup
    rw [integral_smul_measure] at hup
    exact (smul_eq_zero.mp hup).resolve_left (ENNReal.toReal_ne_zero.mpr ⟨hdL0, hdLt⟩)
  change ∫ m, f (x * (m : AdelicGroupPoints K W) * y)
    ∂(AdelicSubgroupPoints.quotientMassNormalizer K W D • mK) = 0
  rw [integral_smul_measure]
  simp only [hint]
  have hcomp : ∫ m, G' (a m) ∂mK = ∫ m, G' m ∂(Measure.map a mK) :=
    (integral_map_equiv a.toHomeomorph.toMeasurableEquiv G').symm
  rw [hcomp, hmap, integral_smul_measure, hupL, smul_zero, smul_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- A compactly supported test on the Weil restriction whose upper form is an archimedean
factor times a finite tensor test with a cuspidal factor has vanishing integrals along every
two-sided translate of every proper rational parabolic radical. -/
theorem cyclicWeil_radicalIntegral_eq_zero_of_tensor
    (f : C_c(AdelicGroupPoints K W, ℂ)) (S : Finset (FinitePlace L))
    (F : ∀ v : FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) v))
    (c : InfiniteAdelicGL L (r + 1) → ℂ)
    (hfF : ∀ g, f g = archimedeanFiniteTensor L (r + 1) c
      (GlobalizationTensor.finiteTest L (r + 1) S F) (Φ g))
    (v : FinitePlace L) (hvS : v ∈ S)
    (hF : BaseChange.HasVanishingConstantTerms (F v : FiniteLocalGL L (r + 1) v → ℂ))
    (Q : ProperRationalParabolic W) (x y : AdelicGroupPoints K W) :
    ∫ m, f (x * (m : AdelicGroupPoints K W) * y) ∂properParabolicHaarMeasure K W hPD hW Q = 0 :=
  cyclicWeil_radicalIntegral_eq_zero K L r hPD hW f _ hfF v
    (fun _ _ h ha hb => archimedeanFiniteTensor_twoBlock_vanishing L (r + 1) S F c v hvS hF
      _ _ h ha hb) Q x y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Under the hypotheses of `cyclicWeil_radicalIntegral_eq_zero_of_tensor`, the integrated
action of the test on `L²` of the positive rational quotient takes values in the cuspidal
subspace. -/
theorem cyclicWeil_integratedAction_mem_cuspidal_of_tensor
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ W)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant]
    (f : C_c(AdelicGroupPoints K W, ℂ)) (S : Finset (FinitePlace L))
    (F : ∀ v : FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) v))
    (c : InfiniteAdelicGL L (r + 1) → ℂ)
    (hfF : ∀ g, f g = archimedeanFiniteTensor L (r + 1) c
      (GlobalizationTensor.finiteTest L (r + 1) S F) (Φ g))
    (v : FinitePlace L) (hvS : v ∈ S)
    (hF : BaseChange.HasVanishingConstantTerms (F v : FiniteLocalGL L (r + 1) v → ℂ))
    (h : Integrable f Measure.haar)
    (φ : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K W T i)) :
    haarQuotientL2IntegratedAction K W T i hi I e hc Measure.haar f h φ ∈
      fullAEL2CuspidalSubmodule K W hPD hW T i hi I e hc :=
  groupSchemeCuspidalImage K W hPD hW T i hi I e hc f h
    (cyclicWeil_radicalIntegral_eq_zero_of_tensor K L r hPD hW f S F c hfF v hvS hF) φ

end Weil

end Langlands.TraceFormula
