import Langlands.Automorphic.GeneralLinearFullAEL2CuspidalCompactnessProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalDecompositionProof
import Langlands.TraceFormula.WeilGeneralLinearCuspidalTransport

/-! # The full cuspidal Hilbert sum for Weil-restricted `GL_n` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj CompactlySupported NNReal ENNReal

namespace Langlands.TraceFormula

open Langlands.Analysis Langlands.Global AdelicGroupPoints AdelicWeilRestriction PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Automorphic.GroupSchemeFunctions.WeilCuspidalTransport
open WeilGeneralLinearCuspidalTransport AdelicGroupAutomorphism

local instance (F : Type u) [Field F] (n : ℕ) :
    IsAffine (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance (F : Type u) [Field F] (n : ℕ) :
    Smooth (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local notation "Wᵣ(" K ", " L ", " r ")" =>
  weilGroup K L (GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- Continuous compactly supported weights give compact operators on the full
cuspidal space for Weil-restricted `GL_{r+1}`. -/
def WeilGeneralLinearCuspidalCompactnessStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive Wᵣ(K, L, r))
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ(K, L, r))
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K Wᵣ(K, L, r))).IsMulRightInvariant],
    ∀ (f : C_c(AdelicGroupPoints K Wᵣ(K, L, r), ℂ)) (hf : Integrable f Measure.haar),
      IsCompactOperator (fullAEL2CuspidalIntegratedAction K Wᵣ(K, L, r) hPD hW T i hi I e hc
        Measure.haar f hf)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- The full cuspidal representation for Weil-restricted `GL_{r+1}` is an internal
Hilbert sum of irreducible closed invariant subspaces with finite multiplicities. -/
def WeilGeneralLinearCuspidalDecompositionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive Wᵣ(K, L, r))
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ(K, L, r))
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K Wᵣ(K, L, r))).IsMulRightInvariant],
    let S := fullAEL2CuspidalSubmodule K Wᵣ(K, L, r) hPD hW T i hi I e hc
    let π := fullAEL2CuspidalBoundedRightAction K Wᵣ(K, L, r) hPD hW T i hi I e hc
    ∃ A : Set (Submodule ℂ S),
      (∀ P ∈ A, IsIrreducibleClosedSummand π P) ∧
      IsHilbertSum ℂ (E := S) (fun P : A => (P.val : Submodule ℂ S))
        (fun P : A => P.val.subtypeₗᵢ) ∧
      ∀ P ∈ A, ∀ hPi : (∀ (a : AdelicGroupPoints K Wᵣ(K, L, r)), ∀ x ∈ P, π a x ∈ P),
        {Q : Submodule ℂ S | Q ∈ A ∧ ∃ U : P ≃ₗᵢ[ℂ] Q,
          ∀ (a : AdelicGroupPoints K Wᵣ(K, L, r)) (x : P),
            (U ⟨π a x, hPi a x x.2⟩ : S) = π a (U x)}.Finite

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The adelic Weil comparison carries continuous compact cuspidal convolutions to
scalar multiples of conjugates of the upper-field convolutions. -/
theorem weilGeneralLinearCuspidalCompactness :
    WeilGeneralLinearCuspidalCompactnessStatement.{u} := by
  intro K _ _ L _ _ _ _ r hPD hW T i hi _ I _ e hc _ f hf
  let W := Wᵣ(K, L, r)
  let G := GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of L)
  let hG := isConnectedReductive_generalLinear L (Fin (r + 1))
  let Z := Gm (Spec (CommRingCat.of L))
  let z := GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of L)
  let hj := scalarCharacter_injective L r
  let hcz := scalar_isCentral L r
  let ez := splitTorus.gmIso (Spec (CommRingCat.of L))
  let w := weilIso K L r
  let : IsAffine W.X.left := by
    let : IsAffineHom W.X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom W.X.hom
  let : LocallyOfFiniteType W.X.hom := by
    let : Smooth W.X.hom := hW.smooth
    infer_instance
  let : (characterRestrict z).range.FiniteIndex := scalarCharacter_finiteIndex L r
  let : (Measure.haar : Measure (normOneSubgroup L G)).IsMulRightInvariant :=
    normOneHaar_rightInvariant K L w
  let hw := map_positiveImage K L r T i hi I e hc
  let S := fullAEL2CuspidalSubmodule K W hPD hW T i hi I e hc
  let π := fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I e hc
  let SL := fullAEL2CuspidalSubmodule L G hPD hG Z z hj PUnit ez hcz
  let πL := fullAEL2CuspidalBoundedRightAction L G hPD hG Z z hj PUnit ez hcz
  let C : SL ≃L[ℂ] S := cuspidalEquiv K L w hw hi I e hc hj PUnit ez hcz hPD hW hG
  let a := ambientEquiv K L w
  let mK : Measure (AdelicGroupPoints K W) := Measure.haar
  let mL : Measure (AdelicGroupPoints L G) := Measure.haar
  let : (Measure.map a mK).IsHaarMeasure := a.isHaarMeasure_map mK
  let : (Measure.map a mK).Regular := Measure.Regular.map a.toHomeomorph
  let c := haarScalarFactor (Measure.map a mK) mL
  have hmap : Measure.map a mK = (c : ℝ≥0∞) • mL :=
    isMulLeftInvariant_eq_smul_of_regular _ _
  let g : C_c(AdelicGroupPoints L G, ℂ) :=
    ⟨⟨f ∘ a.symm, f.continuous.comp a.symm.continuous⟩,
      f.hasCompactSupport.comp_homeomorph a.symm.toHomeomorph⟩
  have hg : Integrable g mL := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  let RK := fullAEL2CuspidalIntegratedAction K W hPD hW T i hi I e hc mK f hf
  let RL := fullAEL2CuspidalIntegratedAction L G hPD hG Z z hj PUnit ez hcz mL g hg
  have hRL : IsCompactOperator RL :=
    generalLinearFullAEL2CuspidalCompactness L (r + 1) hPD hG Z z hj PUnit ez hcz g hg
  let D := C.toContinuousLinearMap ∘L RL ∘L C.symm.toContinuousLinearMap
  have hRK : RK = (c : ℝ) • D := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := C.surjective y
    change (∫ b, f b • π b (C x) ∂mK) = (c : ℝ) • C (RL (C.symm (C x)))
    rw [C.symm_apply_apply]
    let Φ (b : AdelicGroupPoints L G) : S := g b • C (πL b x)
    calc
      (∫ b, f b • π b (C x) ∂mK) = ∫ b, Φ (a b) ∂mK := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro b
        have hgb : g (a b) = f b := congrArg f (a.symm_apply_apply b)
        change f b • π b (C x) = g (a b) • C (πL (a b) x)
        rw [hgb]
        exact congrArg (f b • ·)
          (cuspidalEquiv_rightAction K L w hw hi I e hc hj PUnit ez hcz hPD hW hG b x).symm
      _ = ∫ b, Φ b ∂(Measure.map a mK) :=
        (integral_map_equiv («μ» := mK) a.toHomeomorph.toMeasurableEquiv Φ).symm
      _ = (c : ℝ) • (∫ b, Φ b ∂mL) := by rw [hmap, integral_smul_measure, ENNReal.coe_toReal]
      _ = (c : ℝ) • C (RL x) := by
        congr 1
        have hRLapply : RL x = ∫ b, g b • πL b x ∂mL :=
          fullAEL2CuspidalIntegratedAction_apply L G hPD hG Z z hj PUnit ez hcz mL g hg x
        rw [hRLapply]
        have hint := C.integral_comp_comm («μ» := mL) (fun b => g b • πL b x)
        simpa only [Φ, map_smul] using hint
  change IsCompactOperator RK
  rw [hRK]
  exact ((hRL.comp_clm C.symm.toContinuousLinearMap).clm_comp C.toContinuousLinearMap).smul
    (c : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the cuspidal Hilbert decomposition to the transported compact operators. -/
theorem weilGeneralLinearCuspidalDecomposition :
    WeilGeneralLinearCuspidalDecompositionStatement.{u} := by
  intro K _ _ L _ _ _ _ r hPD hW T i hi _ I _ e hc _
  let W := Wᵣ(K, L, r)
  let : IsAffine W.X.left := by
    let : IsAffineHom W.X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom W.X.hom
  let : LocallyOfFiniteType W.X.hom := by
    let : Smooth W.X.hom := hW.smooth
    infer_instance
  exact groupSchemeFullAEL2CuspidalDecomposition K W hPD hW T i hi I e hc
    (weilGeneralLinearCuspidalCompactness K L r hPD hW T i hi I e hc)

end Langlands.TraceFormula
