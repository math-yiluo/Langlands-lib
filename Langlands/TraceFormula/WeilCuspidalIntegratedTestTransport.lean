import Langlands.Automorphic.GroupSchemeWeilCuspidalTransport
import Langlands.Analysis.HilbertSchmidtIdealProof

/-! # Integrated cuspidal tests under the adelic Weil comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.AdelicWeilRestriction Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Automorphic.GroupSchemeFunctions.WeilCuspidalTransport
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (G : GroupScheme (Spec (CommRingCat.of L))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (W : GroupScheme (Spec (CommRingCat.of K))) [IsAffine W.X.left] [LocallyOfFiniteType W.X.hom]
  (w : W ≅ AffineWeil.groupScheme K L G)
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ W)
  (T' : CommGroupScheme (Spec (CommRingCat.of L))) (j : T'.toGrp ⟶ G)
  (hpos : (imageSubgroup K T W i).map (ambientEquiv K L w).toMonoidHom =
    imageSubgroup L T' G j)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i) (hj : Function.Injective (characterRestrict j))
  [(characterRestrict j).range.FiniteIndex]
  (J : Type u) [Fintype J] (e' : T'.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) J)
  (hc' : IsCentral j)
  (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W) (hG : IsConnectedReductive G)
  [(Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant]
  [(Measure.haar : Measure (normOneSubgroup L G)).IsMulRightInvariant]

local notation "a" => ambientEquiv K L w
local notation "C" => cuspidalEquiv K L w hpos hi I e hc hj J e' hc' hPD hW hG
local notation "SK" => fullAEL2CuspidalSubmodule K W hPD hW T i hi I e hc
local notation "πK" => fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I e hc
local notation "πL" => fullAEL2CuspidalBoundedRightAction L G hPD hG T' j hj J e' hc'

/-- Conjugacy of integrated cuspidal actions, with the scalar from the ambient measure. -/
def WeilCuspidalIntegratedTestTransportStatement : Prop :=
  ∀ (mK : Measure (AdelicGroupPoints K W)) (mL : Measure (AdelicGroupPoints L G))
    (c : ℝ≥0), Measure.map a mK = (c : ℝ≥0∞) • mL →
    ∀ (f : AdelicGroupPoints L G → ℂ)
      (hK : Integrable (f ∘ a) mK) (hL : Integrable f mL),
      let RK := fullAEL2CuspidalIntegratedAction K W hPD hW T i hi I e hc mK (f ∘ a) hK
      let RL := fullAEL2CuspidalIntegratedAction L G hPD hG T' j hj J e' hc' mL f hL
      RK = (c : ℝ) • ((C).toContinuousLinearMap ∘L RL ∘L (C).symm.toContinuousLinearMap) ∧
        (IsHilbertSchmidt RL → IsHilbertSchmidt RK)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem weilCuspidalIntegratedTestTransport :
    WeilCuspidalIntegratedTestTransportStatement K L G W w T i T' j hpos hi I e hc hj J e' hc'
      hPD hW hG := by
  intro mK mL c hmap f hK hL RK RL
  let D := (C).toContinuousLinearMap ∘L RL ∘L (C).symm.toContinuousLinearMap
  have hRK : RK = (c : ℝ) • D := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (C).surjective y
    change (∫ b, f (a b) • πK b (C x) ∂mK) = (c : ℝ) • C (RL ((C).symm (C x)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    let ψ (b : AdelicGroupPoints L G) : SK := f b • C (πL b x)
    calc
      (∫ b, f (a b) • πK b (C x) ∂mK) = ∫ b, ψ (a b) ∂mK := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun b => congrArg (f (a b) • ·)
          (cuspidalEquiv_rightAction K L w hpos hi I e hc hj J e' hc' hPD hW hG b x).symm
      _ = ∫ b, ψ b ∂(Measure.map a mK) :=
        (integral_map_equiv (a).toHomeomorph.toMeasurableEquiv ψ).symm
      _ = (c : ℝ) • (∫ b, ψ b ∂mL) := by rw [hmap, integral_smul_measure, ENNReal.coe_toReal]
      _ = (c : ℝ) • C (RL x) := by
        have hRLapply : RL x = ∫ b, f b • πL b x ∂mL :=
          fullAEL2CuspidalIntegratedAction_apply L G hPD hG T' j hj J e' hc' mL f hL x
        rw [hRLapply]
        have hint := (C).integral_comp_comm («μ» := mL) (fun b => f b • πL b x)
        exact congrArg ((c : ℝ) • ·) (by simpa only [ψ, map_smul] using hint)
  refine ⟨hRK, fun hRL => ?_⟩
  have hscale : (c : ℝ) • D = (algebraMap ℝ ℂ (c : ℝ)) • D := by
    ext1 x
    exact (algebraMap_smul ℂ (c : ℝ) (D x)).symm
  rw [hRK, hscale]
  exact isHilbertSchmidt_smul _ D (isHilbertSchmidt_postcomp _ (C).toContinuousLinearMap
    (isHilbertSchmidt_precomp RL (C).symm.toContinuousLinearMap hRL))

end Langlands.TraceFormula
