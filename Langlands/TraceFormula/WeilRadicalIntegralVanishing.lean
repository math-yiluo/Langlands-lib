import Langlands.Automorphic.GroupSchemeWeilParabolicTransport

/-! # Vanishing of test-function radical integrals under Weil restriction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.AdelicWeilRestriction Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula

private theorem properParabolicHaar_isHaar
    (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
    (P : ProperRationalParabolic G) :
    (properParabolicHaarMeasure F G hPD hG P).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _
    (AdelicSubgroupPoints.quotientMassNormalizer_ne_zero F G _)
    (AdelicSubgroupPoints.quotientMassNormalizer_ne_top F G _)

/-- Vanishing on all two-sided translates of upper-field parabolic radicals implies
the same vanishing for the pullback of the test function by the adelic Weil comparison. -/
def WeilRadicalIntegralVanishingStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    (G : GroupScheme (Spec (CommRingCat.of L))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (W : GroupScheme (Spec (CommRingCat.of K))) [IsAffine W.X.left] [LocallyOfFiniteType W.X.hom]
    (w : W ≅ AffineWeil.groupScheme K L G)
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W) (hG : IsConnectedReductive G)
    (f : AdelicGroupPoints L G → ℂ),
    (∀ (P : ProperRationalParabolic G) (x y : AdelicGroupPoints L G),
      ∫ m, f (x * (m : AdelicGroupPoints L G) * y) ∂properParabolicHaarMeasure L G hPD hG P = 0) →
    ∀ (Q : ProperRationalParabolic W) (x y : AdelicGroupPoints K W),
      ∫ m, f (ambientEquiv K L w (x * (m : AdelicGroupPoints K W) * y))
        ∂properParabolicHaarMeasure K W hPD hW Q = 0

set_option maxHeartbeats 1000000 in
theorem weilRadicalIntegralVanishing : WeilRadicalIntegralVanishingStatement.{u} := by
  intro K _ _ L _ _ _ _ G _ _ W _ _ w hPD hW hG f hvan Q x y
  obtain ⟨P, hP⟩ := exists_upper_parabolicRadical K L w hPD hW hG Q
  let a := ambientEquiv K L w
  let b := weilRadicalAdelicEquiv K L w hPD hW hG Q P hP
  let mK := properParabolicHaarMeasure K W hPD hW Q
  let mL := properParabolicHaarMeasure L G hPD hG P
  let : mK.IsHaarMeasure := properParabolicHaar_isHaar K W hPD hW Q
  let : mL.IsHaarMeasure := properParabolicHaar_isHaar L G hPD hG P
  let : mK.Regular := Measure.Regular.smul
    (AdelicSubgroupPoints.quotientMassNormalizer_ne_top K W _)
  let : (Measure.map b mK).IsHaarMeasure := b.isHaarMeasure_map mK
  let : (Measure.map b mK).Regular := Measure.Regular.map b.toHomeomorph
  let c := haarScalarFactor (Measure.map b mK) mL
  have hmap : Measure.map b mK = (c : ℝ≥0∞) • mL :=
    isMulLeftInvariant_eq_smul_of_regular _ _
  let ψ (m : AdelicSubgroupPoints.adelicPoints L G (properRationalParabolicRadicals hPD hG P)) :=
    f (a x * (m : AdelicGroupPoints L G) * a y)
  calc
    (∫ m, f (a (x * (m : AdelicGroupPoints K W) * y)) ∂mK) = ∫ m, ψ (b m) ∂mK := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun m => by
        change f (a (x * (m : AdelicGroupPoints K W) * y)) = _
        simp only [ψ, b, weilRadicalAdelicEquiv_val, map_mul, a]
    _ = ∫ m, ψ m ∂(Measure.map b mK) :=
      (integral_map_equiv b.toHomeomorph.toMeasurableEquiv ψ).symm
    _ = 0 := by
      rw [hmap, integral_smul_measure]
      change _ • (∫ m, f (a x * (m : AdelicGroupPoints L G) * a y) ∂mL) = 0
      rw [hvan P (a x) (a y), smul_zero]

end Langlands.TraceFormula
