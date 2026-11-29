import Langlands.Automorphic.GroupSchemeWeilParabolicTransport
import Langlands.Global.AdelicNestedRadicalHaar
import Langlands.GroupScheme.AffineWeilBilinearSpecialFibre
import Langlands.TraceFormula.CyclicAdelicTests
import Langlands.TraceFormula.GeneralLinearRadicalIntegralVanishingProof
import Langlands.TraceFormula.GeneralLinearCuspFormLocalVanishingProof

/-! # Vanishing of radical integrals for the Weil restriction of `GL_n` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.TraceFormula

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicWeilRestriction Langlands.BaseChange

section Transport

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]
  {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {W : GroupScheme (Spec (CommRingCat.of K))} [IsAffine W.X.left] [LocallyOfFiniteType W.X.hom]
  (w : W ≅ AffineWeil.groupScheme K L G)
  (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W) (hG : IsConnectedReductive G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Vanishing of translated radical integrals is preserved by pullback along the
full adelic Weil comparison. -/
theorem weilRadicalIntegralVanishing_of_upper (f : AdelicGroupPoints L G → ℂ)
    (hf : ∀ (P : ProperRationalParabolic G) (x y : AdelicGroupPoints L G),
      ∫ m, f (x * (m : AdelicGroupPoints L G) * y)
        ∂properParabolicHaarMeasure L G hPD hG P = 0)
    (Q : ProperRationalParabolic W) (x y : AdelicGroupPoints K W) :
    ∫ m, f (ambientEquiv K L w (x * (m : AdelicGroupPoints K W) * y))
      ∂properParabolicHaarMeasure K W hPD hW Q = 0 := by
  obtain ⟨P, hmatch⟩ := exists_upper_parabolicRadical K L w hPD hW hG Q
  let e := weilRadicalAdelicEquiv K L w hPD hW hG Q P hmatch
  let μW := properParabolicHaarMeasure K W hPD hW Q
  let μL := properParabolicHaarMeasure L G hPD hG P
  let f' (z : AdelicSubgroupPoints.adelicPoints L G (properRationalParabolicRadicals hPD hG P)) :=
    f (ambientEquiv K L w x * (z : AdelicGroupPoints L G) * ambientEquiv K L w y)
  let : μW.IsHaarMeasure := AdelicSubgroupPoints.isHaarMeasure_normalizedHaarMeasure _
  let : μL.IsHaarMeasure := AdelicSubgroupPoints.isHaarMeasure_normalizedHaarMeasure _
  let : (Measure.map e μW).IsHaarMeasure := e.isHaarMeasure_map μW
  let c := haarScalarFactor (Measure.map e μW) μL
  have hc : Measure.map e μW = (c : ℝ≥0∞) • μL := isMulLeftInvariant_eq_smul _ _
  have hzero : ∫ z, f' z ∂μL = 0 := hf P (ambientEquiv K L w x) (ambientEquiv K L w y)
  calc
    _ = ∫ z, f' (e z) ∂μW := by
      congr 1
      funext z
      simp only [f', e, weilRadicalAdelicEquiv_val, map_mul]
    _ = ∫ z, f' z ∂(Measure.map e μW) :=
      (integral_map_equiv e.toHomeomorph.toMeasurableEquiv f').symm
    _ = 0 := by
      rw [hc, integral_smul_measure, hzero, smul_zero]

end Transport

private local instance radicalGLAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance radicalGLSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- On a finite completion of the upper field, vanishing constant terms of every
local slice imply vanishing of all translated rational radical integrals on the
Weil-restricted group. -/
def WeilRadicalVanishingStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive (cyclicWeilGroup K L n))
    (v : FinitePlace L) (f : AdelicGL L n → ℂ), Continuous f → HasCompactSupport f →
  (∀ x y : AdelicGL L n, HasVanishingConstantTerms
    (fun g : Langlands.GeneralLinear n (FiniteCompletion L v) =>
      f (x * AdelicGL.ofFinite L n (FiniteAdelicGL.localInclusion L n v g) * y))) →
  ∀ (Q : ProperRationalParabolic (cyclicWeilGroup K L n))
    (x y : AdelicGroupPoints K (cyclicWeilGroup K L n)),
    ∫ m, f (cyclicWeilAdelicMap K L n
        (x * (m : AdelicGroupPoints K (cyclicWeilGroup K L n)) * y))
      ∂properParabolicHaarMeasure K (cyclicWeilGroup K L n) hPD hW Q = 0

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
/-- Apply ordinary radical vanishing over the upper field and transport it through
its actual comparison with the restriction. -/
theorem weilRadicalVanishing : WeilRadicalVanishingStatement.{u} := by
  intro K L _ _ _ _ _ _ n hPD hW v f hcont hsupp hcusp Q x y
  let G := cyclicBaseGroup L n
  let hG : IsConnectedReductive G := isConnectedReductive_generalLinear L (Fin n)
  let e := GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)
  let w := AffineWeil.mapIso K L e
  let f' : AdelicGroupPoints L G → ℂ := f ∘ GeneralLinearGroupPoints.adelicHomeomorph L n
  have hf := generalLinearRadicalIntegralVanishing L n hPD hG v f hcont hsupp
    (generalLinearCuspFormLocalVanishing L n v f hcusp)
  have he (z : AdelicGroupPoints K (cyclicWeilGroup K L n)) :
      GeneralLinearGroupPoints.adelicHomeomorph L n (ambientEquiv K L w z) =
        cyclicWeilAdelicMap K L n z := by
    rw [ambientEquiv_apply]
    change GeneralLinearGroupPoints.adelicHomeomorph L n
      (adelicPointsEquiv K L G (AdelicGroupPoints.map K _ _ (AffineWeil.map K L e.hom) z)) = _
    rw [adelicPointsEquiv_map]
    rfl
  have h := weilRadicalIntegralVanishing_of_upper K L w hPD hW hG f' hf Q x y
  simp only [f', Function.comp_apply, he] at h
  exact h

end Langlands.TraceFormula
