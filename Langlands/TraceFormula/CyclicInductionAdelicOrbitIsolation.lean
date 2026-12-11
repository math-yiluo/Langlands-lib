import Langlands.TraceFormula.CyclicInductionRationalOrbitIsolation
import Langlands.TraceFormula.GeneralLinearInductionGlobalMatchingStatement
import Langlands.TraceFormula.GlobalizationTensor
import Langlands.TraceFormula.PositiveAverageOrbitSupport
import Langlands.TraceFormula.GeneralLinearPositiveScalars

/-! # Restriction coefficient isolation after the positive average -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.JacquetLanglands
open SigmaLiftCharacterIdentity (coefficients)

universe u v

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth

variable {K L : Type u} [Field K] [Field L] [NumberField L]
  [Algebra K L] {m d : ℕ}

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "A" => AdelicGroupPoints L GLₘ
set_option hygiene false in
local notation "H" => normOneSubgroup L GLₘ
set_option hygiene false in
local notation "E" => GeneralLinearGroupPoints.adelicHomeomorph L m

variable (T : CommGroupScheme (Spec (CommRingCat.of L))) (i : T.toGrp ⟶ GLₘ)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) I)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
/-- A compact support bound elliptic at an upper finite place gives a
clopen restriction coefficient cutoff. If an adelic test supported in
that bound satisfies the cutoff, the surviving rational norm-one orbits
of its positive average have the selected restriction characteristic
polynomial over the base field. -/
def CyclicInductionAdelicOrbitIsolationStatement
    {K L : Type u} [Field K] [Field L] [NumberField L] [Algebra K L] {m d : ℕ}
    (T : CommGroupScheme (Spec (CommRingCat.of L))) (i : T.toGrp ⟶ GLₘ)
    [(characterRestrict i).range.FiniteIndex] : Prop :=
  ∀ (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ d → 0 < m →
    ∀ (b : Module.Basis (Fin d) K L)
      (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (w : FinitePlace L) (j : K →+* F)
      (embed : GeneralLinear m (FiniteCompletion L w) →* GeneralLinear (m * d) F),
    (∀ q : GeneralLinear m L, embed (Matrix.GeneralLinearGroup.map (algebraMap L (FiniteCompletion L w)) q) =
      Matrix.GeneralLinearGroup.map j (restrictionEmbedding b m q)) →
    let project := fun x : A => FiniteAdelicGL.localProjection L m w (AdelicGL.finite L m (E x))
    ∀ (C : Set A), IsCompact C → (∀ x ∈ C, IsRegularElliptic (project x)) →
    ∀ (g₀ : GeneralLinear m L), IsRegularElliptic g₀ → IsRegularSemisimple (restrictionEmbedding b m g₀) →
    ∃ B : Set (Fin (m * d) → F), IsCompact B ∧ IsClopen B ∧
      coefficients (Matrix.GeneralLinearGroup.map j (restrictionEmbedding b m g₀)) ∈ B ∧
      ∀ (ρ : Measure (intrinsicSubgroup L T)) (f : A → ℂ),
        Function.support f ⊆ C →
        (∀ x, f x ≠ 0 → coefficients (embed (project x)) ∈ B) →
      ∀ (r : H) (q : GeneralLinear m L), E r.val = AdelicGL.rational L m q →
        (∃ x : H, (∫ a, f (positivePointMap L GLₘ T i a * (x⁻¹ * r * x : H).val) ∂ρ) ≠ 0) →
        (restrictionEmbedding b m q).val.charpoly = (restrictionEmbedding b m g₀).val.charpoly

include hi e in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Bound the support after averaging and apply rational orbit isolation
in adelic matrix coordinates. Restriction identifies Galois conjugates
up to lower conjugacy. -/
theorem cyclicInductionAdelicOrbitIsolation :
    CyclicInductionAdelicOrbitIsolationStatement.{u, v} (K := K) (m := m) (d := d) T i := by
  intro σ hσ hm b F _ _ _ _ w j embed hι project C hc hEll g₀ hγ hγreg
  classical
  obtain ⟨C₁, hC₁, hCoord, hAvg⟩ :=
    positiveAverageOrbitSupport L GLₘ T i hi I e C hc
  let eNorm (x : H) := E x.val
  have hproj (y z : A)
      (h : atPlace L GLₘ (.inr w) y = atPlace L GLₘ (.inr w) z) :
      project y = project z := by
    change GlobalizationTensor.finiteComponent L m w (E y) =
      GlobalizationTensor.finiteComponent L m w (E z)
    rw [GlobalizationTensor.finiteComponent_adelicHomeomorph,
      GlobalizationTensor.finiteComponent_adelicHomeomorph, h]
  have hEll₁ (x : AdelicGL L m) (hx : x ∈ eNorm '' C₁) :
      IsRegularElliptic (FiniteAdelicGL.localProjection L m w (AdelicGL.finite L m x)) := by
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨y, hy, h⟩ := hCoord z hz
    change IsRegularElliptic (project z.val)
    rw [← hproj y z.val (h w)]
    exact hEll y hy
  have hcmp : IsCompact (eNorm '' C₁) := hC₁.image ((E).continuous.comp continuous_subtype_val)
  obtain ⟨B, hBc, hBcl, _, hBγ, hIso⟩ :=
    cyclicInductionRationalOrbitIsolation K L σ d m hσ hm b F w j embed hι
      _ hcmp hEll₁ g₀ hγ hγreg Set.univ isOpen_univ (Set.mem_univ _)
  refine ⟨B, hBc, hBcl, hBγ, ?_⟩
  intro ρ f hf hCut r q hq hOrb
  obtain ⟨x, hx⟩ := hOrb
  obtain ⟨hC, y, hy, heq⟩ := (hAvg ρ f hf).1 (x⁻¹ * r * x) hx
  let z := eNorm x
  have hz : eNorm (x⁻¹ * r * x) = z⁻¹ * AdelicGL.rational L m q * z := by
    change E (x.val⁻¹ * r.val * x.val) = _
    rw [map_mul, map_mul, map_inv, hq]
  obtain ⟨s, k, hk⟩ := hIso q (by
    refine ⟨z, ?_, ?_⟩
    · rw [← hz]
      exact ⟨_, hC, rfl⟩
    · rw [← hz]
      change coefficients (embed (project (x⁻¹ * r * x : H).val)) ∈ B
      rw [← hproj y _ (heq w)]
      exact hCut y hy)
  rw [hk, map_mul, map_mul, map_inv, charpoly_glConj, restrictionEmbedding_entrywiseAut]
  convert charpoly_glConj ((restrictionGaloisUnit b (σ ^ (s : ℕ)) m)⁻¹)
    (restrictionEmbedding b m g₀) using 2

end Langlands.TraceFormula
