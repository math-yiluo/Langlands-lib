import Langlands.TraceFormula.Ordinary.ConstantTermCenterBound
import Langlands.TraceFormula.TwistedDiscrete.ResidualAutomorphicRows
import Langlands.Representation.Archimedean.SmoothIntertwiner

/-! Uniform split orbit bounds for the automorphic representatives of joint blocks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff TensorProduct
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Archimedean Langlands.Archimedean.SmoothVectorEnveloping
open Langlands.Geometry.Manifold

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.ProperLevi

section Transport

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {M : Type*} [Group M] [TopologicalSpace M] [ChartedSpace A M] [LieGroup 𝓘(ℝ, A) ∞ M]
  [LieGroup 𝓘(ℝ, A) (minSmoothness ℝ 3) M]
  {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
  (π : M →* (V →L[ℂ] V)) (σ : M →* (V' →L[ℂ] V'))
  (T : V →L[ℂ] V') (hT : ∀ g v, T (π g v) = σ g (T v))

local notation "I" => 𝓘(ℝ, A)
local notation "T₀" => SmoothIntertwiner.map I π σ T hT

/-- Naturality for the action on the smooth domains, including the domain proofs. -/
theorem smoothMap_envelopingAction (hc : smoothVectorFieldCommutator I M)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I M))
    (v : Langlands.Archimedean.smoothVectors I π) :
    T₀ (envelopingAction π hc u v) = envelopingAction σ hc u (T₀ v) := by
  induction u using Langlands.Archimedean.InfinitesimalCharacter.envInduction generalizing v with
  | algebraMap c => rw [envelopingAction_algebraMap, envelopingAction_algebraMap, map_smul]
  | «ι» X =>
    induction X using TensorProduct.inductionOn with
    | tmul c x =>
      apply Subtype.ext
      rw [SmoothIntertwiner.map_apply, envelopingAction_ι_tmul, envelopingAction_ι_tmul,
        SmoothIntertwiner.map_apply, map_smul, SmoothIntertwiner.lieDerivative_map I π σ T hT x v.property]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mul x y hx hy => simp only [map_mul, Module.End.mul_apply, hx, hy]

end Transport

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (D : InductionData F G)

local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter D.hG
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "I" => 𝓘(ℝ, smoothModel F D.d)

/-- An automorphic representative of a finite vector on the canonical quotient,
including invariance along the split center. -/
def RealizesFiniteVector (x : E) (f : S) : Prop :=
  let φ := evaluate F G f.val
  IsAutomorphicFunctionOn F G D.hsmooth D.hcalc (AdelicGroupPoints.rationalSubgroup F G)
    (D.K.comap ιi) D.rho φ ∧
  IsLeftInvariantUnder F G (canonicalRationalSubgroup F G) φ ∧
  ((x : CanonicalQuotient F G → ℂ) =ᵐ[canonicalMeasure F G] fun q => φ q.out)

theorem exists_realizesFiniteVector {W : Submodule ℂ E}
    (hW : IsIrreducibleSubrepresentation π₀ W) {x : E}
    (hx : x ∈ W ⊓ canonicalL2FiniteSubmodule D.hG D.K) :
    ∃ f : S, RealizesFiniteVector D x f := by
  obtain ⟨j, -, hrep, -⟩ := adelicL2FiniteVectorRealization F G D.hG D.K D.hmax
    D.rho D.hrho D.hsmooth W hW
  exact ⟨j ⟨x, hx⟩, hrep ⟨x, hx⟩⟩

/-- The center acts by scalars on any smooth representative of a compact-finite
vector of a single irreducible summand of the canonical quotient. -/
theorem isCenterEigenfunction_of_finite {W : Submodule ℂ E}
    (hW : IsIrreducibleSubrepresentation π₀ W) {x : E}
    (hx : x ∈ W ⊓ canonicalL2FiniteSubmodule D.hG D.K) {f : S}
    (hi : IsLeftInvariantUnder F G (canonicalRationalSubgroup F G) (evaluate F G f.val))
    (hae : (x : CanonicalQuotient F G → ℂ) =ᵐ[canonicalMeasure F G]
      fun q => evaluate F G f.val q.out) :
    IsCenterEigenfunction D.hsmooth D.hcalc (evaluate F G f.val) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G D.hsmooth
  let := smoothLieGroup F G D.hsmooth
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let R := canonicalL2BoundedRightAction D.hG
  have hW' : IsIrreducibleSubrepresentation
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R) W := hW
  let : CompleteSpace W := hW.1.completeSpace_coe
  let π := invariantSubmoduleRepresentation R W (fun g v => hW'.2.2.1 g v v.property)
  have hirr : IsTopologicallyIrreducible π := irreducible_invariantSubmodule R W hW'
  have hu : ∀ g y z, ⟪π g y, π g z⟫_ℂ = ⟪y, z⟫_ℂ :=
    fun g y z => inner_map_map_of_norm (norm_canonicalL2RightAction D.hG) g y.val z.val
  obtain ⟨j, -, hrep, -, -, henv⟩ := adelicL2FiniteVectorRealization F G D.hG D.K D.hmax
    D.rho D.hrho D.hsmooth W hW
  let w : (W ⊓ canonicalL2FiniteSubmodule D.hG D.K : Submodule ℂ E) := ⟨x, hx⟩
  have hf : f = j w := finitePlotSmoothEvaluation_injective F G
    (eq_of_ae_eq_out D.hG f.val.property (j w).val.property hi (hrep w).2.1
      (hae.symm.trans (hrep w).2.2))
  subst f
  intro z
  obtain ⟨c, hscalar⟩ := smoothDomain_center_scalar (hs := D.hsmooth) D.hG π hu hirr z.val z.property
  obtain ⟨w', hw', y, hy, hjy⟩ := henv z.val w
  let v : Langlands.Archimedean.smoothVectors I (π.comp ιi) :=
    ⟨⟨x, hx.1⟩, isSmoothVector_invariantSubmodule (R.comp ιi) W
      (fun _ v => hW'.2.2.1 _ v v.property) ⟨x, hx.1⟩ (hw' ▸ w'.property)⟩
  have hT : ∀ (g : M) (u : W), W.subtypeL ((π.comp ιi) g u) =
      (R.comp ιi) g (W.subtypeL u) := fun _ _ => rfl
  have hmap : SmoothIntertwiner.map I (π.comp ιi) (R.comp ιi) W.subtypeL hT v = w' :=
    Subtype.ext hw'.symm
  have ht := smoothMap_envelopingAction (π.comp ιi) (R.comp ιi) W.subtypeL hT
    D.hcalc z.val v
  rw [hmap] at ht
  have hyeq : y = c • w := by
    apply Subtype.ext
    refine hy.trans ((congrArg Subtype.val ht.symm).trans ?_)
    rw [SmoothIntertwiner.map_apply, hscalar v, map_smul]
    rfl
  have hact : actualAdelicEnvelopingAction F G D.hsmooth z.val (j w) = c • j w := by
    rw [← hjy, hyeq, map_smul]
  refine ⟨c, fun b _ => ?_⟩
  have h := finitePlotSmoothSlice_actualEnvelopingAction F G D.hsmooth z.val b (j w)
  rw [hact, map_smul] at h
  exact h.symm

theorem RealizesFiniteVector.smoothRational {W : Submodule ℂ E}
    (hW : IsIrreducibleSubrepresentation π₀ W) {x : E}
    (hx : x ∈ W ⊓ canonicalL2FiniteSubmodule D.hG D.K) {f : S} (hf : RealizesFiniteVector D x f) :
    IsSmoothRationalEigenfunction D.hsmooth D.hcalc (evaluate F G f.val) :=
  ⟨hf.1.2.1, hf.1.1, isCenterEigenfunction_of_finite D hW hx hf.2.1 hf.2.2⟩

/-- One bound for all joint blocks of irreducible summands, uniform in
level, elliptic eigenvalue, and summand. -/
theorem exists_constantTermDimensionBound_of_joint (fam : StandardParabolicFamily F G) :
    ∃ b : ℕ, ∀ {n : ℕ} {X : Fin n → smoothModel F D.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
      {s : ℝ} {x : E} {f : S} {W : Submodule ℂ E}, IsIrreducibleSubrepresentation π₀ W →
      x ∈ jointFiniteBlock D.hG D.hsmooth X D.K U W s → RepresentsEigenrow D X U x s f →
      ConstantTermDimensionBound fam b (evaluate F G f.val) := by
  obtain ⟨b, hb⟩ := exists_constantTermDimensionBound_of_center D.hsmooth D.hcalc fam
  refine ⟨b, fun {_ _ _ _ _ _ _} hW hx hf => ?_⟩
  exact hb _ (RealizesFiniteVector.smoothRational D hW hx.1 ⟨hf.1, hf.2.1, hf.2.2.1⟩)

end Langlands.TraceFormula.Ordinary
