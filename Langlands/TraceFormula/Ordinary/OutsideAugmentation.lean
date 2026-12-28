import Langlands.TraceFormula.Ordinary.RadiusSelection

/-! # The radius of an action trivial near the archimedean identity -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Manifold ContDiff Topology TensorProduct
open Langlands.Analysis Langlands.Archimedean Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open TwistedDiscrete

section Lie
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Y : Type*} [TopologicalSpace Y] (I : ModelWithCorners ℝ E Y) [I.Boundaryless]
  {L : Type*} [Group L] [TopologicalSpace L] [ChartedSpace Y L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The algebra character killing the Lie generators. -/
def augmentation (L : Type*) [Group L] [TopologicalSpace L] [ChartedSpace Y L]
    [LieGroup I (minSmoothness ℝ 3) L] :
    UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L) →ₐ[ℂ] ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ 0

variable (π : L →* (H →L[ℂ] H)) (h : ∀ᶠ g in 𝓝 (1 : L), ∀ x, π g x = x)

omit [CompleteSpace E] [I.Boundaryless] [LieGroup I ∞ L] [LieGroup I (minSmoothness ℝ 3) L] in
include h in
theorem derivative_zero (X : GroupLieAlgebra I L) (x : H) :
    Langlands.Archimedean.lieDerivative I π X x = 0 := by
  have he : orbitMap π x =ᶠ[𝓝 1] fun _ => x := h.mono fun g hg => hg x
  unfold Langlands.Archimedean.lieDerivative
  rw [he.mfderiv_eq, mfderiv_const]
  simp

include h in
theorem action_augmentation (z : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
    (x : Langlands.Archimedean.smoothVectors I π) :
    SmoothVectorManifold.envelopingAction I π z x = augmentation I L z • x := by
  induction z using Langlands.Archimedean.InfinitesimalCharacter.envInduction generalizing x with
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]; rfl
  | «ι» Z =>
    revert x
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      intro x
      apply Subtype.ext
      rw [SmoothVectorManifold.envelopingAction_ι_tmul, derivative_zero I π h, augmentation,
        UniversalEnvelopingAlgebra.lift_ι_apply]
      simp
    | add Z W hZ hW =>
      intro x
      rw [map_add, map_add, LinearMap.add_apply, hZ, hW, map_add, add_smul]
  | mul Z W hZ hW => rw [map_mul, Module.End.mul_apply, hW, hZ, map_mul, mul_smul]
  | add Z W hZ hW => rw [map_add, LinearMap.add_apply, hZ, hW, map_add, add_smul]

end Lie

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)

/-- The infinitesimal character obtained by restricting the augmentation to the centre. -/
def trivialInfinitesimal : CanonicalInfinitesimalCharacter F G hs := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hs
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  exact (augmentation 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
    (InfiniteAdelicGroupPoints F G)).comp (Subalgebra.center ℂ _).val

variable (h : ∀ᶠ g in 𝓝 (1 : InfiniteAdelicGroupPoints F G),
    canonicalNormOneProjection hG (ofInfinite F G g) = 1)

include h in
theorem infinitesimal_of_projection {π : UnitaryClass.{0,0} (normOneSubgroup F G)}
    {ν : CanonicalInfinitesimalCharacter F G hs} (hν : π.HasInfinitesimal hG ν) :
    ν = trivialInfinitesimal hs := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hs
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let ρ := archimedeanAction (π.model.inflated hG) (π.model.inflated_norm hG)
    (ofInfinite F G).toMonoidHom
  have hρ : ∀ᶠ g in 𝓝 (1 : InfiniteAdelicGroupPoints F G), ∀ x, ρ g x = x := by
    filter_upwards [h] with g hg x
    change π.model.ρ (canonicalNormOneProjection hG (ofInfinite F G g)) x = x
    rw [hg, map_one]
    rfl
  obtain ⟨-, ⟨x, hx, hn, -, hsm⟩, hz, -⟩ := hν
  apply AlgHom.ext
  intro z
  apply smul_left_injective ℂ hn
  refine (hz z ⟨x,hsm⟩ hx).symm.trans ?_
  exact congrArg Subtype.val (action_augmentation 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
    ρ hρ z.val ⟨x,hsm⟩)

include h in
theorem radius_of_projection (C : ArchCartanFrame F G hs) {t : ℝ}
    {π : UnitaryClass.{0,0} (normOneSubgroup F G)} (hp : π ∈ radiusSet hG C t) :
    t = infinitesimalRadius F G hs C (trivialInfinitesimal hs) := by
  obtain ⟨ν, hν, rfl⟩ := hp
  rw [infinitesimal_of_projection hG hs h hν]

end Langlands.TraceFormula.Ordinary.OutsideRatios
