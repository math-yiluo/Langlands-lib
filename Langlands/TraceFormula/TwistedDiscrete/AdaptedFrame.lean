import Langlands.TraceFormula.TwistedDiscrete.StrongElliptic
import Langlands.Automorphic.GroupSchemeAdaptedCasimirProof
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof
import Langlands.Representation.Archimedean.ProductSmoothInfinitesimalCharacter

/-! # The adapted Casimir on smooth compact-finite vectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Archimedean Langlands.Archimedean.SmoothVectorEnveloping

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d n : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {K : Subgroup (InfiniteAdelicGroupPoints F G)} {X : Fin n → smoothModel F d}
  {J : Finset (Fin n)} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "ιf" => ContinuousMonoidHom.toMonoidHom (ofFinite F G)
local notation "I" => 𝓘(ℝ, smoothModel F d)

/-- The central sum of squares for a family adapted to the compact subgroup. -/
def signedSquares (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (J : Finset (Fin n)) : AdelicEnvelopingAlgebra F G hs :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  letI := smoothLieGroup F G hs
  letI : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let u := fun i => UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] GroupLieAlgebra I M)
    ((1 : ℂ) ⊗ₜ[ℝ] (X i : GroupLieAlgebra I M)) ^ 2
  (∑ i, u i) - (2 : ℂ) • ∑ i ∈ J, u i

/-- A spanning family of tangent directions with specified compact directions
and central signed sum of squares. -/
def AdaptedFrame (hs : SmoothOfRelativeDimension d G.X.hom) (K : Subgroup M)
    (X : Fin n → smoothModel F d) (J : Finset (Fin n)) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  Submodule.span ℝ (Set.range X) = ⊤ ∧
    (∀ j ∈ J, ∃ c : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ c ∧ c 0 = 1 ∧ (∀ t, c t ∈ K) ∧
      mfderiv 𝓘(ℝ) I c 0 (1 : ℝ) = X j) ∧
    signedSquares hs X J ∈ Subalgebra.center ℂ (AdelicEnvelopingAlgebra F G hs)

theorem exists_adaptedFrame (hs : SmoothOfRelativeDimension d G.X.hom)
    (hG : IsConnectedReductive G) (hK : Langlands.CompactIwasawa.IsMaximalCompact K) :
    ∃ (n : ℕ) (X : Fin n → smoothModel F d) (J : Finset (Fin n)), AdaptedFrame hs K X J :=
  adelicAdaptedCasimir F G K hs hG hK

/-- Segal's scalar theorem on the entire infinite smooth domain. Only the
abstract group of the complementary factor is used, so give it the discrete
topology in the product theorem. -/
theorem smoothDomain_center_scalar [CompleteSpace V] (hG : IsConnectedReductive G)
    (π : A →* (V →L[ℂ] V)) (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π) (z : AdelicEnvelopingAlgebra F G hs)
    (hz : z ∈ Subalgebra.center ℂ (AdelicEnvelopingAlgebra F G hs)) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
    ∃ c : ℂ, ∀ w : Langlands.Archimedean.smoothVectors I (π.comp ιi),
      (envelopingAction (π.comp ιi) (adelicDifferentialCommutator_of_smooth F G hs) z w : V) =
        c • (w : V) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let R := Langlands.Archimedean.smoothVectors I (π.comp ιi)
  by_cases hzero : R = ⊥
  · refine ⟨0, fun w => ?_⟩
    have hw : w.val ∈ R := w.property
    rw [hzero, Submodule.mem_bot] at hw
    have he : w = 0 := Subtype.ext hw
    rw [he, map_zero, Submodule.coe_zero, smul_zero]
  suffices h : ∀ {Φ : Type} [Group Φ] (j : Φ →* A), (∀ a b, Commute (ιi a) (j b)) →
      (∀ g : A, ∃ a b, g = ιi a * j b) →
      ∃ c : ℂ, ∀ w : R,
        (envelopingAction (π.comp ιi) (adelicDifferentialCommutator_of_smooth F G hs) z w : V) =
          c • (w : V) by
    apply h ιf (factors_commute F G)
    intro g
    refine ⟨infinite F G g, finite F G g, ?_⟩
    change g = pair F G (infinite F G g) 1 * pair F G 1 (finite F G g)
    rw [AdelicGroupPoints.pair_mul, mul_one, one_mul, pair_projections]
  intro Φ _ j hcomm hgen
  let : TopologicalSpace Φ := ⊥
  let : DiscreteTopology Φ := ⟨rfl⟩
  let S := ProductSmoothVectors.smoothSubspace (smoothModel F d) ιi j π
  have hRS : R ≤ S := fun w hw => ⟨hw, ⊥, isOpen_discrete _, fun b hb => by
    rw [Subgroup.mem_bot.mp hb, map_one, map_one, one_apply_eq_self]⟩
  obtain ⟨c, hc⟩ := ProductSmoothVectors.exists_smul_of_adjointInvariant ιi j π hcomm
    (adelicDifferentialCommutator_of_smooth F G hs) hgen hu hirr (show S ≠ ⊥ from fun h => hzero (bot_unique (hRS.trans h.le)))
    z (fun g => ⟨adelicEnvelopingConjugation F G hs g,
      adelicEnvelopingConjugation_ι_tmul F G hs g,
      adelicEnvelopingCenterConjugation F G hs hG g z hz⟩)
  exact ⟨c, fun w => hc ⟨w, hRS w.property⟩⟩

private theorem curve_mem (W : Submodule ℂ V) [FiniteDimensional ℂ W] (f : ℝ → V)
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ, V) ∞ f) (hw : ∀ t, f t ∈ W) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, V) f 0 (1 : ℝ) ∈ W := by
  let P : V →L[ℝ] V := W.starProjection.restrictScalars ℝ
  have he : P ∘ f = f := by
    funext t
    change W.starProjection (f t) = f t
    exact Submodule.starProjection_eq_self_iff.mpr (hw t)
  have hP : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) P (f 0) :=
    P.differentiableAt.mdifferentiableAt
  have hd := mfderiv_comp (0 : ℝ) hP (hf.mdifferentiableAt (by simp))
  rw [he, ContinuousLinearMap.mfderiv_eq] at hd
  have h₁ := congrArg (fun L : ℝ →L[ℝ] V => L 1) hd.symm
  exact (Submodule.starProjection_eq_self_iff (K := W)
    (v := (mfderiv 𝓘(ℝ) 𝓘(ℝ, V) f 0 (1 : ℝ) : V))).mp h₁

/-- A finite-dimensional invariant space is preserved by each derivative
along a tangent curve in the acting subgroup. -/
theorem compact_direction_mem {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Group H] [TopologicalSpace H] [ChartedSpace B H] {K' : Subgroup H}
    (π : H →* (V →L[ℂ] V)) (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (hw : W ≤ Langlands.Archimedean.smoothVectors 𝓘(ℝ, B) π)
    (hk : ∀ k ∈ K', ∀ w ∈ W, π k w ∈ W) (c : ℝ → H) (hc : ∀ t, c t ∈ K') (h0 : c 0 = 1)
    (w : V) (hw' : w ∈ W) (hsmooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ, B) ∞ c) :
    lieDerivative 𝓘(ℝ, B) π (mfderiv 𝓘(ℝ) 𝓘(ℝ, B) c 0 (1 : ℝ)) w ∈ W := by
  have hf : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, V) ∞ (orbitMap π w) := hw hw'
  have hd := curve_mem W (orbitMap π w ∘ c) (hf.comp hsmooth) (fun t => hk _ (hc t) w hw')
  rw [mfderiv_comp_apply 0 (hf.mdifferentiableAt (by simp))
    (hsmooth.mdifferentiableAt (by simp)), h0] at hd
  exact hd

/-- The central signed sum acts by a scalar. The remaining compact squares
preserve every finite-dimensional smooth compact-invariant subspace. -/
theorem AdaptedFrame.stable [CompleteSpace V] (hX : AdaptedFrame hs K X J)
    (hG : IsConnectedReductive G) (π : A →* (V →L[ℂ] V))
    (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (hirr : IsTopologicallyIrreducible π)
    (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hw : W ≤ smoothDomain hs (π.comp ιi))
    (hk : ∀ k ∈ K, ∀ w ∈ W, π (ιi k) w ∈ W) (w : V) (hw' : w ∈ W) :
    ellipticVector hs X (π.comp ιi) w ∈ W := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let R := π.comp ιi
  let L := fun i => lieDerivative I R (X i)
  have hL (i) (hi : i ∈ J) (x : V) (hx : x ∈ W) : L i x ∈ W := by
    obtain ⟨c, hc, h0, hK, hci⟩ := hX.2.1 i hi
    have h := compact_direction_mem (B := smoothModel F d) R W hw hk c hK h0 x hx hc
    rw [hci] at h
    exact h
  have hsum : (2 : ℂ) • ∑ i ∈ J, L i (L i w) ∈ W :=
    W.smul_mem _ (W.sum_mem (fun i hi => hL i hi _ (hL i hi _ hw')))
  obtain ⟨a, ha⟩ := smoothDomain_center_scalar (hs := hs) hG π hu hirr
    (signedSquares hs X J) hX.2.2
  let u : Langlands.Archimedean.smoothVectors I R := ⟨w, hw hw'⟩
  have he : (∑ i, L i (L i w)) - (2 : ℂ) • (∑ i ∈ J, L i (L i w)) = a • w := by
    have h := ha u
    simp only [signedSquares, map_sub, map_sum, map_smul, pow_two, map_mul, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Submodule.coe_sub,
      Submodule.coe_sum, Submodule.coe_smul, envelopingAction_ι_tmul, one_smul] at h
    exact h
  exact W.sub_mem hw' ((W.sub_mem_iff_left hsum).mp (he.symm ▸ W.smul_mem a hw'))

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
