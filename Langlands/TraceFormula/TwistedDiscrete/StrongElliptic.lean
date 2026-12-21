import Langlands.TraceFormula.TwistedDiscrete.SmoothEigenblock
import Langlands.Representation.Archimedean.SmoothDerivative
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Smooth invariant subspaces and elliptic coefficient rows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints Langlands.Geometry.Manifold
open Langlands.Archimedean

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
  {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- The vector-valued sum of squares with identity shift. -/
def ellipticVector (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (π : H∞ →* (V →L[ℂ] V)) (y : V) : V := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  exact y - ∑ i, lieDerivative I∞ π (X i) (lieDerivative I∞ π (X i) y)

/-- The strong smooth domain for the infinite factor. -/
def smoothDomain (hs : SmoothOfRelativeDimension d G.X.hom) (π : H∞ →* (V →L[ℂ] V)) : Submodule ℂ V := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  exact Langlands.Archimedean.smoothVectors I∞ π

variable {π : InfiniteAdelicGroupPoints F G →* (V →L[ℂ] V)} {hs} {y : V}

omit [LocallyOfFiniteType G.X.hom] in
/-- Differentiation in the moving slot at the identity. -/
theorem ellipticValue_moving (ℓ : V →L[ℂ] ℂ) (hy : y ∈ smoothDomain hs π) :
    ellipticValue hs X (fun a => ℓ (π a y)) = ℓ (ellipticVector hs X π y) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  change Langlands.Archimedean.IsSmoothVector I∞ π y at hy
  have step (Y : smoothModel F d) (w : V) (hw : Langlands.Archimedean.IsSmoothVector I∞ π w) :
      orbitD hs Y (fun a => ℓ (π a w)) = fun a => ℓ (π a (lieDerivative I∞ π Y w)) := by
    funext a
    let L := ℓ.restrictScalars ℝ
    let f : H∞ → V := fun b => π (a * b) w
    have hf : MDifferentiableAt I∞ 𝓘(ℝ, V) f 1 :=
      (hw.comp (contMDiff_const.mul contMDiff_id)).mdifferentiableAt (by simp)
    change mfderiv I∞ IC (L ∘ f) 1 Y = L (π a (lieDerivative I∞ π Y w))
    rw [mfderiv_comp 1 L.differentiableAt.mdifferentiableAt hf, ContinuousLinearMap.mfderiv_eq]
    exact congrArg L (apply_lieDerivative I∞ π a Y hw).symm
  rw [ellipticValue, ellipticVector, map_sub, map_sum, map_one, one_apply_eq_self]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [step _ _ hy, step _ _ (isSmoothVector_lieDerivative I∞ π _ hy)]
    simp only [map_one,
      one_apply_eq_self]

variable {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (j : V →ₗᵢ[ℂ] E) (hj : ∀ (a : InfiniteAdelicGroupPoints F G) (x : V), j (π a x) = ρ (ofInfinite F G a) (j x))

include hρ hj in
/-- A smooth vector in any isometrically embedded summand gives a smooth row
against arbitrary ambient vectors. Its row derivative is the strong operator
in the first slot. -/
theorem ellipticValue_row (hy : y ∈ smoothDomain hs π) (v : E) :
    (let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
     let := smoothChartedSpace F G hs
     ContMDiff I∞ IC ∞ (twistedOrbit ρ 1 (j y) v)) ∧
    ellipticValue hs X (twistedOrbit ρ 1 (j y) v) = inner ℂ (j (ellipticVector hs X π y)) v := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let ℓ := (innerSL ℂ v).comp j.toContinuousLinearMap
  let f := fun a => ℓ (π a y)
  have hf : ContMDiff I∞ IC ∞ f := (ℓ.restrictScalars ℝ).contDiff.contMDiff.comp
    (show Langlands.Archimedean.IsSmoothVector I∞ π y from hy)
  have he (a : H∞) : twistedOrbit ρ 1 (j y) v a = star (f a⁻¹) := by
    simp only [twistedOrbit, MonoidHom.one_apply, Circle.coe_one, one_mul]
    change inner ℂ (j y) _ = star (inner ℂ v (j (π a⁻¹ y)))
    rw [hj, Complex.star_def, inner_conj_symm, map_inv, ← inner_map_map_of_norm hρ (ofInfinite F G a)
      (ρ _ _), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hsrow : ContMDiff I∞ IC ∞ (twistedOrbit ρ 1 (j y) v) := by
    rw [funext he]
    exact Complex.conjCLE.contDiff.contMDiff.comp (hf.comp contMDiff_id.inv)
  refine ⟨hsrow, ?_⟩
  have hr : ellipticValue hs X (twistedOrbit ρ 1 (j y) v) = star (ellipticValue hs X f) := by
    rw [ellipticValue, ellipticValue, star_sub, star_sum, he, inv_one]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ =>
      orbitD_twice_star hs (X i) _ _ he ⟨hsrow, hf⟩)
  rw [hr, show ellipticValue hs X f = _ from ellipticValue_moving X ℓ hy]
  exact inner_conj_symm _ _

include hρ hj in
/-- Every finite-dimensional smooth subspace invariant under the full sum of
squares lies in the algebraic span of the ambient smooth coefficient rows. -/
theorem le_smoothEigenblocks (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (hw : W ≤ smoothDomain hs π) (ht : ∀ y ∈ W, ellipticVector hs X π y ∈ W) :
    W.map j.toLinearMap ≤ ⨆ s, smoothEigenblock hs X ρ s := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let T : W →ₗ[ℂ] W := {
    toFun := fun y => ⟨ellipticVector hs X π y, ht y y.property⟩
    map_add' := by
      intro x y
      have hx : Langlands.Archimedean.IsSmoothVector I∞ π x := hw x.property
      have hy : Langlands.Archimedean.IsSmoothVector I∞ π y := hw y.property
      apply Subtype.ext
      simp only [Submodule.coe_add, ellipticVector, lieDerivative_add I∞ π _ hx hy,
        lieDerivative_add I∞ π _ (isSmoothVector_lieDerivative I∞ π _ hx)
          (isSmoothVector_lieDerivative I∞ π _ hy), Finset.sum_add_distrib]
      abel
    map_smul' := by
      intro a x
      have hx : Langlands.Archimedean.IsSmoothVector I∞ π x := hw x.property
      apply Subtype.ext
      simp only [RingHom.id_apply, Submodule.coe_smul, ellipticVector,
        lieDerivative_smul I∞ π _ _ hx,
        lieDerivative_smul I∞ π _ _ (isSmoothVector_lieDerivative I∞ π _ hx),
        smul_sub, Finset.smul_sum] }
  have hT : T.IsSymmetric := by
    intro x y
    change inner ℂ (ellipticVector hs X π (x : V)) (y : V) =
      inner ℂ (x : V) (ellipticVector hs X π (y : V))
    rw [← j.inner_map_map, ← j.inner_map_map (x : V),
      ← (ellipticValue_row X hρ j hj (hw x.property) (j y)).2]
    let ℓ := (innerSL ℂ (j x)).comp j.toContinuousLinearMap
    have he : twistedOrbit ρ 1 (j x) (j y) = fun a => ℓ (π a y) := by
      funext a
      simp only [twistedOrbit, MonoidHom.one_apply, Circle.coe_one, one_mul, ← hj]
      rfl
    rw [he]
    exact ellipticValue_moving X ℓ (hw y.property)
  have htop := Submodule.orthogonal_eq_bot_iff.mp hT.orthogonalComplement_iSup_eigenspaces_eq_bot
  let p := j.toLinearMap.comp W.subtype
  have hmap : (⨆ s : ℂ, Module.End.eigenspace T s).map p ≤ ⨆ s, smoothEigenblock hs X ρ s := by
    rw [Submodule.map_iSup]
    refine iSup_le fun s => le_iSup_of_le (star s) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ellipticVector hs X π (x : V) = s • x.val :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
    change SmoothEigenrow hs X ρ (j x) (star s)
    have he := ellipticValue_row X hρ j hj (hw x.property)
    refine ⟨fun v => (he v).1, fun v => ?_⟩
    rw [(he v).2, hx', map_smul, inner_smul_left]
    rfl
  rw [htop] at hmap
  rintro _ ⟨x, hx, rfl⟩
  exact hmap ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
