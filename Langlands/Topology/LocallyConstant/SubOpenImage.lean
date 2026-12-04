import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Smaller opens of an open subspace

For an open `O` of a topological space `X` and an open `V` of the subspace `O`, the
open embedding of `O` carries `V` to an open of `X`. This file gives the homeomorphism
from `V` onto that image, the inclusion of the image in `O`, and the resulting linear
equivalence between locally constant functions on the image and on `V`. -/

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace Topology

namespace Langlands.Topology

variable {X : TopCat.{u}} (O : Opens X)

/-- A smaller open of an open subspace is homeomorphic to its image in the ambient space. -/
def subOpenImageHomeomorph (V : Opens O) : V ≃ₜ O.isOpenEmbedding.functor.obj V :=
  O.isOpenEmbedding.isEmbedding.homeomorphImage (V : Set O)

/-- The homeomorphism onto the image does not move points of the ambient space. -/
@[simp] theorem subOpenImageHomeomorph_apply_coe (V : Opens O) (x : V) :
    ((subOpenImageHomeomorph O V x : O.isOpenEmbedding.functor.obj V) : X) =
      ((x : O) : X) := rfl

/-- The image of a smaller open of `O` is contained in `O`. -/
theorem subOpenImage_le (V : Opens O) : O.isOpenEmbedding.functor.obj V ≤ O := by
  intro x hx
  change x ∈ (O.inclusion' : O → X) '' (V : Set O) at hx
  obtain ⟨z, _, rfl⟩ := hx
  exact z.property

/-- Composition with `subOpenImageHomeomorph` identifies locally constant functions on the
image of `V` with locally constant functions on `V`. -/
def subOpenLocallyConstantEquiv (V : Opens O) (R : Type v) (N : Type w) [Semiring R]
    [AddCommMonoid N] [Module R N] :
    LocallyConstant (O.isOpenEmbedding.functor.obj V) N ≃ₗ[R] LocallyConstant V N where
  toFun := LocallyConstant.comap
    (ContinuousMap.mk (subOpenImageHomeomorph O V) (subOpenImageHomeomorph O V).continuous)
  invFun := LocallyConstant.comap
    (ContinuousMap.mk (subOpenImageHomeomorph O V).symm
      (subOpenImageHomeomorph O V).symm.continuous)
  left_inv t := by
    ext x
    exact congrArg t ((subOpenImageHomeomorph O V).apply_symm_apply x)
  right_inv t := by
    ext x
    exact congrArg t ((subOpenImageHomeomorph O V).symm_apply_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem subOpenLocallyConstantEquiv_apply (V : Opens O) (R : Type v) (N : Type w)
    [Semiring R] [AddCommMonoid N] [Module R N]
    (t : LocallyConstant (O.isOpenEmbedding.functor.obj V) N) (x : V) :
    subOpenLocallyConstantEquiv O V R N t x = t (subOpenImageHomeomorph O V x) := rfl

end Langlands.Topology
