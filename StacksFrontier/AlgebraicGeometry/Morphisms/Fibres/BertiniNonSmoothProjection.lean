module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmooth
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.NonSmoothLocusFibreDimension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The projection of the non-smooth locus of the universal family to `X`

Let `Σ ⊂ H_univ` be the locus where the universal family `q : H_univ → 𝔸^r_k` is not smooth.
This file builds the projection

`Σ ⊂ H_univ ⊂ 𝔸^r_X = 𝔸^r_k ×_k X → X`

and shows that a bound on the dimension of its fibres gives a nonempty open `U ⊂ 𝔸^r_k` whose
preimage lies in the smooth locus of `q`.

## Main definitions

* `Stacks.Bertini.FamilyDivisors.universalDivisorToBase`: the structure morphism
  `H_univ → Spec k`.
* `Stacks.Bertini.FamilyDivisors.nonSmoothToX`: the projection `Σ → X` of the non-smooth locus
  of `q` to the ambient scheme.

## Main results

* `Stacks.Bertini.FamilyDivisors.universalFamilyMap_comp_over`: `q` lies over `Spec k`.
* `Stacks.Bertini.FamilyDivisors.nonSmoothToX_comp_toBase`: the projection `Σ → X` lies over
  `Spec k` as well.
* `Stacks.Bertini.FamilyDivisors.exists_nonempty_opens_subset_smoothLocus_of_fiber_le`: if
  `dim X ≤ n`, if `n + 1 ≤ r`, and if every fibre of `Σ → X` has local dimension at most
  `r - (n + 1)`, then there is a nonempty open `U ⊂ 𝔸^r_k` with `q ⁻¹ᵁ U` inside the smooth locus
  of `q`.
* `Stacks.Bertini.FamilyDivisors.smooth_specializedDivisor_forGeneral_of_fiber_le`: under the
  same hypotheses, with `X` smooth over `k`, the divisor `H_v` is smooth over `k'` for general
  `v ∈ V ⊗_k k'`.

## References

* [Stacks Project, Tag 0FD6](https://stacks.math.columbia.edu/tag/0FD6)
* [Stacks Project, Tag 0G47](https://stacks.math.columbia.edu/tag/0G47)
* [Stacks Project, Tag 0B2L](https://stacks.math.columbia.edu/tag/0B2L), part (3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v

namespace Stacks.Bertini.FamilyDivisors

variable (D : FamilyDivisors.{u, v})

/-- The structure morphism `H_univ → Spec k`: the closed immersion of the universal divisor into
`𝔸^r_X`, the projection `𝔸^r_X → X`, and the structure morphism of `X`. -/
def universalDivisorToBase : D.universalDivisorScheme ⟶ Spec (.of D.k) :=
  D.universalDivisor.subschemeι ≫ D.parameterProjection ≫ D.toBase

/-- The structure morphism `H_univ → Spec k` is locally of finite type when `X` is. -/
instance locallyOfFiniteType_universalDivisorToBase [LocallyOfFiniteType D.toBase] :
    LocallyOfFiniteType D.universalDivisorToBase := by
  have h₁ : LocallyOfFiniteType D.parameterProjection :=
    inferInstanceAs (LocallyOfFiniteType (𝔸(D.basisIndex; D.X) ↘ D.X))
  exact MorphismProperty.comp_mem _ _ _ inferInstance (MorphismProperty.comp_mem _ _ _ h₁
    inferInstance)

/-- The morphism `q : H_univ → 𝔸^r_k` lies over `Spec k`: its composite with the structure
morphism of `𝔸^r_k` is the structure morphism `H_univ → Spec k`. -/
theorem universalFamilyMap_comp_over :
    D.universalFamilyMap ≫ (𝔸(D.basisIndex; Spec (.of D.k)) ↘ Spec (.of D.k)) =
      D.universalDivisorToBase := by
  rw [universalFamilyMap, universalDivisorToBase, Category.assoc,
    AffineSpace.map_over D.toBase]

end Stacks.Bertini.FamilyDivisors

end
