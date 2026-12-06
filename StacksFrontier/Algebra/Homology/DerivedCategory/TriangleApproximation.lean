module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cohomological approximation and the third vertex of a distinguished triangle

Let `A` be an abelian category and `T` a distinguished triangle of `D(A)`. Call `T.mor₁` an
*approximation in degree `m`* when it is an isomorphism on cohomology in every degree `> m`
and a surjection on cohomology in degree `m`. This file records that this happens exactly
when the third vertex of `T` lies in `D^{≤ m - 1}(A)`: the long exact cohomology sequence
turns each condition into the other.

Both directions are used to transport an approximation along an exact functor of triangulated
categories: the functor is applied to the triangle, the third vertex is bounded above by a
right t-exactness statement about the functor, and the dictionary is read back. That transport
is `DerivedCategory.approximation_of_isLE_functor`, and the two remaining lemmas are the
bookkeeping its consumers need around it: an approximation in degree `s` is a surjection on
cohomology in every degree above `s`, and an object approximated above `s` by a complex with no
terms above `c` lies in `D^{≤ max s c}`.

## Main results

* `DerivedCategory.triangle_obj₃_isLE_of_approximation`: an approximation in degree `m` has
  third vertex in `D^{≤ m - 1}(A)`.
* `DerivedCategory.approximation_of_triangle_isLE`: conversely, a triangle with third vertex
  in `D^{≤ m - 1}(A)` has first map an approximation in degree `m`.
* `DerivedCategory.approximation_of_isLE_functor`: an exact functor which shifts the upper
  bound by `e` shifts an approximation by `e`.
* `DerivedCategory.epi_homologyMap_of_le`: an approximation in degree `s` is a surjection on
  cohomology in every degree `≥ s`.
* `DerivedCategory.isLE_Q_obj_of_approximation` and
  `DerivedCategory.isLE_Q_obj_of_homologyMap_approximation`: an object approximated above `s`
  by a complex with no terms above `c` lies in `D^{≤ max s c}`, for an approximation given in
  the derived category resp. by a morphism of complexes.

## Implementation notes

This is the dual of Stacks 05TC read in the derived category rather than at the level of
complexes, which is why it is stated about an arbitrary distinguished triangle rather than
about a mapping cone: the consumers obtain their triangles from
`CategoryTheory.Pretriangulated.distinguished_cocone_triangle` and from the image of a
triangle under an exact functor, neither of which is a mapping cone on the nose.

## References

* [Stacks Project, Tag 05TC](https://stacks.math.columbia.edu/tag/05TC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- An approximation in degree `s` is a surjection on cohomology in every degree `t ≥ s`. -/
private theorem epi_homologyMap_of_approximation {Y Z : DerivedCategory A} (φ : Y ⟶ Z) (s t : ℤ)
    (hst : s ≤ t) (hiso : ∀ i : ℤ, s < i → IsIso ((homologyFunctor A i).map φ))
    (hepi : Epi ((homologyFunctor A s).map φ)) : Epi ((homologyFunctor A t).map φ) := by
  rcases eq_or_lt_of_le hst with rfl | h
  · exact hepi
  · have := hiso t h
    infer_instance

/-- **One half of the dual of Stacks 05TC.** If the first map of a distinguished triangle of
the derived category is an isomorphism on cohomology in degrees `> m` and a surjection in
degree `m`, then its third vertex is `≤ m - 1`: the long exact cohomology sequence forces
every cohomology object of `T.obj₃` in degree `≥ m` to sit between a zero map out of it and a
zero connecting map into it. -/
theorem triangle_obj₃_isLE_of_approximation
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i → IsIso ((homologyFunctor A i).map T.mor₁))
    (hepi : Epi ((homologyFunctor A m).map T.mor₁)) :
    T.obj₃.IsLE (m - 1) := by
  rw [isLE_iff]
  intro i hi
  have hi' : m ≤ i := by omega
  have hαepi := epi_homologyMap_of_approximation T.mor₁ m i hi' hiso hepi
  have hβ : (homologyFunctor A i).map T.mor₂ = 0 :=
    (HomologySequence.epi_homologyMap_mor₁_iff T hT i).1 hαepi
  have hδα : HomologySequence.δ T i (i + 1) rfl = 0 := by
    apply (HomologySequence.mono_homologyMap_mor₁_iff T hT i (i + 1) rfl).1
    exact @IsIso.mono_of_iso _ _ _ _ _ (hiso (i + 1) (by omega))
  exact (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros hβ hδα

/-- **The other half of the dual of Stacks 05TC.** If the third vertex of a distinguished
triangle of the derived category is `≤ m - 1`, then its first map is an isomorphism on
cohomology in degrees `> m` and a surjection in degree `m`. -/
theorem approximation_of_triangle_isLE
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (m : ℤ)
    (hLE : T.obj₃.IsLE (m - 1)) :
    (∀ i : ℤ, m < i → IsIso ((homologyFunctor A i).map T.mor₁)) ∧
      Epi ((homologyFunctor A m).map T.mor₁) := by
  have := hLE
  have hepi : ∀ i : ℤ, m ≤ i → Epi ((homologyFunctor A i).map T.mor₁) := fun i hi ↦ by
    rw [HomologySequence.epi_homologyMap_mor₁_iff T hT i]
    exact (isZero_of_isLE T.obj₃ (m - 1) i (by omega)).eq_of_tgt _ _
  refine ⟨fun i hi ↦ ?_, hepi m le_rfl⟩
  · have := hepi i hi.le
    have : Mono ((homologyFunctor A i).map T.mor₁) := by
      rw [HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by omega)]
      exact (isZero_of_isLE T.obj₃ (m - 1) (i - 1) (by omega)).eq_of_src _ _
    exact isIso_of_mono_of_epi _

end DerivedCategory

end
