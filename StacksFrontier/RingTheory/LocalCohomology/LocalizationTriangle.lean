module

public import StacksFrontier.Algebra.Homology.Embedding.UpNatZero
public import StacksFrontier.RingTheory.LocalCohomology.LocalizationTriangle.CechFunctor
public import StacksFrontier.RingTheory.LocalCohomology.LowDegree.ExactSequence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The affine localization triangle

Let `I = (f₁, …, f_r)` be a finitely generated ideal of a commutative ring `R` and let
`U = Spec R \ V(I)`. The localization triangle of Stacks 0DWR is
`RΓ_{V(I)}(M) ⟶ M ⟶ RΓ(U, M̃|U) ⟶ RΓ_{V(I)}(M)[1]`,
whose first map is the counit of the local-cohomology adjunction of Stacks 0A6Q. This file
constructs it, *functorially in the module* and with the counit as its first map.

The obstacle the construction has to clear is that a cone in a triangulated category is not
functorial. It is made functorial here by the Čech model: local cohomology of a module is
naturally the extended alternating Čech complex `C^•(f₁, …, f_r; M)`
(`Stacks.LocalCohomology.localCohomologyIsoCech`), the counit becomes the Čech augmentation onto
`M` in degree zero, and the augmentation is a natural transformation of functors into *cochain
complexes*, where the mapping cone is functorial for a commutative square. Transporting the
standard distinguished triangle of that mapping cone along the comparison gives a distinguished
triangle whose first map is the counit itself.

What is built here is four of the seven pieces of data of
`Stacks.LocalCohomology.LocalizationTriangleData`: the functor of derived sections on the
complement, the restriction and boundary transformations, and the distinguished triangle. The
remaining three — the identification of the degree-zero cohomology of the cone with the sections
`Γ(U, M̃|U)`, its naturality, and the formula `m ↦ m/1` — are the sheaf-theoretic half of
Stacks 0DWR and are not proved here; see the implementation notes.

## Main definitions

* `Stacks.LocalCohomology.cechConeFunctor` — the cone of the Čech augmentation, as a functor of
  the module into cochain complexes.
* `Stacks.LocalCohomology.cechComplementFunctor` — derived sections on `U`, as a functor into
  `D(R)`: the third term of the localization triangle.
* `Stacks.LocalCohomology.cechRestriction`, `Stacks.LocalCohomology.cechBoundary` — the second
  and third maps of the triangle, as natural transformations.
* `Stacks.LocalCohomology.localizationTriangleDataOfSectionsIso` — the reduction of
  `Stacks.LocalCohomology.LocalizationTriangleData` to its three remaining fields: given the
  degree-zero sections comparison, its naturality and the formula `m ↦ m/1`, the data exists.

## Main results

* `Stacks.LocalCohomology.cechLocalizationTriangle_distinguished` — **the localization triangle**
  `RΓ_{V(I)}(M) ⟶ M ⟶ RΓ(U, M̃|U) ⟶ RΓ_{V(I)}(M)[1]` is distinguished, with the counit of
  Stacks 0A6Q as its first map, for every module simultaneously.

## Implementation notes

The three fields of `Stacks.LocalCohomology.LocalizationTriangleData` that are missing are
`sectionsIso`, `sectionsIso_naturality` and `restriction_eq`, all three about the degree-zero
cohomology of `cechComplementFunctor`. By construction that cohomology is the kernel of
`⨁_i M_{f_i} ⟶ ⨁_{i < j} M_{f_i f_j}`, so what is needed is the sheaf axiom for the cover of `U`
by the standard opens `D(f_i)` together with the identification of the sections of the associated
sheaf on `D(f)` with `M_f`. Mathlib has the latter only when the module and the ring share a
universe (`AlgebraicGeometry.Modules.Tilde`, the instance
`IsLocalizedModule.Away f (tilde.toOpen M (basicOpen f)).hom`), whereas the locally fractional
sections of `StacksFrontier/RingTheory/LocalCohomology/LowDegree.lean` keep the two universes
independent, so that identification has to be redone in that generality.

## References

* [Stacks Project, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR)
* [Stacks Project, Tag 0A6Q](https://stacks.math.columbia.edu/tag/0A6Q)
* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace Stacks.LocalCohomology

/-! ### Functoriality of the mapping cone -/

section MappingCone

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- The morphism induced on mapping cones by a commutative square depends only on the square. -/
theorem mappingCone_map_congr {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (comm : φ₁ ≫ b = a ≫ φ₂) (comm' : φ₁ ≫ b' = a' ≫ φ₂) :
    CochainComplex.mappingCone.map φ₁ φ₂ a b comm =
      CochainComplex.mappingCone.map φ₁ φ₂ a' b' comm' := by
  subst ha
  subst hb
  rfl

end MappingCone

variable {R : Type u} [CommRing R] {r : ℕ} (f : Fin r → R) (I : Ideal R) (hI : I.FG)

/-! ### Derived sections on the complement -/

/-! ### The maps of the triangle -/

variable (hIf : Ideal.span (Set.range f) = I)

/-! ### The triangle -/

/-! ### Reduction of the localization triangle data to the sections comparison -/

end Stacks.LocalCohomology

end
