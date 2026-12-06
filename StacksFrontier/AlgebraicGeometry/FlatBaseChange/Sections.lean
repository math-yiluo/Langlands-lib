module

public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
public import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.Basic
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Flat base change preserves finiteness of the sections over a qcqs open

Let `φ : A ⟶ B` be a flat ring map and `V` an open of `Spec A` whose underlying scheme is
quasi-compact and quasi-separated. Then

  `Module.Finite A Γ(Spec A, V) → Module.Finite B Γ(Spec B, Spec.map φ ⁻¹ᵁ V)`.

This is a degree-zero consequence of [Stacks, Tag 02KH].

## Main results

* `Stacks.AlgebraicGeometry.FlatBaseChange.module_finite_of_ringEquiv`: finiteness of a module
  transports along a ring isomorphism and a compatible additive isomorphism.
* `Stacks.AlgebraicGeometry.FlatBaseChange.topIso_hom_appLE_top_apply`: the restriction of scalars
  along `V.ι.appLE ⊤ ⊤`, read through `AlgebraicGeometry.Scheme.Opens.topIso`, is the canonical
  `R`-algebra structure of `Γ(Spec R, V)`.
* `Stacks.AlgebraicGeometry.FlatBaseChange.module_finite_baseModule_iff`: for a module on
  `V.toScheme` isomorphic to the structure sheaf, the finiteness of its global sections over the
  scalars of [Stacks, Tag 02KH] is the finiteness of `Γ(Spec R, V)` over `R`.
* `Stacks.AlgebraicGeometry.FlatBaseChange.module_finite_sections_preimage_of_flat`: flat base
  change preserves finiteness of the sections over a qcqs open.

## Implementation notes

* The scalar structures of [Stacks, Tag 02KH] are restrictions of scalars along
  `AlgebraicGeometry.Scheme.Hom.appLE ⊤ ⊤` and are not instances. The module structures of
  `module_finite_baseModule_iff` and `module_finite_of_ringEquiv` are therefore *explicit*
  arguments, so that no rewriting happens underneath an instance argument.
* The site functor `TopologicalSpace.Opens.map ψ.base` of a morphism of schemes is
  `CategoryTheory.Functor.Final`, and
  `(SheafOfModules.pushforward ψ.toRingCatSheafHom).IsRightAdjoint` holds by
  `AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction`; neither is found by instance
  search at the spelling `SheafOfModules.pullbackObjUnitToUnit` needs, so both are restated here.

## References

* [Stacks Project, Tag 0AWC](https://stacks.math.columbia.edu/tag/0AWC)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.SectionsBaseChange
open scoped TensorProduct

universe u

namespace Stacks.AlgebraicGeometry.FlatBaseChange

/-! ### Transporting finiteness along a ring isomorphism -/

/-! ### The scalar structure on the sections over an open of an affine scheme -/

/-! ### The pullback of the structure sheaf -/

/-- The direct image functor on sheaves of modules along a morphism of schemes is a right
adjoint. -/
instance isRightAdjoint_pushforward_toRingCatSheafHom {Y Z : Scheme.{u}} (ψ : Y ⟶ Z) :
    (SheafOfModules.pushforward.{u} ψ.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction ψ).isRightAdjoint

/-! ### Quasi-compactness and quasi-separatedness of an open of a Noetherian scheme -/

/-! ### Flat base change of the sections over a qcqs open -/

end Stacks.AlgebraicGeometry.FlatBaseChange

end
