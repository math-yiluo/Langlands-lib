module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.Dualizing.DerivedTorsion
public import StacksFrontier.RingTheory.Dualizing.LocalCohomology.Coreflection
public import StacksFrontier.RingTheory.Localization.Glueing.IdealPowerTorsion
public import StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Ext from a power-torsion module is unchanged by flat base change

Let `A → B` be a flat ring map and let `I ⊆ A` be a finitely generated ideal such that
`A/I → B/IB` is an isomorphism. Then, for every object `K` of `D(A)` whose cohomology modules
are `I`-power torsion and every object `X` of `D(A)`, derived extension of scalars induces a
bijection `Hom_{D(A)}(K, X) ≃ Hom_{D(B)}(K ⊗ᴸ_A B, X ⊗ᴸ_A B)`. Taking `K` and `X` to be
modules placed in degree zero and their shifts gives the isomorphism
`Ext^i_A(M, N) ≅ Ext^i_B(M ⊗_A B, N ⊗_A B)` for `M` an `I`-power torsion module.

The proof runs through the coreflection of `D(A)` onto the objects with `I`-power-torsion
cohomology, which is built by iterating, over a finite generating set `f₁, …, f_r` of `I`, the
fibre of the localization map `X ⟶ X[1/f_j]`. Three things make the argument work: an object of
`D(A)` has `I`-power-torsion cohomology exactly when all its localizations `X[1/f_j]` vanish;
a morphism from such an object into an `f`-local object vanishes; and `- ⊗_A B` carries
`f`-local modules to `f`-local modules, since it preserves invertibility of multiplication by
`f`. Consequently the coreflection `Y ⟶ X` stays a coreflection after applying
`- ⊗ᴸ_A B` viewed in `D(A)`, while on `Y` itself the unit `Y ⟶ (Y ⊗ᴸ_A B)_A` is already an
isomorphism because `Y` is `I`-power torsion — this last point is where flatness and the
isomorphism `A/I ≅ B/IB` enter, through Stacks 05E9.

## Main definitions

* `Dualizing.PowerTorsionBaseChange.locFunctor`, `Dualizing.PowerTorsionBaseChange.locUnit` —
  localization away from an element, as an endofunctor of `A`-modules, and its unit.
* `Dualizing.PowerTorsionBaseChange.locDerived`,
  `Dualizing.PowerTorsionBaseChange.locDerivedUnit` — the same on the derived category.

## Main results

* `Dualizing.PowerTorsionBaseChange.exists_finite_localization_coreflection` — the coreflection
  onto the objects killed by a finite family of idempotent localizations, together with the
  statement that a compatible triangulated functor carries it to a coreflection.
* `Dualizing.PowerTorsionBaseChange.bijective_mapDerivedCategory_map_of_powerTorsion` —
  derived extension of scalars is bijective on morphisms out of an object with
  `I`-power-torsion cohomology.
* `Dualizing.PowerTorsionBaseChange.bijective_extBaseChange_of_powerTorsion` — the induced map
  on `Ext` groups out of an `I`-power torsion module is bijective in every degree.

## References

* [Stacks Project, Tag 05EH](https://stacks.math.columbia.edu/tag/05EH)
* [Stacks Project, Tag 05E9](https://stacks.math.columbia.edu/tag/05E9)
* [Stacks Project, Tag 0AM0](https://stacks.math.columbia.edu/tag/0AM0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped ChangeOfRings

universe w u₁ u₂ v u

namespace Dualizing.PowerTorsionBaseChange

attribute [local instance] HasDerivedCategory.standard

section Localizations

variable {A : Type u} [CommRing A]

/-! ### Localization away from an element, as an endofunctor of modules -/

end Localizations

/-! ### Natural transformations out of the identity on derived categories

The degreewise unit of an exact endofunctor, the unit it induces on the derived category, the
comparison between the two, the transport of invertibility along an isomorphism, and the
vanishing criteria are *not* declared here. They are the repository's canonical declarations in
`StacksFrontier.RingTheory.Dualizing.LocalCohomology.Coreflection`. The four names that consumers
already address through this namespace are re-exported below, so that
`Dualizing.PowerTorsionBaseChange.derivedUnit` and `Dualizing.Coreflection.derivedUnit` are one
constant rather than two; the remaining ones are used here under their canonical names.

A second copy of each here would be content-identical but a distinct constant, and the results
proved here would then not compose with the other consumers of the coreflection. -/

export Dualizing.Coreflection (complexUnit derivedUnit derivedUnit_app_Q isIso_app_of_iso)

section Derived

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  (L : C ⥤ C) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (τ : 𝟭 C ⟶ L)

end Derived

/-! ### Coreflection onto the objects killed by a finite family of localizations -/

section Coreflection

open CategoryTheory.Pretriangulated

/-- A morphism from an object killed by an idempotent localization into an object on which the
localization unit is invertible vanishes. -/
lemma hom_eq_zero_of_isLocal {D' : Type*} [Category D'] [HasZeroMorphisms D']
    (F : D' ⥤ D') (η : 𝟭 D' ⟶ F) {T Z : D'}
    (hT : IsZero (F.obj T)) (hZ : IsIso (η.app Z)) (g : T ⟶ Z) : g = 0 := by
  have := hZ
  apply (cancel_mono (η.app Z)).1
  rw [zero_comp, ← Functor.id_map (f := g), η.naturality,
    hT.eq_of_tgt (η.app T) 0, zero_comp]

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

end Coreflection

/-! ### Derived extension and restriction of scalars along a flat map -/

section FlatBaseChange

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  {E : Type*} [Category E] [Abelian E] [HasDerivedCategory E]

variable {P : C ⥤ E} {Q : E ⥤ C} [P.Additive] [Q.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]

end FlatBaseChange

/-! ### Derived localization of modules -/

section DerivedLocalization

variable {A : Type u} [CommRing A]

end DerivedLocalization

/-! ### Morphisms out of a power-torsion object are unchanged by flat base change -/

section Main

universe uR uA uM

variable (A : Type uR) (B : Type uA) [CommRing A] [CommRing B] [Algebra A B]

end Main

end Dualizing.PowerTorsionBaseChange
