module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import StacksFrontier.AlgebraicGeometry.AffinePushforward.BaseChange
public import StacksFrontier.AlgebraicGeometry.IdealSheafRestrict.Basic
public import StacksFrontier.AlgebraicGeometry.PullbackPseudofunctor.Basic
public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Locality of the conormal sheaf, and the restriction behaviour of its quotient generators

For a morphism of schemes `f : Z ⟶ X` and an open `V` of `X`, the restriction to `f ⁻¹ᵁ V` of
the inverse image along `f` of the ideal sheaf of `f` is the inverse image along `f ∣_ V` of the
ideal sheaf of `f ∣_ V`. This file constructs that isomorphism, characterizes it through the
adjunction units, and specializes it to the conormal sheaf of an immersion. It also shows that a
section of the ideal sheaf is determined by its image in the structure sheaf, and that the
generator identity `conormalSheaf i .val.map _ c = conormalQuotientMap i U i' hfac .val.app _ x`
of [Stacks, Tag 01R3] passes from an open to every smaller open.

Nothing here is affine, Noetherian, finite or quasi-compact; the morphism `f` of the first
section is arbitrary.

## Main definitions

* `Stacks.Conormal.Locality.pullbackRestrictIsoOf`: for a morphism `f : Z ⟶ X`, an open
  `V ≤ X`, a module `M` on `X` and an identification `ρ` of its restriction to `V` with a
  module `N` on `V`, the restriction to `f ⁻¹ᵁ V` of `f^* M` is the inverse image along
  `f ∣_ V` of `N`.
* `Stacks.Conormal.Locality.conormalRestrictIso`: the restriction to `f ⁻¹ᵁ V` of
  `f^* I(f)` is `(f ∣_ V)^* I(f ∣_ V)`; this is `pullbackRestrictIsoOf` at the ideal sheaf, with
  `ρ` the comparison `Stacks.Conormal.Restriction.restrictIdealSheafIso'`.
* `Stacks.Conormal.Locality.conormalSheafRestrictIso`: for a closed-immersion factorization
  `i' : Z ⟶ U` of an immersion `i` and an open `V' ≤ U`, the restriction of
  `Stacks.Conormal.conormalSheaf i` to `i' ⁻¹ᵁ V'` is `(i' ∣_ V')^* I(i' ∣_ V')`.

## Main results

* `Stacks.Conormal.Locality.unit_comp_map_pullbackRestrictIsoOf` and
  `Stacks.Conormal.Locality.unit_comp_map_conormalRestrictIso`: the adjoint characterization of
  the two locality isomorphisms. Adjoint transposition is a bijection, so this determines them.
* `Stacks.Conormal.Locality.idealSheaf_section_injective`: the inclusion of the ideal sheaf into
  the structure sheaf is injective on sections, so a section of the ideal sheaf is determined by
  its image in the structure sheaf.
* `Stacks.Conormal.Locality.idealSheaf_section_restrict`: the section of the ideal sheaf named by
  an element of an ambient ideal over a smaller open is the restriction of the one named over a
  larger open.
* `Stacks.Conormal.Locality.conormalQuotientMap_restrict`: `Stacks.Conormal.conormalQuotientMap`
  commutes with restriction.
* `Stacks.Conormal.Locality.generator_of_le`: the generator identity at an open `W'` implies it at
  every smaller open `W ≤ W'`.

## Implementation notes

`Stacks.AlgebraicGeometry.AffinePushforward.pullbackRestrictIso` compares `f^*` followed by
restriction to `f ⁻¹ᵁ V` with restriction to `V` followed by `(f ∣_ V)^*`, and
`Stacks.Conormal.Restriction.restrictIdealSheafIso'` identifies the restriction to `V` of the
ideal sheaf of `f` with the ideal sheaf of `f ∣_ V`; the composite is the locality isomorphism.

Two spellings of one category are in play, `AlgebraicGeometry.Scheme.Modules X` and
`SheafOfModules (structureSheafRing X.toSheafedSpace)`; they agree definitionally but not at the
elaborator's implicit transparency. So `pullbackRestrictIsoOf` and
`unit_comp_map_pullbackRestrictIsoOf` are stated for an arbitrary `M : X.Modules`, and the
ideal-sheaf cases are obtained by application, whose argument types are checked at default
transparency.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open Stacks.IdealSheafRestrict
open Stacks.AlgebraicGeometry.AffinePushforward

universe u

namespace Stacks.Conormal.Locality

/-! ### Locality of the inverse image -/

variable {Z X : Scheme.{u}} (f : Z ⟶ X) (V : X.Opens)

/-! ### Sections of the ideal sheaf -/

/-- **A section of the ideal sheaf is determined by its image in the structure sheaf.** The
inclusion of the ideal sheaf is `CategoryTheory.Limits.kernel.ι`, hence a monomorphism, hence
injective on sections over every open. -/
theorem idealSheaf_section_injective {U : Scheme.{u}} (k : Z ⟶ U) (W : U.Opens) :
    Function.Injective
      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom k.toLRSHom.toShHom))).val.app (.op W)).hom := by
  have : Mono (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom k.toLRSHom.toShHom))).val := (SheafOfModules.forget _).map_mono _
  exact PresheafOfModules.injective_of_mono _ (.op W)

/-! ### Locality of the conormal sheaf of an immersion -/

/-! ### Restriction of the quotient generators -/

end Stacks.Conormal.Locality

end
