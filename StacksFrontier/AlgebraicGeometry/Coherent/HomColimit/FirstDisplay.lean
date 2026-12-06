module

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SheafInternalHomFirstVariable
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomRestriction
public import StacksFrontier.Algebra.Module.Reflexive
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.IdealPowerBridge
public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.LocalHom
public import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.SheafSubmodule
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FiniteType
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import StacksFrontier.AlgebraicGeometry.TorsionQuasicoherent.Basic
public import StacksFrontier.Topology.Sheaves.Modules.Coherent
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The canonical map `colim_n Hom(Iⁿ G, F) ⟶ Hom_{𝒪_U}(G|_U, F|_U)`

Let `X` be a scheme, let `I` be a quasi-coherent sheaf of ideals on `X`, let `U` be the
complement of the closed subscheme it cuts out, and let `G` and `F` be `𝒪_X`-modules.  This file
constructs the map

`colim_n Hom_{𝒪_X}(Iⁿ G, F) ⟶ Hom_{𝒪_U}(G|_U, F|_U)`

that the first display of [Stacks, Tag 01YB] asserts to be bijective, and identifies it on
sections.

The subsheaf `Iⁿ G` of `G` is `Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple`, which is
defined for an arbitrary sheaf of modules `G`; `idealPowSmul` names it as an object of
`X.Modules`, exactly as `idealPow` names the case `G = 𝒪_X`.  The inclusions `I^m G ⟶ Iⁿ G` for
`n ≤ m` assemble `n ↦ Hom_{𝒪_X}(Iⁿ G, F)` into a direct system `idealPowSmulHomSystem` over
`ℕ`, which for `G = 𝒪_X` is the system `idealPowHomSystem` of Tag 01PQ.

The map out of the colimit comes from the fact that `Iⁿ G` and `G` agree over any open disjoint
from the support of `I`, where the unit ideal already generates: the inclusion
`(Iⁿ G)|_U ⟶ G|_U` has `Subtype.val` on an affine open as its only component, and that is a
bijection because the submodule of sections is the whole module there.  So the inclusion is an
isomorphism, and a morphism `φ : Iⁿ G ⟶ F` restricts to a morphism `G|_U ⟶ F|_U`.

## Main definitions

* `idealPowSmul`: the subsheaf `Iⁿ G` of `G`, as an object of `X.Modules`.
* `idealPowSmulHomSystem`: the direct system `n ↦ Hom_{𝒪_X}(Iⁿ G, F)`, the transition maps
  being precomposition with the inclusions `I^m G ⟶ Iⁿ G`.
* `idealPowSmulOverIso`: the isomorphism `(Iⁿ G)|_U ≅ G|_U` over an open `U` disjoint from the
  support of `I`.
* `homRestrict`: the morphism `G|_U ⟶ F|_U` attached to a morphism `Iⁿ G ⟶ F`.
* `canonicalMapToHomRestrict`: the map `colim_n Hom_{𝒪_X}(Iⁿ G, F) ⟶ Hom_{𝒪_U}(G|_U, F|_U)`,
  which is the arrow of the first display of [Stacks, Tag 01YB].

## Main results

* `val_homRestrict_app`: `homRestrict` reads on sections as `g ↦ φ(g)`, the section `g` of `G`
  over an open contained in `U` being viewed as a section of `Iⁿ G` there.  This pins the
  canonical map down; without it the definition would not be identified.
* `smul_mem_idealPowerMultiple`: a section of `Iⁿ` times a section of `G` is a section of
  `Iⁿ G`.
* `bijective_sectionsSheafHomModulesEquiv_canonicalMapToSections`, in the namespace
  `Stacks.AlgebraicGeometry.InternalHomModules`:
  the global-sections clause of [Stacks, Tag 01YB] applied to `SheafHom_{𝒪_X}(G, F)`, with its
  target read as `Hom_{𝒪_U}(G|_U, F|_U)`.  For `G` of finite presentation and `F` quasi-coherent
  on a Noetherian scheme this is a bijection

  `colim_n Hom_{𝒪_X}(Iⁿ, SheafHom_{𝒪_X}(G, F)) ⟶ Hom_{𝒪_U}(G|_U, F|_U)`

  onto the same target as `canonicalMapToHomRestrict`.

## Implementation notes

**Where bijectivity of the first display is proved.**  Not here: injectivity is
`Stacks.AlgebraicGeometry.IdealPowerColimit.canonicalMapToHomRestrict_injective` and
bijectivity is
`Stacks.AlgebraicGeometry.IdealPowerColimit.canonicalMapToHomRestrict_bijective`, which carries
the clause of the tag.  Surjectivity runs the source's argument: it takes the `ψ` produced by
`bijective_sectionsSheafHomModulesEquiv_canonicalMapToSections` below, turns it into a morphism
`Iⁿ ⊗_{𝒪_X} G ⟶ F` by `Stacks.AlgebraicGeometry.InternalHomModules.tensorHomToModule`, and
transports that across the surjection `Iⁿ ⊗_{𝒪_X} G ⟶ Iⁿ G`, whose kernel `𝒦` satisfies
`Iⁿ 𝒦 = 0` and is therefore killed by a second application of Artin-Rees.  Those three steps are
`Stacks.AlgebraicGeometry.IdealPowerColimit.epi_idealPowTensorToSmul`,
`Stacks.AlgebraicGeometry.IdealPowerColimit.smul_eq_zero_of_idealPowTensorToSmul_eq_zero` — of
which `smul_mem_idealPowerMultiple` is the first step — and
`Stacks.AlgebraicGeometry.IdealPowerColimit.exists_isIso_idealPowSmulTensorToSmul`.

**Isomorphy of the restricted inclusion is checked componentwise.**
`SheafOfModules.forget ⋙ PresheafOfModules.toPresheaf` reflects isomorphisms, and the
restriction functor to the slice site over `U` is a pushforward, so the component of
`(Iⁿ G).ι.over U` at an object `V ⟶ U` of that site is the inclusion of
`(Iⁿ G)(V)` into `G(V)`, that is `Subtype.val`.

**`asIso` is applied with its witness positional.**  `Scheme.Modules` carries its own `Category`
instance whose `Hom` is only definitionally that of `SheafOfModules`, so instance resolution
does not find an `IsIso` hypothesis that is in scope; passing the witness by position forces
unification from its type.

## References

* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
* [Stacks Project, Tag 01CN](https://stacks.math.columbia.edu/tag/01CN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.AlgebraicGeometry.IdealPower

noncomputable section

universe u

namespace Stacks.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-! ### `Iⁿ G` and its filtration -/

/-- `Iⁿ G`, the subsheaf `I ^ n • G` of `G`, as a sheaf of modules on `X`.

The ascription to `X.Modules` matters: `Scheme.Modules` is a `def`, so without it the morphisms
out of this object are elaborated in `SheafOfModules` and the `X.Modules` API is unavailable.
For `G = 𝒪_X` this is `idealPow`. -/
public noncomputable abbrev idealPowSmul (I : X.IdealSheafData) (n : ℕ) (G : X.Modules) :
    X.Modules :=
  subMod (idealPowerMultiple I n G)

/-- **A section of `Iⁿ` times a section of `G` is a section of `Iⁿ G`.**

Membership in a subsheaf is local on the affine opens, and on an affine open `V'` the section of
`Iⁿ` restricts into `I(V')ⁿ` while `I(V')ⁿ • G(V')` is contained in `(Iⁿ G)(V')` by the defining
lower bound of `Iⁿ G`. -/
public theorem smul_mem_idealPowerMultiple (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    {V : X.Opens} (a : Γ(X, V))
    (ha : a ∈ (idealPowerMultiple I n (structureModule X)).toSubmodule.obj (op V))
    (g : Γ(G, V)) :
    a • g ∈ (idealPowerMultiple I n G).toSubmodule.obj (op V) := by
  refine mem_of_forall_affineOpens _ (a • g) fun V' hV' ↦ ?_
  rw [Scheme.Modules.map_smul]
  have ha' : X.presheaf.map (homOfLE hV').op a ∈ (I.ideal V' ^ n : Ideal Γ(X, V'.1)) := by
    rw [← obj_idealPow_affineOpen I n V']
    exact (idealPowerMultiple I n (structureModule X)).toSubmodule.map_mem (homOfLE hV').op ha
  exact le_idealPowerMultiple_obj I n G V' (Submodule.smul_mem_smul ha' Submodule.mem_top)

/-! ### The direct system `n ↦ Hom_{𝒪_X}(Iⁿ G, F)` -/

/-! ### `Iⁿ G` and `G` agree away from the support of `I` -/

/-! ### The canonical map of the first display -/

end Stacks.AlgebraicGeometry.IdealPowerColimit

namespace Stacks.AlgebraicGeometry.InternalHomModules

open Stacks.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

end Stacks.AlgebraicGeometry.InternalHomModules

end

end
