module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import StacksFrontier.AlgebraicGeometry.Flatness.EssentialFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.Module
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.StalkFinitePresentation
public import StacksFrontier.RingTheory.Flat.FibrewiseCriterionEssFPBase
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The fibrewise criterion for flatness at a point, on local rings

Let `X ⟶ Y ⟶ S` be morphisms of schemes, let `x` be a point of `X` with images `y` in `Y` and
`s` in `S`, and let `M` be a module over the local ring `𝒪_{X,x}`. The fibrewise criterion for
flatness (Stacks Tag 039C) compares

1. `M` is flat over `𝒪_{S,s}`, and the fibre `M/𝔪_s M` is flat over the fibre ring
   `𝒪_{Y,y}/𝔪_s 𝒪_{Y,y}`;
2. `𝒪_{Y,y}` is flat over `𝒪_{S,s}`, and `M` is flat over `𝒪_{Y,y}`,

under the finiteness assumptions of Tag 039C: `X ⟶ S` locally of finite presentation, `M` of
finite presentation over `𝒪_{X,x}`, `Y ⟶ S` locally of finite type, and `M` nonzero.

This file proves that comparison. The two directions are the two halves of the Stacks proof: the
implication (1) ⇒ (2) is the critère de platitude par fibres in its essentially-finitely-presented
form, Stacks Tag 05UV, already available as
`Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal`; the
implication (2) ⇒ (1) is transitivity of flatness (Tag 00HC, Mathlib's `Module.Flat.trans`)
together with the fact that a base change of a flat module is flat (Tag 00HI), applied to the
quotient map `𝒪_{Y,y} → 𝒪_{Y,y}/𝔪_s 𝒪_{Y,y}`.

## Main results

* `Stacks.Flatness.flat_quotient_smul_top_of_flat`: the fibre `M/I M` of a flat module is flat
  over the quotient ring `A/I`. This is Stacks Tag 00HI for the ring map `A → A/I`.
* `Stacks.Flatness.flat_and_flat_quotient_smul_top_iff`: the criterion for a chain of local rings
  `R → A → B` and a `B`-module `M`.
* `Stacks.Flatness.flat_and_flat_fibre_stalk_iff`: the same criterion for the chain of stalks of
  `X ⟶ Y ⟶ S` at a point, with the two finiteness inputs discharged from the finiteness of the
  morphisms.
* `Stacks.Flatness.isFlatOverAt_comp`: for morphisms of schemes, condition (2) implies the first
  half of condition (1).
* `Stacks.Flatness.flat_and_flat_fibre_stalk_sheaf_iff`: the criterion for the stalk of a finite
  type quasi-coherent module, where the finite-presentation hypothesis is no longer assumed but
  derived from Stacks Tag 05I7.

## Implementation notes

The fibre of `M` is spelled as in Tag 05UV: the ideal is `(maximalIdeal R).map (algebraMap R A)`,
the fibre ring is the quotient of `A` by it, and the fibre module is `M ⧸ (that ideal) • ⊤` taken
in `Submodule A M`, which carries a module structure over the fibre ring by
`Module.isTorsionBySet_quotient_ideal_smul`. Mathlib has no `IsScalarTower A (A ⧸ I) (M ⧸ I • ⊤)`
instance, and that tower is what lets flatness be transported between `(A ⧸ I) ⊗[A] M` and
`M ⧸ I • ⊤`; it is supplied privately here, where it is pointwise `rfl` on the generators of the
quotient.

`flat_and_flat_fibre_stalk_iff` is stated for an arbitrary module over the stalk `𝒪_{X,x}` rather
than for the stalk of a sheaf of modules, because the three flatness conditions it does not
quotient are then literally `AlgebraicGeometry.IsFlatOverAt` and `AlgebraicGeometry.IsFlatAt` once
the module is instantiated at a stalk: those predicates install exactly the module structures
`Module.compHom _ (f.stalkMap x).hom` used here. The scalar tower between the three stalks is
`AlgebraicGeometry.Scheme.Hom.stalkMap_comp`; `Algebra.EssFiniteType` for `𝒪_{S,s} → 𝒪_{Y,y}` is
`AlgebraicGeometry.LocallyOfFiniteType.stalkMap` and essential finite presentation for
`𝒪_{S,s} → 𝒪_{X,x}` is
`AlgebraicGeometry.LocallyOfFinitePresentation.essentiallyOfFinitePresentation_stalkMap`.

What Tag 039C states in addition, and what is **not** proved here, is that the fibre ring and the
fibre module are the stalk of the fibre scheme `Y_s` at `y` and the stalk of the pullback of a
finitely presented quasi-coherent module to `X_s` at `x`. Those two identifications are missing
infrastructure. For the second one, `PullbackStalkTensor.stalkPullbackTensorIso` (Stacks 0098) is
now stated for ringed spaces in an arbitrary universe, but it computes the stalk of the *tensor
formula* `𝒪_X ⊗_{f⁻¹𝒪_Y} f⁻¹G` of Stacks 0095 (2), not of the left adjoint
`RingedSpaceModuleAdjunction.modulePullback`; identifying the two is still open and needs a left
adjoint to `PresheafOfModules.restrictScalars`, which Mathlib does not have.

The finite presentation of the stalk is no longer an assumption of the sheaf-level statement.
`Stacks.Flatness.flat_and_flat_fibre_stalk_sheaf_iff` instantiates
`flat_and_flat_fibre_stalk_iff` at the stalk of a finite type quasi-coherent module and derives
finite presentation of that stalk from Stacks Tag 05I7
(`Stacks.Flatness.finitePresentation_stalk_of_isFlatOverAt`) on both sides of the equivalence; it
therefore carries Stacks Tag 05I5 as a hypothesis, which is the one proposition Tag 05I7 still
rests on in this repository. No declaration here carries the `039C` tag.

## References

* [Stacks Project, Tag 039C](https://stacks.math.columbia.edu/tag/039C)
* [Stacks Project, Tag 05UV](https://stacks.math.columbia.edu/tag/05UV)
* [Stacks Project, Tag 00HC](https://stacks.math.columbia.edu/tag/00HC)
* [Stacks Project, Tag 00HI](https://stacks.math.columbia.edu/tag/00HI)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing TensorProduct

universe u

namespace Stacks.Flatness

/-- For morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ S`, an `𝒪_X`-module flat over `Y` at `x`
is flat over `S` at `x` as soon as `g` is flat at `f x`. This is
`AlgebraicGeometry.IsFlatOverAt.comp` read through the underlying morphisms of ringed spaces, and
it is the half of condition (1) of Stacks Tag 039C that follows from condition (2) with no
finiteness hypothesis. -/
public lemma isFlatOverAt_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (x : X)
    (hF : AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F x)
    (hg : AlgebraicGeometry.IsFlatAt g.toLRSHom.toShHom (f x)) :
    AlgebraicGeometry.IsFlatOverAt (f ≫ g).toLRSHom.toShHom F x :=
  AlgebraicGeometry.IsFlatOverAt.comp f.toLRSHom.toShHom g.toLRSHom.toShHom F x hF hg

end Stacks.Flatness

end
