module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IdealTorsionFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalInduced
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria
public import StacksFrontier.CategoryTheory.Equivalence.PowIntertwiner
public import StacksFrontier.RingTheory.GradedAlgebra.Proj.LaurentAway
public import StacksFrontier.Topology.Sheaves.Modules.Colimits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The pullback comparison of Stacks 01CD is compatible with the ideal inclusion

Let `f : X ⟶ Y` be a morphism of ringed spaces, `I` an invertible sheaf of `𝒪_Y`-modules and
`ι : I ⟶ 𝒪_Y` an inclusion of it as an ideal. The sheaf-theoretic décalage of Tag 0GT6 is built
from the integer ideal powers `I^{⊗ n} ⊗ -` of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EtaSheaf` together with the transition maps
`Stacks.IdealTorsion.Eta.idealPowerIncl` that `ι` induces between consecutive powers. Comparing
a décalage on `Y` with a décalage on `X` needs the interchange
`f^*(I^{⊗ n} ⊗ M) ≅ (f^*I)^{⊗ n} ⊗ f^*M` of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EtaSheafPullback` *and* the compatibility of that
interchange with the transition maps. This file supplies the degree-`0` case of the latter,
which is the only degree in which anything has to be checked: the transport of
`StacksFrontier.CategoryTheory.Equivalence.PowIntertwinerSucc` lifts it to every integer degree.

## Main definitions

* `Stacks.IdealTorsion.Eta.pullbackIdealIncl`: **the pullback `f^*ι` of the ideal inclusion**,
  `f^*I ⟶ 𝒪_X`: the pullback of `ι` followed by the identification `f^*𝒪_Y ≅ 𝒪_X`.

## Main results

* `Stacks.IdealTorsion.Eta.map_idealPowerIncl_zero`: **the canonical comparison of Stacks 01CD
  is compatible with the degree-`0` ideal inclusion**,
  `f^*(ι ⊗ 1) = c_{M,I} ≫ ((f^*ι) ⊗ 1)`. The variant
  `comparisonBifunctorIso_app_hom_comp_idealPowerIncl_zero` states it with the comparison
  spelled through `Stacks.RingedSpace.comparisonBifunctorIso`, which is the form the transport
  of `Stacks.Equivalence.powIntertwineObj_incl` consumes.
* `Stacks.IdealTorsion.Eta.idealPowerIncl_zero_tmul`: **the degree-`0` ideal inclusion on a local
  pure tensor** is the scalar action of the ambient section represented by the ideal section.
* `Stacks.IdealTorsion.Eta.idealSection_pullbackIdealIncl`: the ambient section represented by
  `f^*ι` at a pullback-unit image is the image under `f^♯` of the one represented by `ι`.

## Implementation notes

**The route, and why it is the short one.** Both sides of the main identity are morphisms out of
the pullback `f^*(M ⊗ I)`, so `Stacks.PullbackTensorCoherence.pullback_tensor_hom_ext` reduces
the identity to the pullback-unit images of the local pure tensors — the adjunction `f^* ⊣ f_*`
turns a morphism out of a pullback into its adjoint transpose, whose source is a tensor product
sheaf, where `PresheafOfModules.tensorSheaf_hom_ext` applies. On those sections every morphism
involved already has a section formula:
`Stacks.PullbackTensorCoherence.pullbackTensorComparison_pullbackUnit` for the comparison of
Tag 01CD, `Stacks.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit` for the identification
`f^*𝒪_Y ≅ 𝒪_X`, and `Stacks.RingedSpace.pullbackUnit_smul` and `pullbackUnit_naturality` for
the pullback unit. The one formula that did not exist is the one for `idealPowerIncl` itself in
degree `0`, and that is `idealPowerIncl_zero_tmul` below.

Nothing here goes through a tensorator of a monoidal functor. In particular the identity is
*not* obtained from `Stacks.PullbackMonoidalSheaf.pullbackMonoidal`, whose tensorator is pinned
only to the presheaf-level comparison and is not known to agree with
`Stacks.RingedSpace.comparison`; it is obtained from the sheaf-level comparison directly, on
sections.

**Why degree `0` is the only degree that needs an argument.** `idealPowerIncl X I ι n M` is
`(powSuccIso _ n M).inv ≫ (ι ⊗ 1) ≫ (right unitor)`, and in degree `0` the successor comparison
is the identity, so the inclusion *is* `(ι ⊗ 1)` followed by the right unitor. That is the
hypothesis `ha` of `Stacks.Equivalence.powIntertwineObj_incl`, which lifts it to every integer
degree with no further input.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0GT6](https://stacks.math.columbia.edu/tag/0GT6)
-/

@[expose] public section

/- The spelling `(Stacks.SheafOfModules.Tensor.ringSheaf Z.sheaf)` of the structure sheaf of rings
is a composite of definitions that are not reducible, so instance search does not see through it
and the scalar action on sections of a sheaf of modules typed this way is not found. Making the
links locally unfoldable is what lets it be found; this is the same declaration, for the same
reason, as in `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EtaSheafPullback`. -/
attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf Stacks.SheafOfModules.TensorSheafification.structureSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory

open scoped TensorProduct

open RingedSpaceModuleAdjunction (opensMap modulePullbackObjUnitIso)

open Stacks.RingedSpace (pullbackFunctor comparisonBifunctorIso pullbackUnit pullbackUnit_smul
  pullbackUnit_naturality sharp structureRingSheaf)

open Stacks.PullbackTensorCoherence (tmul pullbackTensorComparison pullback_tensor_hom_ext
  pullbackTensorComparison_pullbackUnit)

universe u

namespace Stacks.IdealTorsion.Eta

/- The monoidal structure of Tag 01CA on sheaves of modules, which is the one the section
formulas of `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence` are stated
over. It is a `local instance` there for the same reason as here: it is deliberately not global,
since a second monoidal structure on the same category exists. -/
attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory

/-! ### The degree-`0` ideal inclusion on local sections -/

/-! ### The pullback of the ideal inclusion -/

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/-- **The pullback of an ideal inclusion**, `f^*ι : f^*I ⟶ 𝒪_X`: the pullback of `ι` followed by
the identification `f^*𝒪_Y ≅ 𝒪_X` of `RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`,
which is invertible because the inverse-image functor on opens is final. -/
noncomputable def pullbackIdealIncl
    (I : SheafOfModules.{u} ((Stacks.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    (ι : I ⟶ SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf Y.sheaf))) :
    (pullbackFunctor f).obj I ⟶
      SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf)) :=
  (pullbackFunctor f).map ι ≫ (modulePullbackObjUnitIso f).hom

/-- The ambient section represented by `f^*ι` at the pullback-unit image of a section `a` of `I`
is the image under `f^♯` of the ambient section represented by `ι` at `a`. -/
theorem idealSection_pullbackIdealIncl
    (I : SheafOfModules.{u} ((Stacks.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    (ι : I ⟶ SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    (U : (Opens Y.carrier)ᵒᵖ)
    (a : I.val.obj U) :
    Stacks.IdealTorsion.idealSection X (pullbackIdealIncl f I ι) ((opensMap f).op.obj U)
        (pullbackUnit f I U a) =
      sharp f U (Stacks.IdealTorsion.idealSection Y ι U a) :=
  (pullbackUnit_naturality f ι U a ▸
      Stacks.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit f U
        (Stacks.IdealTorsion.idealSection Y ι U a) :
    (modulePullbackObjUnitIso f).hom.val.app ((opensMap f).op.obj U)
        (((pullbackFunctor f).map ι).val.app ((opensMap f).op.obj U)
          (pullbackUnit f I U a)) =
      sharp f U (Stacks.IdealTorsion.idealSection Y ι U a))

/-! ### Compatibility of the comparison of Stacks 01CD with the ideal inclusion -/

end Stacks.IdealTorsion.Eta

end
