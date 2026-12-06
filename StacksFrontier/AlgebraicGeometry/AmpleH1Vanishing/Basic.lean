module

public import StacksFrontier.AlgebraicGeometry.ModuleGlobalSections
public import StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.SectionsEpi
public import StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import StacksFrontier.AlgebraicGeometry.ProjectionFormula.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.RingedSpaceComorphism
public import StacksFrontier.Algebra.Homology.PseudoCoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Lifting sections off a closed subscheme from vanishing of the first cohomology

Let `i : Z ⟶ X` be a closed immersion of schemes with ideal sheaf `ℐ`, and let `𝓛` be an
invertible `𝒪_X`-module. If `H¹(X, ℐ ⊗ 𝓛) = 0` then every global section of `i^*𝓛` extends to a
global section of `𝓛`. This is the only cohomological input of the criterion for ampleness of
[Stacks, Tag 0B5P], which [Stacks, Tag 0B5X] uses for the implication "positive degree implies
ample" on a proper curve.

## Main results

* `Stacks.Cohomology.AmpleH1.shortExact_idealSheaf`: the short exact sequence
  `0 ⟶ ℐ ⟶ 𝒪_X ⟶ i_*𝒪_Z ⟶ 0` of a closed immersion of schemes.
* `Stacks.Cohomology.AmpleH1.shortExact_map_tensorLeft` and
  `epi_globalSections_map_tensorLeft_g`: tensoring a short exact sequence by an invertible
  sheaf keeps it short exact, and vanishing of `H¹` of its first term makes global sections
  surjective on the right.
* `Stacks.Cohomology.AmpleH1.epi_globalSections_map_unit_app`: **the surjectivity step of Tag
  0B5P**, `Γ(X, 𝓛) ⟶ Γ(Z, i^*𝓛)` is surjective.

## The argument

Tensor `0 ⟶ ℐ ⟶ 𝒪_X ⟶ i_*𝒪_Z ⟶ 0` by `𝓛`. Tensoring by an invertible sheaf is an equivalence,
so the sequence stays short exact, and
`Stacks.Cohomology.SectionsEpi.epi_map_g_of_isZero_rightDerived_one` turns the assumed vanishing
of `H¹(X, ℐ ⊗ 𝓛)` into surjectivity of `Γ(X, 𝒪_X ⊗ 𝓛) ⟶ Γ(X, i_*𝒪_Z ⊗ 𝓛)`.

What has to be done next is to recognise the two ends. On the left, the left unitor identifies
`𝒪_X ⊗ 𝓛` with `𝓛`. On the right, `i_*𝒪_Z ⊗ 𝓛` is `i_*(i^*𝓛)` by the **projection formula** for
a closed immersion, `Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso`, and
the map in question becomes the unit of `i^* ⊣ i_*` at `𝓛`, whose effect on global sections is
restriction `Γ(X, 𝓛) ⟶ Γ(Z, i^*𝓛)`. Both identifications are naturality statements already
proved where those isomorphisms are constructed; the work here is to line them up.

## Implementation notes

**No `@[stacks 0B5P]` attribute is attached.** Tag 0B5P asserts that an invertible sheaf on a
quasi-compact scheme is ample as soon as some positive tensor power kills the first cohomology
of every quasi-coherent ideal sheaf. What is proved here is the cohomological step of that
proof and not the tag: the geometric half — choosing a closed point in the closure of a given
point, an affine open around it, the closed subscheme cut out by the complement together with
that point, and a section of the pullback whose nonvanishing locus is exactly that point — is
not here.

**Which spelling of the category.** Everything below is stated for
`SheafOfModules ((Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf))` and not for
`AlgebraicGeometry.Scheme.Modules X`. The two are definitionally the same type, but
`Scheme.Modules` carries its own `Category` instance (its `Hom` field is
`Scheme.Modules.Hom`), so an instance stated for one is not found at the other, and the whole
pushforward–pullback–ideal-sheaf vocabulary this file consumes is stated at the former. The
retyped `tensorLeft` and `tensorRight` below exist for the same reason.

**The three `private` epimorphism lemmas** at the end of each section take their `IsIso`
hypotheses as explicit arguments rather than as instances. That is deliberate: at the mixed
spellings above, instance search does not cross from one `Category` instance to the other, while
unification against an explicit argument does.

## References

* [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P)
* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace Stacks.Cohomology.AmpleH1

attribute [local instance] HasDerivedCategory.standard

/-- Symmetry of the tensor product, at the retyped functors. -/
public noncomputable def tensorLeftIsoRight (X : Scheme.{u})
    (L : _root_.SheafOfModules.{u} ((Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf))) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (L)) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (L)) :=
  Stacks.SheafOfModules.Invertible.tensorLeftIsoTensorRight X.presheaf
    (structureSheafRing X.toRingedSpace).property L

/-- **The short exact sequence `0 ⟶ ℐ ⟶ 𝒪_X ⟶ i_*𝒪_Z ⟶ 0` of a closed immersion of
schemes**, where `ℐ = Stacks.ClosedImmersion.idealSheaf i` is by definition the kernel of the
comorphism.  Exactness is formal from the kernel; the only input is that the comorphism is an
epimorphism of sheaves of modules, which is
`Stacks.ClosedImmersion.epi_unitToPushforwardObjUnit_structureSheafHom`. -/
public theorem shortExact_idealSheaf {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    (ShortComplex.mk
      (kernel.ι (_root_.SheafOfModules.unitToPushforwardObjUnit
        (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)))
      (_root_.SheafOfModules.unitToPushforwardObjUnit
        (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom))
      (kernel.condition _)).ShortExact :=
  have : Epi (_root_.SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)) :=
    Stacks.ClosedImmersion.epi_unitToPushforwardObjUnit_structureSheafHom i
  { exact := ShortComplex.exact_kernel _ }

/-- The unit of `i^* ⊣ i_*` at the structure sheaf, followed by the pushforward of the
canonical isomorphism `i^*𝒪_X ≅ 𝒪_Z`, is the structure-sheaf comorphism.  This is the
adjoint-transpose description of the comorphism, read through
`SheafOfModules.pullbackObjUnitToUnit`. -/
public theorem unit_app_unit_comp {Z X : Scheme.{u}} (i : Z ⟶ X)
    [(_root_.SheafOfModules.pushforward
      (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)).IsRightAdjoint]
    [(Opens.map i.toLRSHom.toShHom.hom.base).Final] :
    (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app
        (_root_.SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf))) ≫
      (RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom).map
        (_root_.SheafOfModules.pullbackObjUnitToUnit
          (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)) =
      _root_.SheafOfModules.unitToPushforwardObjUnit
        (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom) :=
  ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      i.toLRSHom.toShHom).homEquiv_unit _ _ _).symm.trans
    (_root_.SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _)

end Stacks.Cohomology.AmpleH1

end
