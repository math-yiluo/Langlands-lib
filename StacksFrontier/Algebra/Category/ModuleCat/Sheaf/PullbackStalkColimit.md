# The stalk of the pullback of a module on a scheme

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `f : X ⟶ Y`, a point `x` of `X` and an `𝒪_Y`-module `N`, the file proves the stalk formula `(f^*N)_x ≅ 𝒪_{X,x} ⊗_{𝒪_{Y,f x}} N_{f x}` for Mathlib's `Scheme.Modules.pullback`, naturally in `N`, by building the skyscraper module, right adjoint to the stalk functor, and comparing right adjoints.

## Main definitions and results

All names are in `Stacks.ModuleSkyscraper`.

- `skyAb x A`: the skyscraper presheaf of abelian groups `U ↦ (PLift (x ∈ U) → A)`, that is `A` on opens containing `x` and `0` elsewhere; `skyAb_isSheaf` shows it is a sheaf.
- `skyPresheaf A`, for a module `A` over the stalk `R.stalk x` of a presheaf of commutative rings `R`: the same presheaf as a presheaf of `R`-modules, a section of `R` acting through its germ at `x`. `skyModules X x A` is the resulting `𝒪_X`-module on a scheme; `skyPresheafFunctor` and `skyModulesFunctor` are the functors.
- `stalkObj`, `presheafStalkFunctor`, `modulesStalkFunctor`: the stalk at `x` as a module over `R.stalk x`, and the stalk functors.
- `homEquivSky`: linear maps `M_x ⟶ A` correspond to morphisms `M ⟶ sky_x A`. For scheme modules, `modulesStalkSkyAdjunction` makes the stalk functor left adjoint to the skyscraper functor.
- `pushSkyObjIso`, `pushSkyIso`: `f_*(sky_x A) ≅ sky_{f x} A`, with `A` restricted to `𝒪_{Y,f x}` along the stalk map of `f`, naturally in `A`.
- `pullbackStalkIso`: the natural isomorphism `stalk_{f x} ⋙ extendScalars (f.stalkMap x) ≅ pullback f ⋙ stalk_x` of functors from `𝒪_Y`-modules to modules over `𝒪_{X,x}`; `pullbackStalkObjIso` and `pullbackStalkLinearEquiv` give it for one `N`, as an isomorphism and as a linear equivalence.

## Proof

Both composites `pullback f ⋙ stalk_x` and `stalk_{f x} ⋙ extendScalars` are left adjoints, with right adjoints `sky_x ⋙ pushforward f` and `restrictScalars ⋙ sky_{f x}`. `pushSkyIso` identifies these (a reindexing of sections, resting on `Scheme.Hom.germ_stalkMap_apply`), and conjugation of adjoints (`conjugateIsoEquiv`) gives the result. Despite the file's name, no filtered colimits or colimit interchange are used.

## Watch for

- The presheaf-level names (`skyAb`, `skyPresheaf`, `homEquivSky` and others) are thin wrappers around declarations of `StacksFrontier.Topology.Sheaves.Skyscraper.Modules`; the scheme-level material is the file's own.
- Stalks are modules over the `CommRingCat`-valued stalk `R.stalk x`; `stalkObj` and `modulesStalkFunctor` duplicate notions of `StacksFrontier.Topology.Sheaves.Modules.Colimits`, which uses the `RingCat`-valued stalk.
- The formula is proved for schemes and Mathlib's pullback only, not for an arbitrary morphism of ringed spaces.
- A single universe `u` carries the space, the rings and the module sections.
- The presheaf-level stalk-skyscraper adjunction announced in the module docstring is not in the file; only its hom bijection `homEquivSky` is.

## References

Tag 0095 is cited for the hand-built model of the pullback that another file treats; see the note in the table below.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0098](https://stacks.math.columbia.edu/tag/0098) | `pullbackStalkIso` | the stalk of Mathlib's `Scheme.Modules.pullback` at `x`, naturally in the module; the companion carrier `PullbackStalkTensor.stalkPullbackTensorIso` instead computes the stalk of the hand-built Tag 0095 (2) model over an arbitrary morphism of ringed spaces |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackStalkColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 31 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.ModuleSkyscraper.germ_smul'`, `Stacks.ModuleSkyscraper.isRightAdjoint_skyModulesFunctor`, `Stacks.ModuleSkyscraper.skyModule`, `Stacks.ModuleSkyscraper.skyModule_smul_apply`, `Stacks.ModuleSkyscraper.stalkSkyAdjunction`, `Stacks.ModuleSkyscraper.toSky`, `Stacks.ModuleSkyscraper.toSky_app_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
