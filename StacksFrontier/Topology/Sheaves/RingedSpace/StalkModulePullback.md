# The stalk of a pullback of sheaves of modules

Module `StacksFrontier.Topology.Sheaves.RingedSpace.StalkModulePullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces in `RingedSpace.{u, u}`, x a point of X and f^* = `modulePullback f` the pullback of sheaves of modules, the left adjoint of f_* = `modulePushforward f`. The file identifies the stalk at x of f^*A with 𝒪_{X,x} ⊗_{𝒪_{Y,f(x)}} A_{f(x)}, naturally in the sheaf of 𝒪_Y-modules A. Stalk rings are the `RingCat`-valued stalks of `structureSheafRing`, over which `SheafOfModules` is stated.

## Main definitions and results

- `Stacks.RingedSpace.stalkRingMap f x` is the germ map 𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}: the stalk at f(x) of f^♯ followed by the map from the stalk of a pushforward. `stalkRingMap_germ` is the germ square.
- `stalk_mul_comm` and `stalkCommRing`: the `RingCat`-valued stalk of a presheaf of commutative rings is commutative; `structureStalkCommRing` applies this to a ringed space. These are not instances and are introduced locally where needed.
- `pushforwardSkyscraperObjIso` and `pushforwardSkyscraperIso`: f_* of the skyscraper sheaf at x with value an 𝒪_{X,x}-module N is the skyscraper at f(x) with value N regarded as an 𝒪_{Y,f(x)}-module through `stalkRingMap`, naturally in N. The underlying presheaves of abelian groups are the same, and the isomorphism is the identity on them.
- `stalkBaseChange f x` is the functor N ↦ 𝒪_{X,x} ⊗_{𝒪_{Y,f(x)}} N (Mathlib's `ModuleCat.extendScalars` along `stalkRingMap f x`); `stalkBaseChange_additive` makes it additive.
- `stalkPullbackAdjunction`: f^* followed by the stalk at x is left adjoint to the skyscraper at x followed by f_*. `stalkBaseChangeAdjunction`: the stalk at f(x) followed by base change is left adjoint to restriction of scalars followed by the skyscraper at f(x).
- `stalkModulePullbackFunctorIso`: the isomorphism of functors f^* ⋙ (−)_x ≅ (−)_{f(x)} ⋙ `stalkBaseChange f x`, obtained from `pushforwardSkyscraperIso` by passing to left adjoints (`conjugateIsoEquiv`).
- `stalkModulePullbackComplexIso`: the same isomorphism applied degreewise to complexes of any shape.

## Watch for

The module docstring cites Tags 0098 and 0096 and lists the value of the isomorphism at a single sheaf as a separate declaration, which is not in the file; it is the component of `stalkModulePullbackFunctorIso`. The single universe is forced by the construction of `modulePullback`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VI 2.3.1 | `stalkModulePullbackFunctorIso` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/RingedSpace/StalkModulePullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.RingedSpace.stalkModulePullbackIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
