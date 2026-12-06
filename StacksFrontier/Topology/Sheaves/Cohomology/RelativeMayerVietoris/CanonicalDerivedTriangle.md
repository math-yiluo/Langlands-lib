# The canonical relative Mayer–Vietoris triangle

Module `StacksFrontier.Topology.Sheaves.Cohomology.RelativeMayerVietoris.CanonicalDerivedTriangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X and Y be ringed spaces (one universe throughout; D(−) is the unbounded derived category of modules). For every additive functor F from 𝒪_X-modules to 𝒪_Y-modules, the instance `homotopyToDerived_hasRightDerivedFunctor` gives F a right derived functor on the unbounded derived category, since every complex is quasi-isomorphic to a K-injective one. `canonicalRightDerived F` : D(𝒪_X) → D(𝒪_Y) is the total right derived functor, `canonicalRightDerivedUnit F` its comparison map, and the instance `canonicalRightDerived_isRightDerivedFunctor` records that the pair is a right derived functor.

Let f : X → Y be a morphism and iU : U → X, iV : V → X, iW : W → X open immersions whose ranges satisfy range(iU) ∪ range(iV) = X and range(iW) = range(iU) ∩ range(iV). For an object E of D(𝒪_X), `canonicalPushforwardTriangle` is the triangle

Rf_*E → R(iU ≫ f)_*(iU^*E) ⊞ R(iV ≫ f)_*(iV^*E) → R(iW ≫ f)_*(iW^*E) → Rf_*E[1]

built from these canonical derived functors (applied to f_* and to i^* ⋙ (i ≫ f)_* for each i) and the canonical relative Mayer–Vietoris sequence of Tag 01EC. Here R(i ≫ f)_*(i^*E) stands for the canonical derived functor of the composite i^* ⋙ (i ≫ f)_* at E. `canonicalPushforwardTriangle_distinguished` (Tag 08HZ) shows that it is distinguished for every E, as a special case of the triangle for arbitrary derived functors and an arbitrary Mayer–Vietoris sequence; `canonicalPushforwardTriangle_obj₁`, `canonicalPushforwardTriangle_obj₂` and `canonicalPushforwardTriangle_obj₃` record its vertices. The triangle involves no choices, so two such triangles can be compared.

The module docstring also lists the functoriality of the triangle in E and a comparison of the first components of morphisms of such triangles; the file holds neither.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08HZ](https://stacks.math.columbia.edu/tag/08HZ) | `canonicalPushforwardTriangle_distinguished` | the triangle with no choices: the canonical derived functors of `canonicalRightDerived` and the canonical sequence of Tag 01EC, which is the form in which two such triangles can be compared |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/CanonicalDerivedTriangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.RelativeMayerVietoris.canonicalPushforwardTriangleMap`, `Stacks.Cohomology.RelativeMayerVietoris.isIso_hom₁_of_canonicalTriangleHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
