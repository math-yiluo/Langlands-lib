# The derived sheafification–sections counit on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.DerivedTildeCounit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `derivedTildeGlobalSectionsAdjunction_counit_isIso` proves that the counit of the derived adjunction `derivedTildeGlobalSectionsAdjunction`, from the derived sheafification of RΓ(E) to E, is invertible for every object E of the unbounded derived category of 𝒪_{Spec R}-modules with quasi-coherent cohomology. The derived category of 𝒪_{Spec R}-modules is taken at the standard model `HasDerivedCategory.standard`, that of R-modules at any model.

The proof tests the counit in each cohomological degree i, using naturality of the counit along τ_{≤ i}E → E and τ_{≤ i}E → τ_{≥ i}τ_{≤ i}E. Both maps are invertible on degree-i cohomology, and so are their derived global sections: for the second this uses vanishing of the higher cohomology of quasi-coherent modules on Spec R. As derived sheafification commutes with cohomology, the question reduces to the piece τ_{≥ i}τ_{≤ i}E, a quasi-coherent module in one degree. There the derived counit is compared with the degreewise associated-sheaf–global-sections counit, invertible on quasi-coherent terms, and with the comparison from termwise to derived global sections, invertible for bounded below complexes of quasi-coherent modules. Invertibility is proved only at objects with quasi-coherent cohomology, not on all of D(𝒪_{Spec R}).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06Z0](https://stacks.math.columbia.edu/tag/06Z0) | `derivedTildeGlobalSectionsAdjunction_counit_isIso` | canonical counit isomorphism |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedTildeCounit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
