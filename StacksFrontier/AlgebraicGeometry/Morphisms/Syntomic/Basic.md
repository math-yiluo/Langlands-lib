# Open-cover criteria for syntomic morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Syntomicity can be checked on section rings of compatible affine opens or on restrictions over open covers.

`AlgebraicGeometry.syntomic_tfae` gives four equivalent conditions for `f : X ⟶ S`.

- The morphism satisfies `Syntomic f`.
- Every affine pair U in X and V in S with U contained in the inverse image of V gives a syntomic section algebra Γ(X, U) over Γ(S, V).
- Some open cover of S and open covers of the inverse images have syntomic restricted morphisms.
- Some affine cover of S and affine covers of the inverse images have syntomic section maps.

The proof uses the affine-local ring-map characterization and Zariski locality to pass between section maps, restrictions, and the whole morphism. The module docstring also announces that syntomicity is preserved by restriction to compatible opens; the file does not hold that result.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01UD](https://stacks.math.columbia.edu/tag/01UD) | `syntomic_tfae` | syntomic characterization |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.syntomic_resLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
