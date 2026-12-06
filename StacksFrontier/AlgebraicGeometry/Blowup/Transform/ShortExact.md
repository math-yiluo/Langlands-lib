# Short exact sequences of strict transforms

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.ShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` and let a short complex of quasi-coherent modules on `X` be short exact after every base change along a morphism to `S`. Then `strictTransformSheaf_shortExact` (Tag 080W) gives a short exact sequence of strict transforms along the blowup of `S` in any quasi-coherent ideal. The two maps commute with the quotient projections from the pullbacks of the original modules. Exactness after arbitrary base change is a hypothesis; the result does not claim that strict transform preserves every short exact sequence.

The maps on the strict transforms are induced by the cokernel property, since maps of sheaves send sections supported on the exceptional inverse image to sections supported there. The main point is surjectivity from the supported sections of the middle module to those of the last module. On suitable affine opens the exceptional support is the zero locus of one section, and `mem_supportedSectionsSubmodule_iff_exists_pow_smul_eq_zero` identifies supported sections with sections killed by some power. A section in the last module killed by such a power admits a lift killed by that power: exactness after base change to the closed subscheme cut out by that power supplies the correction to an arbitrary lift.

This establishes epimorphy on the supported subsheaves by checking on a basis. Together with short exactness of the original sequence after pullback to the blowup, it yields exactness and injectivity of the first map of quotients; the final map is epi by its compatibility with the quotient and the original epimorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080W](https://stacks.math.columbia.edu/tag/080W) | `strictTransformSheaf_shortExact` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/ShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
