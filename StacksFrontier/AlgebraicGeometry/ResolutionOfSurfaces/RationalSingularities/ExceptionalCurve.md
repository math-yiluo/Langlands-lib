# The exceptional curve over the residue field

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalCurve`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion `p : Z ⟶ S`, `ker_le_ker_exceptionalDivisorι` gives the ideal containment that factors the exceptional divisor `E` of the blowup of `S` along `p` through `Z`. `exceptionalDivisorToCentre` is the factorization, and `exceptionalDivisorToCentre_comp` identifies its composite with `p` as the map `E ⟶ S`.

For a local ring `A`, the kernel of the residue point `Spec κ ⟶ Spec A` is the ideal sheaf of the maximal ideal (`ker_residuePoint_eq_ofIdealTop_map`), supported on the closed point (`supportSet_ker_residuePoint`), and nonzero when `dim A = 2` (`ker_residuePoint_ne_bot`). `isProper_exceptionalDivisorToCentre_residuePoint`: for `A` Noetherian, `E` is proper over `κ`, because its composite with the closed immersion is proper. `topologicalKrullDim_exceptionalDivisor_residuePoint`: for a two-dimensional Noetherian local domain, `E` has dimension one. The upper bound uses that the blowup has dimension at most two (the dimension formula, the blowup being birational) and the dimension drop at the effective Cartier divisor `E`. For the lower bound, a point of `E` over the closed point has a local ring of dimension at least two in the blowup (a chain of specializations from the closedness of the blowup map), whereas the generic point of its irreducible component of `E` has a one-dimensional local ring, so the two points are distinct. The module docstring also announces Cohen–Macaulayness of `E`, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B63](https://stacks.math.columbia.edu/tag/0B63) | `isProper_exceptionalDivisorToCentre_residuePoint` | clause (1): the exceptional curve is proper over the residue field |
| [0B63](https://stacks.math.columbia.edu/tag/0B63) | `topologicalKrullDim_exceptionalDivisor_residuePoint` | clause (1): the exceptional curve has dimension one |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalCurve.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 13 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isCohenMacaulay_exceptionalDivisor_residuePoint`, `AlgebraicGeometry.sheafHasPropertySk_one_of_hasPropertySk_one`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
