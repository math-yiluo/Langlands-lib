# Degree-zero cohomology over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.AsymptoticRiemannRoch`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k, `f : X → Spec k` and an `𝒪_X`-module F, `globalSectionsOverField` equips `Γ(X, F)` with its k-module structure by restriction of scalars through the structure map. The isomorphism `cohomologyOverFieldZeroIso` identifies `H⁰(X, F)` with this module, by applying restriction of scalars to the zeroth right-derived comparison for global sections. The theorem `finrank_globalSectionsOverField` gives equality of k-finranks. No properness or ampleness is needed for the comparison. The module docstring announces asymptotic Riemann–Roch (Tag 0BJ8) and the positivity of its leading coefficient, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.2.5 | `globalSectionsOverField` | field base |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/AsymptoticRiemannRoch.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 3 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
