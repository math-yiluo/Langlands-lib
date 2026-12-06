# Quasi-isomorphisms

Module `StacksCore.Algebra.Homology.QuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `K` and `L` be homological complexes of the same arbitrary shape in a category with zero morphisms. If both have homology in every degree, `quasiIso_iff_isIso_homologyMap` says that `f : K ⟶ L` is a quasi-isomorphism exactly when every `homologyMap f i` is an isomorphism. The proof unfolds Mathlib's degreewise criterion for `QuasiIso` and applies the homology-map criterion in each degree.

The module docstring places Tags 010Z and 0115 on Mathlib's `QuasiIso` and mentions Tags 0110 and 0116; the file carries none of these attributes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [010Z](https://stacks.math.columbia.edu/tag/010Z) | `quasiIso_iff_isIso_homologyMap` | (1), identified with the Stacks wording |
| [0115](https://stacks.math.columbia.edu/tag/0115) | `quasiIso_iff_isIso_homologyMap` | (1), identified with the Stacks wording |
| [010Z](https://stacks.math.columbia.edu/tag/010Z) | `QuasiIso` | (1), the definition |
| [0115](https://stacks.math.columbia.edu/tag/0115) | `QuasiIso` | (1), the definition; `QuasiIso` is stated for an arbitrary `ComplexShape`, so the chain- and cochain-complex tags are the same declaration. |
| [0110](https://stacks.math.columbia.edu/tag/0110) | `HomotopyEquiv.quasiIso_hom` | part 2 |
| [0116](https://stacks.math.columbia.edu/tag/0116) | `HomotopyEquiv.quasiIso_hom` | part 2 |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 3.1.7 | `quasiIso_iff_isIso_homologyMap` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/Algebra/Homology/QuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
