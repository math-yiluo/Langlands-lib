# The terms and differential of a Čech complex

Module `StacksFrontier.CategoryTheory.Sites.CechComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family `U : ι → C` of objects in a category with finite products and a presheaf `P` with values in a preadditive category with products, the file describes Mathlib's Čech complex `cechComplexFunctor U` degreewise. For a tuple `x : Fin m → ι`, `inter U x` is the product of the `U (x a)`, with projections `interπ`, lifts `interLift` and reindexing maps `interMap`. The degree-n Čech term is the product of the values `P.obj (op (inter U x))` over (n + 1)-tuples `x` (`isLimitFan`, with projections `π`; `lift`, `lift_comp_π` and `hom_ext` give its universal property). The `i`-th coface `face U P n i` restricts along the reindexing that deletes the `i`-th index, and the cosimplicial cofaces are these maps (`δ_comp_π`, `δ_eq_face`). Using `alternatingCofaceMapComplex_obj_d`, the alternating-sum formula for the alternating coface map complex of a cosimplicial object, the differential is the alternating sum of the faces (`d_eq`, componentwise `d_comp_π`); in degree 0 it is the difference of the two restrictions to a pairwise product (`d_zero_comp_π`).

In a complete lattice, for instance the open sets of a space, `inter V x` is the infimum of the `V (x a)` (`inter_eq_iInf`, with the cases `inter_eq_single` and `inter_eq_inf`).

The terms are plain products in `C`, not fibre products over a base, so this is the Čech complex of a family covering the terminal object. The module docstring also announces an augmentation by the sections over a terminal object, an identification of degree-0 homology and the statement that the terminal object of the lattice is its top element; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 5.5.3 | `alternatingCofaceMapComplex_obj_d` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/CechComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 23 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
