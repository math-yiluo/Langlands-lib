# Dimensions from residue transcendence degrees

Module `StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an irreducible scheme X locally of finite type over a field k and generic point x, `AlgebraicGeometry.topologicalKrullDim_eq_trdeg_residueField` identifies `dim X` with `trdeg_k κ(x)`, in the extended dimension type. The proof combines the equality of `dim X` with the dimension of X at x and the local dimension formula at x, in which the stalk term vanishes: a generic point of an irreducible space is a generic point of an irreducible component (`mem_genericPoints_of_isGenericPoint_univ`, for any topological space), and at such a point the local ring has dimension zero (`ringKrullDim_stalk_eq_zero_of_mem_genericPoints`), because its spectrum has just one point (`topologicalKrullDim_eq_zero_of_subsingleton`).

For any point of a scheme locally of finite type over k, the dimension of its closure is the same residue transcendence degree (`topologicalKrullDim_closure_singleton_eq_trdeg`). Give the closure its reduced induced scheme structure and apply the irreducible case, using preservation of the residue field under that closed immersion. For an irreducible closed subset of any topological space, `height_le_topologicalKrullDim` bounds its order height by its dimension, by restricting chains to the subset.

The hypotheses are that X is irreducible, f is locally of finite type and x is the generic point of X; the residue field is a k-algebra through f. The module docstring also announces the dimension of a general locally algebraic scheme as a supremum over the generic points of its irreducible components; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A21](https://stacks.math.columbia.edu/tag/0A21) | `topologicalKrullDim_eq_trdeg_residueField` | irreducible_dimension_trdeg |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.4.3 | `ringKrullDim_stalk_eq_zero_of_mem_genericPoints` | partial |
| EGA | IV 4.1.1 | `topologicalKrullDim_eq_trdeg_residueField` | special case |
| EGA | IV 5.2.1 | `topologicalKrullDim_eq_trdeg_residueField` |  |
| EGA | IV 4.1.1 | `topologicalKrullDim_closure_singleton_eq_trdeg` | special case |
| EGA | IV 5.2.1 | `topologicalKrullDim_closure_singleton_eq_trdeg` | more general |
| EGA | IV 5.2.2 | `topologicalKrullDim_closure_singleton_eq_trdeg` | irreducible case |
| SGA | 3 VIB 1.5 | `topologicalKrullDim_closure_singleton_eq_trdeg` | more general |
| SGA | 4 XIV 2.3 | `topologicalKrullDim_closure_singleton_eq_trdeg` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/Trdeg.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 7 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_mem_irreducibleComponents_height_le`, `AlgebraicGeometry.topologicalKrullDim_eq_iSup_genericPoints`, `AlgebraicGeometry.topologicalKrullDim_eq_iSup_irreducibleComponents`, `AlgebraicGeometry.topologicalKrullDim_eq_iSup_trdeg_residueField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
