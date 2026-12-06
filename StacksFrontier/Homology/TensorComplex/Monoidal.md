# Symmetric tensor on complexes and exact tensor on homotopy categories

Module `StacksFrontier.Homology.TensorComplex.Monoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring; the tensor product of cochain complexes of R-modules is Mathlib's, the total complex of the degreewise tensor-product double complex.

- `TotalTensorComplex.cochainComplex_symmetricMonoidalCategory`: cochain complexes of R-modules carry a symmetric monoidal structure whose braiding, on the summand of bidegree (p, q), is the symmetry of tensor products times the Koszul sign (−1)^(pq). It is assembled from the imported Koszul braiding and its coherence identities.
- `TotalTensorComplex.tensorHomotopyEquiv`: the tensor product of two homotopy equivalences is a homotopy equivalence, with homotopies obtained in each variable from `HomologicalComplex.mapBifunctorMapHomotopy₁` and `₂`.
- `TotalTensorComplex.tleft_isTriangulated` and `TotalTensorComplex.tright_isTriangulated`: for a preadditive monoidal category with zero object, binary biproducts, tensor additive in each variable and all total tensor complexes, tensoring with a fixed complex G on the left, resp. right, admits a `CommShift ℤ` datum making it a triangulated functor on the homotopy category. They restate `main_left` and `main_right` of an imported file.

The module docstring also announces the descent of tensoring to the homotopy category with its symmetric monoidal structure and an upper bound on the degrees of a tensor product; these results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FNI](https://stacks.math.columbia.edu/tag/0FNI) | `cochainComplex_symmetricMonoidalCategory` |  |
| [0GWR](https://stacks.math.columbia.edu/tag/0GWR) | `cochainComplex_symmetricMonoidalCategory` |  |
| [064J](https://stacks.math.columbia.edu/tag/064J) | `tleft_isTriangulated` |  |
| [064J](https://stacks.math.columbia.edu/tag/064J) | `tright_isTriangulated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TensorComplex/Monoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `TotalTensorComplex.homotopyCategory_symmetricMonoidalCategory`, `TotalTensorComplex.tensorTotal_preserves_homotopy_and_descends`, `TotalTensorComplex.tensor_isStrictlyLE`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
