# Symmetric universality and the generator in degree zero

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a site, M a sheaf of R-modules, and A a sheaf of `ℤ`-graded R-algebras. In `SheafOfModules.GradedAlgebra`, `PairwiseCommutes` requires that for each site object the images of any two sections of M under `ι : M ⟶ A.piece 1` commute under multiplication in degree two. `IsSymmetricAlgebra` requires `(A, ι)` to satisfy this property and to be universal for it with respect to unital graded maps (`IsUniversal` of `ExteriorAlgebraPullback`). `IsSymmetricAlgebra.pieceIso` gives the degree-n module isomorphism for any integer n between two pairs over the same M satisfying the universal property, by applying `IsUniversal.pieceIso` to their universal maps. This assumes symmetric algebras, rather than constructing one.

For A with its pieces in the ring universe, if `e : A.piece 0 ≅ SheafOfModules.unit R` is an isomorphism of module sheaves sending the unit to 1 on every object, `eq_smul_one_of_isoUnit` says `r • 1_A = x` whenever `e(x) = r` for a local section x of `A₀`. Both sides have the same image under e by linearity and the unit equation, and e is injective on sections. Taking `r = e(x)` proves `exists_smul_one_of_isoUnit`.

The module docstring also announces homomorphisms of graded algebras and their category, the assembly of isomorphisms from degreewise ones, the tensor-algebra universal property and the transport of universality along degreewise isomorphisms; none of these is in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VI 2.2 | `IsSymmetricAlgebra` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 53 declarations of the source file 7 are kept. The 46 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
