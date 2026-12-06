# Finite free modules surjecting onto finite modules

Module `StacksFrontier.Algebra.MittagLeffler.TensorProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R : Type u` with `Small.{v} R` and a finitely generated module `P : Type v`, `Stacks.MittagLeffler.TensorProductStable.exists_finite_free_surjective` produces a module `F : Type v` with a basis indexed by `Fin n` for some `n`, and a surjective linear map `F → P`.

The proof starts with the surjection from `Fin n → R` supplied by finite generation. It transports the domain and its standard basis along the linear equivalence with a `Shrink` copy in `Type v`. Finite presentation is not required.

The module comments discuss stability of the Mittag-Leffler condition under tensor products, but this file provides only the finite free surjection used in that argument.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/TensorProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
