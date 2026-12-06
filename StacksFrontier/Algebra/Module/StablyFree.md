# Coordinatewise reduction of free modules

Module `StacksFrontier.Algebra.Module.StablyFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal I in a commutative ring R, `quotientPiMap` reduces tuples coordinatewise from R to R ⧸ I, as an R-linear map. `quotientPiMap_surjective` lifts each coordinate separately. If the index type is finite, `ideal_smul_top_pi` identifies I times the free tuple module with the tuples whose entries lie in I: projection gives one inclusion, and the finite sum of the coordinate vectors with coefficients in I gives the other. The finite-index hypothesis is used for the latter inclusion.

The module docstring announces stable isomorphism, its comparison with Mathlib's `Module.IsStablyFree`, stable freeness in products and short exact sequences, and the lifting of stably free modules along an ideal in the Jacobson radical; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/StablyFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 3 are kept. The 8 left out are not needed by the results for which the extract is made: `Module.IsStablyFree.of_prod_left`, `Module.IsStablyFree.prod`, `Module.IsStablyIso`, `Module.exists_isStablyFree_lift`, `Module.isStablyFree_iff_exists_isStablyIso`, `Module.isStablyFree_of_prod_equiv`, `Module.isStablyFree_two_out_of_three`, `Module.isUnit_of_reduction_eq_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
