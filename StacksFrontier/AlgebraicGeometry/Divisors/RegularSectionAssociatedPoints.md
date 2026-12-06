# Associated primes and stalks of invertible modules

Module `StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionAssociatedPoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Associated primes are invariant under linear equivalence: `isAssociatedPrimeStacks_of_linearEquiv` transports an element witnessing an associated prime, since its annihilator is unchanged.

For a scheme X, `structureModule` is the structure sheaf as a module over itself, with a quasi-coherence instance. Its stalk at x is explicitly identified with the local ring: `unitStalkLinearEquiv`, built from the bijectivity statement `bijective_smul_unitStalkGerm`, sends r to r times `unitStalkGerm`, the germ of 1. For an invertible module L, `nonempty_stalk_linearEquiv_of_isInvertible` gives existence of an equivalence of its stalk with the local ring, using the local triviality of L. No canonical choice for L is asserted.

These results supply stalk comparisons; the module docstring's criterion for regularity of a section in terms of associated points is not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionAssociatedPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 8 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Divisors.injective_mapFun_iff_notMem_maximalSmul`, `Stacks.Divisors.injective_smul_iff_notMem_maximalIdeal_smul_top`, `Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul`, `Stacks.Divisors.mapFun_smulHom_unitStalkGerm`, `Stacks.Divisors.mapFun_smulHom_unitStalkLinearEquiv`, `Stacks.Divisors.schemeAssociatedPoints_eq`, `Stacks.Divisors.smulHom`, `Stacks.Divisors.smulHom_app_one`, `Stacks.Divisors.unitSectionTop`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
