# Koszul detection of power-torsion cohomology

Module `StacksFrontier.AlgebraicGeometry.Duality.KoszulOrthogonality.AffineDetection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring A and a finite sequence f in A, `Stacks.Koszul.Truncation.derivedKoszul` takes the Koszul complex as an object K(f) of D(A), in nonpositive cohomological degrees. `Stacks.Koszul.Truncation.exists_derivedKoszul_snoc_triangle` gives the distinguished triangle with first map a • 𝟙 : K(f) ⟶ K(f) and cone K(f, a). Hence `Stacks.Koszul.Truncation.eq_zero_of_smul_eq_zero_of_forall_hom_derivedKoszul_snoc_eq_zero` shows that a map K(f)⟦n⟧ ⟶ N killed by a vanishes when all maps out of K(f, a)⟦n⟧ vanish. These three hold at any model `HasDerivedCategory.{w}` of D(A).

Now let D(A) be the locally small model `ModuleCat.hasDerivedCategory`, a local instance of the file, and assume every cohomology element of N is killed by a power of each f_i. `Stacks.Koszul.Truncation.forall_hom_single_shift_eq_zero_of_forall_hom_derivedKoszul_eq_zero` inducts on the sequence to show that vanishing of all maps K(f)⟦n⟧ ⟶ N forces the same for A[0]⟦n⟧ ⟶ N. The triangle propagates vanishing along powers of the appended element, using torsion on the cohomology of N. `Stacks.Koszul.Truncation.isZero_homology_of_forall_hom_derivedKoszul_eq_zero` gives `H^q(N) = 0` from the vanishing at shift −q. The torsion condition is elementwise; no common exponent is assumed. The module docstring also lists the form with all shifts at once, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/AffineDetection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Koszul.Truncation.isZero_of_forall_hom_derivedKoszul_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
