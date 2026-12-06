# Affine vanishing for bounded-below complexes

Module `StacksFrontier.AlgebraicGeometry.AffineVanishingBoundedBelow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Spec A` with `X` affine and `A` a commutative ring. For a quasi-coherent module `F` on `X`, `isZero_rightDerived_globalSectionsOver_of_isQuasicoherent` shows that the positive right derived functors of `A`-linear global sections vanish at `F`. The proof applies the affine cohomology vanishing of Tag 01XB on the whole space, then uses exactness of the forgetful functor to abelian groups to commute it with right derived functors and detect zero. Since global sections is left exact, `rightAcyclic_globalSectionsOver_of_isQuasicoherent` concludes right acyclicity.

For a bounded-below integer-indexed cochain complex of quasi-coherent modules, `isIso_globalSectionsComplexComparison_of_plus_of_isQuasicoherent` proves that the canonical comparison from the complex of termwise global sections to derived global sections is invertible in `D(A)`. It applies Leray's acyclicity lemma to the termwise result. The boundedness condition is on the terms, and each term must be quasi-coherent; the theorem does not merely assume quasi-coherent cohomology. The module docstring also lists the case of the complexes M̃^• on Spec R and an equality of the two global-section functors; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineVanishingBoundedBelow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.globalSectionsOver_comp_forget₂`, `AlgebraicGeometry.isIso_globalSectionsComplexComparison_tilde_of_plus`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
