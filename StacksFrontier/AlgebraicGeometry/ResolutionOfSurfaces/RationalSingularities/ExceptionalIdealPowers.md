# Global sections and products of exceptional ideal sheaves

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalIdealPowers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The ideal `idealSheafGlobalSections` is the image of the sections of the ideal sheaf in Γ(X, 𝒪_X). For a closed immersion `idealSheafGlobalSections_ker` identifies it with the restriction kernel. If I has global generators, `idealSheafOfModulesPowGeneratingSections` gives generators for Iⁿ by products, including the unit in degree zero. For an effective Cartier ideal I with a chosen global generating family and K the kernel of its free sheaf evaluation, `kernelTensorIdealPowGeneratingSections` generates K ⊗ Iⁿ⁺¹ by tensoring generators of K ⊗ I with those of Iⁿ.

On quasi-compact X, for J an effective Cartier ideal, `idealSheafGlobalSections_mul` gives Γ(IJ) = Γ(I)Γ(J) as ideals, assuming a chosen global generating family for I with kernel K and `H¹(X,K ⊗ J) = 0`. Tensoring by J is exact, identifies I ⊗ J with IJ, and the long exact sequence lifts sections to the tensor of the free presentation. Quasi-compactness makes each lift a finite sum of products.

In a rational singularity situation, `isIso_globalFunctions` uses Stein factorization, properness, normality of the base, and the isomorphism on the generic fibre to identify Γ(X, 𝒪_X) with A. The theorem `idealSheafGlobalSections_exceptionalIdeal` identifies the global ideal of the closed fiber with the image of the maximal ideal of A. It does not identify the global ideals of all its higher powers.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalIdealPowers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
