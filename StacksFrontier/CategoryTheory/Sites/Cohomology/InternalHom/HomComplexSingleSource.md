# Internal Hom with a source concentrated in one degree

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplexSingleSource`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file works on a ringed site X with all three universes equal (`RingedSite.{u, u, u}`) and modules in universe u. `homComponent` reads off the (k, k + n) component of a degree-n section of SheafHom(E, F); `homComponent_isIso` and `homComponentIso` identify degree n of SheafHom(E, F) with SheafHom(Eᵏ, F^{k+n}) when Eᵖ = 0 for p ≠ k. The Hom cochain product has only one possibly nonzero factor, as checked after taking sections on each slice. `isZero_internalHomSheaf` records vanishing when the target module is zero.

For sheaves A, B placed in degree zero (`sgl`), `single_homComplex_d` gives zero differential and `sheafHomComplexSingleIso` identifies their Hom complex with the internal Hom sheaf SheafHom(A, B) in degree zero. The module calculation in degree zero and the zero comparisons in other degrees assemble to the chain isomorphism.

For a given derived internal Hom D (under sheafification assumptions on the site and its slices and `HasDerivedCategory`), `derivedSheafHomSingleIsoOfIsInvertible` gives the same model in the derived category if A is invertible: RSheafHom(A[0], B[0]) ≅ SheafHom(A, B)[0]. It uses that the strictly perfect comparison is an isomorphism for the invertible degree-zero source, followed by the ordinary single-complex isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexSingleSource.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
