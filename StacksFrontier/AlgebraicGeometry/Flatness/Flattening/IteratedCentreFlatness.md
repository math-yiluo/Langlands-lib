# From successive flattening blowups to one centre

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.IteratedCentreFlatness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a quasi-coherent module on X, with f : X → S. Suppose the strict transform of F after blowing up a centre I of S and then a centre J on that blowup is flat over the two-step blowup. If their composite is identified over the base with a blowup in K, and K has support equal to the union of the first centre and the image of the second, `isFlatOver_strictTransformSheaf_of_iterated` transfers flatness to the strict transform for K. It uses the identification of the iterated strict transform with the strict transform for K (Stacks Tag 080I) and the invariance of flatness under the isomorphisms involved.

On a quasi-compact quasi-separated base, `exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_successive` obtains, for a quasi-coherent F, a finite-presentation centre K disjoint from the protected open U, giving a U-admissible blowup along which the strict transform of F is flat, when both centres are of finite presentation, avoid U at their respective stages and the iterated strict transform is flat. This existence result takes the library's second-centre factorization statement (Tag 0803) as an input.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/IteratedCentreFlatness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
