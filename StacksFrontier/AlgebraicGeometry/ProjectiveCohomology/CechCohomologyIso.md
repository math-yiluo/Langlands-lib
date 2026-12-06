# Čech homology computes sheaf cohomology on affine intersections

Module `StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.CechCohomologyIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a scheme open U be covered by the opens Uᵢ with every nonempty finite indexed intersection affine. For F quasi-coherent, `cechHomologyIsoRightDerived` identifies the p-th right derived functor of the module-valued sections functor on U, evaluated at F, with the p-th homology of the cover’s explicit Čech complex, as Γ(X, U)-modules. The proof composes three isomorphisms: the comparison of the classical right derived functor with its derived-category spelling, the inverse of the Čech-to-cohomology comparison (an isomorphism by Tag 01XD for affine intersections), and the identification of the derived-category Čech homology with that of the explicit ℕ-indexed complex.

`cechHomologyIsoRightDerivedTwistingSheaf` applies this to 𝒪(d) on Proj R[T₀,…,Tₙ] using its standard variable cover. It gives the comparison with the explicit cover complex for every integer d and natural cohomological degree; it does not compute the homology groups.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/CechCohomologyIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
