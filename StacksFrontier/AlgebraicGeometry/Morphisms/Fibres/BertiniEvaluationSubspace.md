# Bounding the dimension of a Bertini fibre locus cut out by linear forms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniEvaluationSubspace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a matrix M with finitely many source coordinates, `coeffMap` forms its linear map. `coeffMap_single` gives its values on the standard basis, and `surjective_coeffMap_map` preserves surjectivity after applying a surjective field map, by lifting target coordinates and pushing a preimage forward.

For a Bertini family on X, `evalCoordForm` treats the matrix entries as constant functions on X and forms the corresponding coordinate linear polynomials. `evalZeroSet` is their common zero locus in the fibre over x of the affine parameter space over X; `evalSubspace` is its inverse image in the universal divisor. Both are closed for closed x (`isClosed_evalZeroSet` and `isClosed_evalSubspace`), by taking inverse images and intersecting complements of basic opens.

If the base field is algebraically closed, X is locally of finite type, x is closed, and the coefficient map is surjective, `topologicalKrullDim_evalSubspace_le` bounds the dimension by the number of source coordinates minus the finite number of target coordinates. The structure map `residueStructureMap x : k → κ(x)` is onto at such a point (`surjective_residueStructureMap`), so the matrix read in `κ(x)` still gives a surjection. The affine-fibre kernel bound and rank–nullity give the result; only an upper bound for the locus inside the divisor is claimed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniEvaluationSubspace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
