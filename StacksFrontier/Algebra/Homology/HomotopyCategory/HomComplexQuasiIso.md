# Maps of Hom complexes into K-injective complexes

Module `StacksFrontier.Algebra.Homology.HomotopyCategory.HomComplexQuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For cochain complexes in an abelian category, maps f : K' ⟶ K and g : I' ⟶ I induce `homComplexMap` from Hom•(K, I') to Hom•(K', I) by z ↦ g ∘ z ∘ f. Composition with the degree-zero cochains of f and g commutes with the Hom differential and gives maps on cocycles and cohomology classes.

If f and g are quasi-isomorphisms and I' and I are K-injective, the induced map on cohomology classes is bijective (`cohomologyClassMap_bijective`). In degree n the classes are identified with maps in the homotopy category into the target shifted by n: precomposition with f is bijective there by right orthogonality to acyclics, and postcomposition with g[n] is bijective because a quasi-isomorphism between K-injectives is a homotopy equivalence. The left homology data identify this map with the map on homology of complexes of abelian groups, proving `homComplexMap_quasiIso`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/HomotopyCategory/HomComplexQuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
