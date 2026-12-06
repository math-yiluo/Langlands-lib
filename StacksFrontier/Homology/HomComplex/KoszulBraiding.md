# The Koszul braiding on cochain complexes

Module `StacksFrontier.Homology.HomComplex.KoszulBraiding`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For integer-indexed cochain complexes of modules over a commutative ring R, this file supplies the symmetry for the total tensor product. The underlying monoidal structure is Mathlib’s, with R in degree zero as its unit.

- `CochainComplex.Koszul.complexBraiding` is the cochain isomorphism K ⊗ L ≅ L ⊗ K that swaps the factors on bidegree (p, q) with the sign `(-1)^(pq)`. It is assembled from the degreewise isomorphisms `braidingX`.
- `CochainComplex.Koszul.koszulSymmetric` packages the braiding, naturality, both hexagon identities and the symmetry law. `koszulSymmetric_braiding_ιTensorObj` gives the formula on every summand `K^p ⊗ L^q` of total degree p + q.

The proof checks commutation with the differential and naturality on homogeneous summands. On a triple summand the forward hexagon reduces to the module hexagon and p(q + r) = pq + pr, while the reverse hexagon follows by inversion using symmetry.

The construction uses modules in the ring’s universe. Consumers can install `koszulSymmetric R` locally when they need this sign convention. The existential form listed in the module docstring, `TotalTensorComplex.cochainComplex_symmetricMonoidalCategory`, is not declared in this file.

The comments cite Stacks Project Tag 0FNI and Tag 0GWR for the signed symmetry supplied by this construction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/KoszulBraiding.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
