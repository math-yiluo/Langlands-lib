# An affine hypersurface model over a principal open

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.SpecModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a domain with fraction field K, L/K an essentially finite-type geometrically reduced field extension, and K̄/K an algebraically closed field extension with L ⊗[K] K̄ a domain. `exists_away_monic_model_of_isDomain_tensor` supplies a ≠ 0 in A, a family v : Fin (n + 1) → L generating L over K, and a polynomial P over A, monic in the last variable, whose image over K generates the kernel of evaluation at v. Over A[1/a] the polynomial stays irreducible after every specialization to a field. The proof first constructs the monic integral model and then applies the open specialization result for irreducibility.

`geometricallyIrreducible_specMap_mvPolynomialQuotient_fin` (variables indexed by a type in `Type 0`) turns irreducibility under every specialization to a field into geometric irreducibility of the hypersurface projection, by identifying each field base change with a domain polynomial quotient. `specModel_of_monic` takes a domain A′ with fraction field K and maps A → A′ → K, and P as above but with the irreducibility hypothesis for specializations of A′. It shows that the hypersurface quotient B′ over A′ is a domain receiving A′ injectively, that Spec B′ → Spec A′ is locally of finite type and geometrically irreducible, and that L is a fraction field of B′ for every map B′ → L compatible with evaluation at v; monicity and the kernel survive the base change to A′. Consequently `exists_away_specModel` gives such a hypersurface domain over A[1/a].

The `Type 0` formulation lets the variables be indexed by `Fin n` over a base ring in any universe. The existence theorem uses Tag 0557 (through `MvPolynomial.exists_away_irreducible_map`) to supply the specialization hypothesis for the model used in Steps D–F of Tag 0559.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/SpecModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
