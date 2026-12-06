# Testing affine fibre properties over the residue field

Module `StacksFrontier.RingTheory.GeometricallyIntegral.ReducedFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A → C` be a ring map and `p` a prime of `A` with residue field `κ(p)`. A prime lies in `Algebra.fibreLocus A C P` when `P (C ⊗[A] K)` holds for every field `K` over `A` with `ker (A → K) = p`; the file reduces this to the single `κ(p)`-algebra `κ(p) ⊗[A] C`.

- `Algebra.mem_fibreLocus_iff_forall_residueFieldExtension`: for a property `P` of rings invariant under ring isomorphisms, `p ∈ Algebra.fibreLocus A C P` if and only if `P ((κ(p) ⊗[A] C) ⊗[κ(p)] K)` holds for every field extension `K` of `κ(p)`.
- `Algebra.mem_geometricallyIrreducibleFibreLocus_iff`: `p` lies in `Algebra.geometricallyIrreducibleFibreLocus A C` if and only if `κ(p) ⊗[A] C` is geometrically irreducible over `κ(p)` (`Algebra.IsGeometricallyIrreducible`).

The proofs use three constructions. `Algebra.residueFieldLiftOfKerEq` is the map `κ(p) → K` for a field `K` over `A` with kernel `p`, extending `A ⧸ p ↪ K` to the fraction field; `Algebra.residueFieldLiftOfKerEq_algebraMap` says it is compatible with the maps from `A`. Conversely, `Algebra.ker_algebraMap_of_isScalarTower_residueField` says a field over `κ(p)` has kernel `p` on `A`. `Algebra.fibreResidueFieldEquiv` is the ring isomorphism `C ⊗[A] K ≃+* (κ(p) ⊗[A] C) ⊗[κ(p)] K`.

The module docstring also announces the corresponding results for geometric reducedness, including `Algebra.isGeometricallyReduced_iff_forall_isReduced_tensorProduct` and `Algebra.mem_geometricallyReducedFibreLocus_iff`; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/ReducedFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 6 are kept. The 7 left out are not needed by the results for which the extract is made: `Algebra.geometricallyIrreducibleFibreLocus_eq_setOf`, `Algebra.geometricallyReducedFibreLocus_eq_setOf`, `Algebra.isGeometricallyReduced_iff_forall_isReduced_tensorProduct`, `Algebra.isReduced_tensorProduct_comm`, `Algebra.ker_algebraMap_algebraicClosure_residueField`, `Algebra.mem_geometricallyReducedFibreLocus_iff`, `Algebra.mem_geometricallyReducedFibreLocus_iff_isReduced_algebraicClosure`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
