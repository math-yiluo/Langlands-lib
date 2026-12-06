# Detecting nonreduced fibres after base change

Module `StacksFrontier.RingTheory.GeometricallyIntegral.GenericFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `D → T` and `D → E` be ring maps. The file shows how a nonreduced fibre of the base change `E ⊗[D] T` gives primes of `D` outside the geometrically reduced fibre locus of `T`.

- `Algebra.exists_ne_zero_forall_not_mem_geometricallyReducedFibreLocus_of_free`: if `E ⊗[D] T` is free as an `E`-module and has a nonzero nilpotent element `a`, there is `h ≠ 0` in `E` such that every prime `q` of `E` with `h ∉ q` contracts to a prime of `D` outside `Algebra.geometricallyReducedFibreLocus D T`. Here `h = φ a` for a coordinate functional `φ` with `φ a ≠ 0` (`Module.Free.exists_linearMap_apply_ne_zero`); when `h ∉ q`, `1 ⊗ a` is a nonzero nilpotent in `κ(q) ⊗[E] (E ⊗[D] T)` (`TensorProduct.one_tmul_ne_zero_of_apply_ne_zero`).
- `Algebra.not_mem_fibreLocus_comap`: for a property `P` of rings invariant under ring isomorphisms, if `κ(q) ⊗[E] (E ⊗[D] T)` fails `P`, then the contraction of `q` is outside `Algebra.fibreLocus D T P`; `Algebra.not_mem_geometricallyReducedFibreLocus_comap` is the case `P = IsReduced`. The fibres are compared by `Algebra.fibreTensorEquiv : T ⊗[D] F ≃+* F ⊗[E] (E ⊗[D] T)`.
- `Algebra.not_mem_fibreLocus_iff` and `Algebra.not_mem_geometricallyReducedFibreLocus_iff`: `p` is outside the locus exactly when some field `K` over `D` with `ker (D → K) = p` has `T ⊗[D] K` failing the property.
- `Module.Free.one_tmul_ne_zero`: a nonzero element of a free `E`-module stays nonzero after base change along an injective `E → F`.

The module docstring also announces the corresponding results for the geometrically integral fibre locus, including `Algebra.exists_ne_zero_forall_not_mem_geometricallyIntegralFibreLocus_of_free`; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/GenericFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 10 are kept. The 4 left out are not needed by the results for which the extract is made: `Algebra.exists_ne_zero_forall_not_mem_geometricallyIntegralFibreLocus_of_free`, `Algebra.forall_not_mem_geometricallyIntegralFibreLocus_of_subsingleton`, `Algebra.not_mem_geometricallyIntegralFibreLocus_comap`, `Algebra.not_mem_geometricallyIntegralFibreLocus_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
