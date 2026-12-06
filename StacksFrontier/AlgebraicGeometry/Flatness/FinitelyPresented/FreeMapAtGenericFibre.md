# Extension of kernels under flat tensor product

Module `StacksFrontier.AlgebraicGeometry.Flatness.FinitelyPresented.FreeMapAtGenericFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat D-algebra C and a morphism f : N → P of D-algebras, all commutative, `Algebra.ker_map_id_of_flat` identifies the kernel of `Algebra.TensorProduct.map (AlgHom.id D C) f` : C ⊗[D] N → C ⊗[D] P with the extension of ker f along N → C ⊗[D] N. The proof restricts scalars to D and uses that tensoring with a flat module preserves kernels of linear maps, together with the description of the extended ideal as a submodule.

`Algebra.ker_algebraMap_tensorProduct_left` applies this to D → N and the isomorphism C ⊗[D] D ≅ C: for C flat over D, the kernel of C → C ⊗[D] N is the extension to C of the kernel of D → N.

The primality of the extended prime of a geometrically integral fibre and the Tag 05IA free map, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/FinitelyPresented/FreeMapAtGenericFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Ideal.isPrime_map_of_flat_of_isGeometricallyIntegral`, `Module.exists_freeMap_bijective_residueField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
