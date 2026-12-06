# Upper-shriek tensor comparison for local complete intersections

Module `StacksFrontier.RingTheory.Dualizing.DualizingComplexes.SyntomicBaseChangeUnconditional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : A →+* B` be a homomorphism of Noetherian rings (modules in the universe of the rings), `p` a polynomial presentation of `f`, and `ω^•_{B/A} = relativeDualizingUnit p` the relative dualizing complex `f^!(A)`. The file proves the two inputs `hInv` and `hTensor` of `Dualizing.isDualizingComplex_derivedExtensionScalars_of_upperShriek`.

- `Dualizing.isInvertible_relativeDualizingUnit_of_isLocalCompleteIntersection`: if `f` is a local complete intersection, `ω^•_{B/A}` is invertible in `D(B)`. It is the invertibility clause of Tag 0E4B for upper shriek of the monoidal unit `ULift A`, carried to `A` by `relativeDualizingUnitIso`.
- `Dualizing.nonempty_upperShriekFunctor_obj_iso_derivedExtensionScalars_tensor_of_isPerfect`: if `B` is a perfect module over the polynomial algebra of `p`, then for every `K` in `D(A)`, `f^!(K) ≅ (K ⊗_A^L B) ⊗ ω^•_{B/A}`.
- `…_tensor_of_lci`: the same for a local complete intersection `f`, which is perfect.

The tensor formula combines four steps: the tensor formula of Tag 0BZU writes `f^!` as derived tensoring with a representative of `ω^•_{B/A}`, chosen K-flat; the change-of-rings bundle of Tag 06Y6 factors this as derived extension of scalars followed by tensoring over `B`; `changeOfRingsBIso` identifies the first factor with `derivedExtensionScalarsGeneral` by uniqueness of left derived functors; and `tensorFactorObjIso` identifies the second with the monoidal tensor product at a K-flat complex. For this, `isIso_alphaG` shows that tensoring with a K-flat complex needs no deriving, and `exists_kFlat_rep` with `nonempty_tensorFactorObjIso` extends the identification to every object, one object at a time and not naturally.

The module docstring also announces the three cases of Tag 0E4D as equivalences; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DualizingComplexes/SyntomicBaseChangeUnconditional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `Dualizing.isDualizingComplex_iff_derivedExtensionScalars_of_faithfullyFlat_lci_unconditional`, `Dualizing.isDualizingComplex_iff_derivedExtensionScalars_of_gorensteinFibres_unconditional`, `Dualizing.isDualizingComplex_iff_derivedExtensionScalars_of_syntomic_unconditional`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
