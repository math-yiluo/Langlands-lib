# A conditional ascent criterion using upper shriek

Module `StacksFrontier.RingTheory.Dualizing.DualizingComplexes.SyntomicBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Rings are Noetherian and modules live in the universe of the rings; derived categories are taken at the standard model, with a chosen symmetric monoidal structure.

- `Dualizing.isDualizingComplex_of_tensor_isInvertible`: if `L` is invertible and `X ⊗ L` is a dualizing complex, then `X` is one. The proof tensors with an inverse of `L`, using that tensoring with an invertible object preserves dualizing complexes, and cancels.
- `Dualizing.relativeDualizingUnit p`: for a polynomial presentation `p` of `f : A →+* B`, the relative dualizing complex `ω^•_{B/A} = f^!(A)`, upper shriek along `p` of `A` in degree zero.
- `Dualizing.isDualizingComplex_derivedExtensionScalars_of_upperShriek`: let `K` be a dualizing complex for `A`. If `relativeDualizingUnit p` is invertible (`hInv`) and `f^!(K) ≅ (K ⊗_A^L B) ⊗ ω^•_{B/A}` (`hTensor`), then the derived extension of scalars `K ⊗_A^L B` is a dualizing complex for `B`. Upper shriek of `K` is dualizing (Tag 0BZL); by `hTensor` so is `(K ⊗_A^L B) ⊗ ω^•_{B/A}`, and the invertible factor cancels.

Both `hInv` and `hTensor` are hypotheses here, at the single object `K`. The module docstring also announces the three cases of Tag 0E4D (syntomic and surjective on spectra, faithfully flat local complete intersection, Gorenstein fibres) as equivalences; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DualizingComplexes/SyntomicBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Dualizing.isDualizingComplex_iff_derivedExtensionScalars_of_faithfullyFlat_lci`, `Dualizing.isDualizingComplex_iff_derivedExtensionScalars_of_gorensteinFibres`, `Dualizing.isDualizingComplex_iff_derivedExtensionScalars_of_syntomic`, `Dualizing.isDualizingComplex_iff_of_faithfullyFlat_of_upperShriek`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
