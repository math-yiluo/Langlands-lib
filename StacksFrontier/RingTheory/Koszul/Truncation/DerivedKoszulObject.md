# The affine Koszul object in the derived category

Module `StacksFrontier.RingTheory.Koszul.Truncation.DerivedKoszulObject`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative ring and f₁, …, f_r ∈ A. The file defines two objects attached to the sequence, in the namespace `Stacks.Koszul.Truncation`.

- `openComplement f`: the open subscheme ⋃ᵢ D(fᵢ) of Spec A, the complement of the common zero locus of the fᵢ.
- `koszulObject f`: the Koszul chain complex `Koszul.seqComplex f`, re-indexed as a cochain complex over ℤ in non-positive degrees (extension along `ComplexShape.embeddingDownNat`), sheafified termwise by `AlgebraicGeometry.tilde.functor` and sent to the derived category of 𝒪_{Spec A}-modules by `DerivedCategory.Q`.
- `tilde_functor_preservesZeroMorphisms` (instance): the functor M ↦ M^~ preserves zero morphisms, which is needed to apply it to complexes; it follows from `tilde.map_zero`.

The derived category is taken from an instance argument `HasDerivedCategory.{w}`, not fixed to a particular model. The file proves no statement about these objects; the module docstring names the Stacks results (Tag 0GEK) they are meant for, and those are not here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Truncation/DerivedKoszulObject.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
