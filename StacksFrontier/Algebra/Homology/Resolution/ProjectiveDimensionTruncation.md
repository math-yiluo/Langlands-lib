# Projective dimension and shortening projective resolutions

Module `StacksFrontier.Algebra.Homology.Resolution.ProjectiveDimensionTruncation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file relates Mathlib's projective dimension (`HasProjectiveDimensionLT`, `HasProjectiveDimensionLE`) of an object `X` of an abelian category to the length of its projective resolutions, and then specializes to modules with resolutions by finite projective modules.

## Main results

- `ComplexShape.finDown n`: the chain-complex shape on `Fin (n + 1)`, with a differential `i ⟶ j` exactly when `i = j + 1` as natural numbers (`(j : ℕ) + 1 = i`).
- `ProjectiveResolution.hasProjectiveDimensionLT_of_isZero`: if the terms of a projective resolution of `X` are zero in all degrees `≥ n`, then `X` has projective dimension `< n`.
- `ProjectiveResolution.isSplitEpi_pOpcycles`: if `X` has projective dimension `≤ n`, then for every projective resolution `P` of `X` the projection of `Pₙ` onto the cokernel of `Pₙ₊₁ ⟶ Pₙ` is a split epimorphism, so the `n`-th syzygy is a direct summand of `Pₙ`.
- `ProjectiveResolution.exists_retract_and_isZero`: if `X` has projective dimension `≤ n`, every projective resolution `P` of `X` yields another one whose terms are retracts of those of `P` and are zero above degree `n`.
- `ModuleResolution.hasProjectiveDimensionLE`: for a ring `R`, an `R`-module `M` with a `ModuleResolution` by projective modules whose terms vanish above degree `d` has projective dimension `≤ d` in `ModuleCat R`.
- `ModuleResolution.exists_finite_projective_resolution_of_hasProjectiveDimensionLE`: if `M` has a resolution by finite projective modules and projective dimension `≤ d`, it has a resolution by finite projective modules whose terms vanish above degree `d`.

## Proofs

`Ext` groups are computed with the given projective resolution (`ProjectiveResolution.extMk` and its lemmas). For the splitting, the `Ext` class of degree `n + 1` of the projection from `Pₙ₊₁` vanishes, and this gives the section. The shortened resolution is Mathlib's canonical truncation `HomologicalComplex.truncGE` along the embedding of `ComplexShape.finDown n` into the degrees `0, …, n` of `ℕ`; its term in degree `n` is the syzygy, a retract of `Pₙ` by the splitting. For modules, a retract of a finite projective module is again finite and projective.

## Watch for

- The finite module statement assumes a resolution by finite projective modules as a hypothesis; there is no noetherian hypothesis, and the file does not prove that such a resolution exists.
- The bounds are off by one between the two forms: terms zero in degrees `≥ n` give dimension `< n`, terms zero in degrees `> d` give dimension `≤ d`.
- No declaration carries a tag; the file's notes compare its results with the two tags under References without claiming either statement.

## References

The file's comments name Tag 0CXC (projective dimension and left resolutions by projective objects) and Tag 0CXE (finite resolutions by finite projective modules over a noetherian ring).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Resolution/ProjectiveDimensionTruncation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
