# The closed residue point of a local spectrum

Module `StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalDifferentials`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative local ring `A` with residue field `κ`, `residuePoint A : Spec κ ⟶ Spec A` is `Spec` of the residue map, and the instance `isClosedImmersion_residuePoint` makes it a closed immersion because that map is surjective. `ker_residuePoint` identifies its kernel ideal sheaf with `Scheme.IdealSheafData.ofIdealTop` of the maximal ideal of `A`, read in `Γ(Spec A, ⊤)` through `Scheme.ΓSpecIso`. The proof computes the kernel on global sections, where it is the kernel of the residue map, that is the maximal ideal.

The module docstring announces the annihilation of `Ω_{X/S}` by the exceptional ideal of a blowup and the isomorphism `Ω_{X/S} ≅ i_* Ω_{E/Z}`; none of this is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ExceptionalDifferentials.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 3 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
