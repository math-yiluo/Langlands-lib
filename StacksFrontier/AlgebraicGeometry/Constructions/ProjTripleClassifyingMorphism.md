# Multiplicativity of tensor powers of an isomorphism on sections

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleClassifyingMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an isomorphism `β : L ≅ L′` of module sheaves on a scheme, `natTensorPowCongr_eq_compare` identifies `β^(⊗n)` with comparison of the two iterated power systems. The identification follows from the unit case and the common successor recursion.

`mul_comp_natTensorPowCongr` says that transporting the product of sections of degrees `p, q` by `β^(⊗(p + q))` gives the product of their transported sections. For sections read as maps from the tensor unit, this is multiplicativity of the power-system comparison. `mulSections_natTensorPowCongr` translates it to global sections through the correspondence between those maps and sections. No invertibility hypothesis on the modules is needed in this multiplicativity section.

The module docstring describes triples (d, L, ψ), the morphism to Proj they classify (Tag 01N8) and the invariance of that morphism under strict equivalence (Tag 01NB); none of these definitions or results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleClassifyingMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 3 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 7 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
