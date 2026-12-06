# Linearity of stalk maps and their values on germs

Module `StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.SectionTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : L → N` of module sheaves on a scheme X, `stalkLinearMap` gives the induced `𝒪_{X,x}`-linear map `L_x → N_x`. To check scalar compatibility, represent the scalar germ and module germ by sections on two neighbourhoods, restrict to their intersection, and use linearity of f on sections. `stalkLinearMap_germ` identifies the image of a germ with the germ of the image, by naturality of the presheaf stalk functor. The statement applies to arbitrary module sheaves, with no invertibility assumption. The transport of meromorphic sections, the stalk equivalence of an isomorphism, and the invariance of orders of vanishing, Weil divisors and Weil divisor classes, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/SectionTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 2 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
