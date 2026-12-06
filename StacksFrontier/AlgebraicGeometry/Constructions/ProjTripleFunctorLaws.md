# Composition of pullback comparisons for tensor powers

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleFunctorLaws`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For scheme morphisms `f : W → W′` and `g : W′ → W″`, `pullbackCompIso_hom_app_tensorUnit` says that the comparison from pullback of the tensor unit to the tensor unit agrees for the composite and for successive pullbacks. It follows from the corresponding comparison for structure modules by conjugating with the unit isomorphisms.

For an invertible module L on `W″`, `pullbackCompIso_comp_pullbackNatTensorPowIso_inv` identifies two maps from `f^*g^*(L^(⊗n))` to `((g ∘ f)^*L)^(⊗n)`. The composite route first identifies the iterated pullback with the pullback along `g ∘ f`. Along the successive route, first apply the tensor-power comparisons for g and f, then the pullback composition isomorphism on each factor. The proof inducts on n, using the tensor unit at 0 and compatibility of the tensor comparison with composition at the successor. The statements are identities of module morphisms.

The module docstring also announces the identity law, the results on pulled-back sections and the two functor laws for triples; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleFunctorLaws.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 3 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
