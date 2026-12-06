# Comparison of an augmented complex with an injective resolution

Module `StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.ResolutionDesc`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category, let `ι : single₀ B ⟶ K` be a quasi-isomorphism of natural-number-indexed cochain complexes. `cyclesComparison` compares the degree-zero term of `single₀ B` with the degree-zero cycles of `K`. In this indexing the degree-zero cycles equal degree-zero homology up to isomorphism, so the comparison is invertible. Its composite with the inclusion of cycles equals the augmentation component. This gives monicity of that component and exactness at `K⁰` (`exact₀`), and the quasi-isomorphism directly gives exactness in positive degrees (`exactAt_succ`, `exact_succ`).

For an injective resolution `J` of `B`, `desc` constructs a cochain map `K ⟶ J.cocomplex`. In degree zero, extend the augmentation of `J` along the monomorphic augmentation of `K` using injectivity. In each successive degree, exactness of `K` and the differential relation let the already constructed component descend to the image of the next differential, and injectivity of the target term extends it. The result satisfies `f_zero_comp_desc_f_zero`, so the two augmentations agree after comparison. The file constructs the comparison; it does not establish uniqueness up to homotopy.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/ResolutionDesc.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 21 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
