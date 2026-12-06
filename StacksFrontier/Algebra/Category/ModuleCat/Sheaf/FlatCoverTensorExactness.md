# Flat covers, and tensoring a short exact sequence with flat last term

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatCoverTensorExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a sheaf of commutative rings on a site. The module and ring sections live in the same universe, independent of the site universes. The sheaf-level results assume weak abelian-group sheafification and locally bijective weak equivalences. `exists_epi_from_isFlat` also takes, as an instance, that forgetting commutativity preserves the sheaf condition; this always holds (`Stacks.hasSheafCompose_forget₂_commRingCat`), and the exactness theorem uses it as a local instance.

In `Stacks.SheafOfModules.FlatCover`, `freeCover O M` is the free module presheaf on the underlying presheaf of sets of a sheaf of modules `M`. The map `freeCoverπ` sends each free generator to its section; it is objectwise surjective (`freeCoverπ_surjective`) and the source is objectwise free, hence flat as a presheaf (`freeCover_isFlat`). Sheafifying, which preserves flatness and epimorphisms here, gives `exists_epi_from_isFlat`: every sheaf of modules receives an epimorphism from a flat sheaf.

The theorem `shortExact_map_sheafTensorFlipObj` says that if 0 → A → B → D → 0 is short exact with `D` flat, then tensoring all terms on the right by any sheaf of modules `G` gives a short exact sequence. Right exactness gives exactness at the middle and surjectivity at the last term. For the first map, choose a flat epimorphism G' → G and apply the snake lemma to the rows obtained by tensoring with its kernel, with `G'` and with `G`; flatness of `G'` and `D` gives the required monomorphism.

The flat epimorphism does not assert minimality. The exactness theorem does not assume that the right tensor factor is flat. The module docstring also lists a variant carrying the zero-composite witness explicitly; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatCoverTensorExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.FlatCover.sheafTensorRight_shortExact_of_isFlat_X₃`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
