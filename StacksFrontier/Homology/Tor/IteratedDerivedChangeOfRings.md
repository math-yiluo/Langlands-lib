# Composing derived tensor change of rings

Module `StacksFrontier.Homology.Tor.IteratedDerivedChangeOfRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ring maps `f : A → B`, `g : B → C` of commutative rings, a complex `N` of `B`-modules and a complex `K` of `C`-modules, `doubleBaseChangeIso` is a natural isomorphism from the composite of the two canonical derived tensor functors (`canonicalDerivedTensorChangeOfRings f N`, then `… g K`) to the one-step functor over `g.comp f` whose right factor is the ordinary tensor (`directTensor`) over `B` of the chosen K-flat resolutions of `N` and `K`, a complex of `C`-modules representing `N ⊗ᴸ_B K`. `compositeCounit` is the comparison of an iterated derived tensor functor with the composite of the two ordinary tensor functors, the composite of the two counits.

The proof replaces `N` and `K` by their K-flat resolutions, compares the one-step functor with the ordinary iterated tensor through the ordinary tensor associator, shows that both comparisons are invertible on K-flat complexes, so that both functors are left derived functors of the same functor, and concludes with `Functor.leftDerivedNatIso`. The three rings may have independent universes; the modules live in a common universe containing them.

The module docstring also announces a theorem giving uniqueness of the comparisons under their counit normalization, a base-change factorization and the signed interchange of the two right factors, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 58 declarations of the source file 31 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 19 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
