# Noetherianity of fibres

Module `StacksFrontier.RingTheory.Etale.IndEtaleFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Ideal.stacks_isNoetherianRing_fiber` proves that for a prime `p` of a commutative ring `A` and a Noetherian `A`-algebra `B`, the fibre `p.Fiber B = κ(p) ⊗[A] B` is Noetherian. The ring `A_p ⊗[A] B` is a localization of `B`, hence Noetherian, and the fibre is its image under the surjection induced by `A_p → κ(p)`.

The module docstring announces the decomposition of the fibres of a Noetherian filtered colimit of étale algebras into residue fields (Stacks 0AH1) and the results leading to it; none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Etale/IndEtaleFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 1 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Ideal.isNoetherianRing_fiber` is `Ideal.stacks_isNoetherianRing_fiber` here.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 6 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
