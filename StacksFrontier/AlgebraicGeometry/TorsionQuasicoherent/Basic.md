# An annihilator for a section zero at the generic point

Module `StacksFrontier.AlgebraicGeometry.TorsionQuasicoherent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The generic point of an irreducible scheme belongs to every nonempty open (`Stacks.AlgebraicGeometry.TorsionQuasicoherent.genericPoint_mem`). Let X be integral, F quasi-coherent and `U ⊆ X` a nonempty affine open. A section over U whose germ at the generic point vanishes is killed by some nonzero element of `𝒪_X(U)` (`exists_ne_zero_smul_eq_zero`). Its germ vanishes on a neighbourhood of the generic point, hence it restricts to zero on a basic open `D(c)` through that point. Localization gives annihilation by a power of c, which stays nonzero since `𝒪_X(U)` is a domain.

The module docstring announces the quasi-coherence of the torsion subsheaf and the characterization of torsion sections on an affine open; neither is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.1.2 | `genericPoint_mem` | irreducible schemes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TorsionQuasicoherent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 3 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
