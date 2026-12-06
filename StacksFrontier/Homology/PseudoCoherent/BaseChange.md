# Shifts of a total left derived functor; derived extension of scalars

Module `StacksFrontier.Homology.PseudoCoherent.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L : C ⥤ H` be a localization at a class `W` of morphisms compatible with the shifts by an additive group `M`, and suppose that `F : C ⥤ D` and `L` commute with these shifts. For a total left derived functor `LF : H ⥤ D` of `F` with comparison `α : L ⋙ LF ⟶ F`, `leftDerivedCommShift` makes `LF` commute with the shifts, and `leftDerivedCommShift_compatibility` proves that `α` is compatible with them. Both pass to the opposite categories, where `LF` is a right derived functor and Mathlib's shift structure on right derived functors applies, and transport the result back. The derived functor is supplied as data; nothing is constructed.

`additive_extendScalars` records that extension of scalars along a map `A →+* B` of commutative rings, rings and modules in one universe, is additive, being a left adjoint.

`derivedExtensionScalars f`, for `f : R →+* A` with commutative rings in independent universes, is the functor from the derived category of `R`-modules in universe `v` to that of `A`-modules in universe `max uA uR v` obtained by applying the exact universe lift of `R`-modules termwise and then the total derived extension-of-scalars functor `totalDerivedExtensionScalars f` of another file. The two outer derived categories are taken at arbitrary models given as instances.

The module docstring announces that derived base change preserves pseudo-coherence, with several auxiliary results; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.16.1 | `derivedExtensionScalars` | a), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 4 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
