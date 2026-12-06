# Tracking generic points under restriction and isomorphism

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.BaseRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The generic point of a nonempty open subscheme of an irreducible scheme maps to the original generic point (`AlgebraicGeometry.Scheme.Opens.ι_genericPoint`), and scheme isomorphisms carry generic points to generic points (`AlgebraicGeometry.apply_genericPoint_of_isIso`). A morphism from an irreducible source with a geometrically irreducible fibre at the generic point of the target sends the source's generic point there (`AlgebraicGeometry.map_genericPoint_of_geometricallyIrreducible_fiber`), since that fibre is nonempty. Over a domain the generic point of its spectrum belongs to every basic open cut out by a nonzero element (`AlgebraicGeometry.genericPoint_mem_basicOpen`).

The module docstring describes a transport of the conclusion of Tag 0559 from an open of the base presented as a spectrum; the file does not hold that result, only these lemmas on generic points.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.1.8 | `map_genericPoint_of_geometricallyIrreducible_fiber` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/BaseRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_open_geometricallyIrreducible_of_basicOpen`, `AlgebraicGeometry.exists_open_geometricallyIrreducible_of_opensIsoSpec`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
