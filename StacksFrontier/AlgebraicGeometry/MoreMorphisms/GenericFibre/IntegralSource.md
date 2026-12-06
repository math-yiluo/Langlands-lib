# Irreducibility from an irreducible generic fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.IntegralSource`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open morphism f : X → Y with irreducible Y and irreducible scheme-theoretic fibre at the generic point η, `AlgebraicGeometry.irreducibleSpace_of_isOpenMap_of_irreducibleSpace_fiber` proves irreducibility of X. The image of the fibre inclusion is the set-theoretic fibre and is irreducible by `isIrreducible_preimage_singleton`. Every nonempty open in X maps to a nonempty open containing η, so this fibre is dense. Separately, `isGenericPoint_apply_of_denseRange` sends a generic point to a generic point when the map has dense range; `apply_genericPoint_of_isOpenMap` applies this to an open map between irreducible schemes; `mem_of_isGenericPoint_univ` says that a generic point lies in every nonempty open. The assertions are topological and do not give reducedness.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.3.5 | `irreducibleSpace_of_isOpenMap_of_irreducibleSpace_fiber` | (iii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/IntegralSource.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
