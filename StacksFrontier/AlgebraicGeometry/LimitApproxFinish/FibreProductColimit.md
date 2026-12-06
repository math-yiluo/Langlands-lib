# Pulling back a filtered colimit of commutative rings

Module `StacksFrontier.AlgebraicGeometry.LimitApproxFinish.FibreProductColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.FibreProduct`, for ring maps s : B ⟶ R and t : R′ ⟶ R in `CommRingCat`, `subring` is the subring of B × R′ of pairs (b, r) with s b = t r (`mem_subring`), `obj` is this ring, and `fst`, `snd` are its projections. `isPullback` proves that the square is cartesian, `compat` and `ext` are the compatibility of the two projections and extensionality, and `mk` builds the element of a compatible pair.

For a filtered diagram F of rings in the universe of its index and a cocone τ to R that is colimiting, `exists_app_eq` lifts any element of R to some stage, `exists_app_eq_fin` lifts finitely many elements to one common stage, and `exists_map_eq` says that two elements of a stage with the same image in R agree at a later stage.

For any cocone τ to R and a map s : B ⟶ R, `diagram` is the diagram i ↦ B ×_R F i, whose transitions `diagramMap` act on the second component only, and `cocone` is the cocone with vertex B given by the first projections. `nonempty_isColimitCocone` shows that it is colimiting when the index is filtered and τ is colimiting; `isColimitCocone` chooses the witness. To represent b ∈ B, lift s b to a stage and pair the lift with b; two pairs with equal first component have second components with equal images in R, hence agree at a later stage. The criterion for filtered colimits of sets then reflects to rings.

The file cites Stacks Project Tags 07RN and 01Z9 and proves neither.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 19.3.2.1 | `subring` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxFinish/FibreProductColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.FibreProduct.fst_diagramMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
