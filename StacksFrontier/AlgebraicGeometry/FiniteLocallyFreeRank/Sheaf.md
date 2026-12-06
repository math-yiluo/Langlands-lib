# Pointwise finite local freeness of fixed rank

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A sheaf of modules M on a scheme is finite locally free of rank r pointwise (`Scheme.Modules.IsFiniteLocallyFreeOfRank`) when each point has an open neighbourhood over which M is isomorphic to the free sheaf on `ULift (Fin r)`. The theorem `isFiniteLocallyFreeOfRank_iff` identifies this with the single-datum form `SheafOfModules.IsFiniteLocallyFreeOfRank` of Tag 01C6, a cover with a free presentation of rank r over each member. The direction from the datum is the imported `isFiniteLocallyFreeOfRank_of_sheafOfModules`. Conversely, a free neighbourhood is chosen at each point, and `exists_generatingSections_of_restrict_iso_of_rank` turns each isomorphism with the free sheaf into generating sections indexed by a type equivalent to Fin r, with invertible map.

The lemma `IsFiniteLocallyFreeOfRank.of_iso` transports the pointwise property along an isomorphism of sheaves of modules, and `stacks_isFiniteLocallyFreeOfRank_of_iSup_eq_top` glues it from an open cover: a trivializing open inside a cover member is moved to its image in the base, the private `nonempty_restrict_iso_free_of_fac` keeping the rank.

Restriction along an open immersion and direct image along an isomorphism of schemes, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/Sheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank.pushforward_of_iso`, `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank.restrict`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_of_iSup_eq_top` is `AlgebraicGeometry.Scheme.Modules.stacks_isFiniteLocallyFreeOfRank_of_iSup_eq_top` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
