# A stalkwise dualizing quotient criterion for Gorensteinness

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.GorensteinOfDualizingQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`stalkAlgebraOfSpec A f x` is the ring map `A → 𝒪_{X,x}` of a scheme `f : X ⟶ Spec A`. `DualizingQuotientAt A ω_A f x` (for `X` locally Noetherian and an `A`-module `ω_A`) says that some dualizing module of `𝒪_{X,x}` is a quotient of `𝒪_{X,x} ⊗_A ω_A`.

`isGorenstein_of_dualizingQuotientAt`: let `A` be a domain, `X` an integral locally Noetherian scheme and `f : X ⟶ Spec A` with every map `A → 𝒪_{X,x}` injective. Let the `A`-module `ω_A` be isomorphic to a nonzero ideal `J` of `A`. Suppose at each nonregular stalk that the extended ideal `J 𝒪_{X,x}` is principal and `DualizingQuotientAt A ω_A f x` holds. Then `X` is Gorenstein (the end of the proof of [Stacks, Tag 0BBV]).

The proof goes through `isGorenstein_of_forall_not_isRegularLocalRing`: a locally Noetherian scheme whose nonregular local rings are Gorenstein is Gorenstein, since regular local rings are Gorenstein ([Stacks, Tag 0AWX]). At a nonregular point the local criterion from principality and the surjective tensor comparison gives Gorensteinness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/GorensteinOfDualizingQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
