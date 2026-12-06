# Factorizations through a closed immersion are unique

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.Factorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A morphism of locally ringed spaces factors through a closed immersion in at most one way.

- `isLocallySurjective_c`: for a closed immersion `i` of ringed spaces, the structure-sheaf component `i.c` is a locally surjective map of presheaves of commutative rings.
- `mono_of_isClosedImmersion`: a morphism `i` of locally ringed spaces whose underlying morphism of ringed spaces is a closed immersion is a monomorphism (an instance).
- `subsingleton_factorizations`: for such `i : Z ⟶ X` and any `f : Y ⟶ X`, there is at most one `g : Y ⟶ Z` with `g ≫ i = f`.

The local surjectivity comes from the `Epi` condition of the definition, since the map on sections of the module map is that of `i.c`. Monomorphy and uniqueness then follow from results of another file on closed embeddings with locally surjective structure map.

## Watch for

`IsClosedImmersion` is the library's notion for ringed spaces, applied to `i.toShHom`, not Mathlib's notion for schemes. Only uniqueness is proved here, not existence.

## References

Tag 01HP.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/Factorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
