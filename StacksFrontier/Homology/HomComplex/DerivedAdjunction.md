# Derived tensor–Hom adjunction and evaluation

Module `StacksFrontier.Homology.HomComplex.DerivedAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `DerivedHomAdjunction` bundles a derived tensor bifunctor ⊗ᴸ and a derived Hom bifunctor RHom on D(R), natural tensor associativity and symmetry, and an additive equivalence Hom(K, RHom(L, M)) ≃+ Hom(K ⊗ᴸ L, M), natural in all three variables; the ring, module and derived-morphism universes are independent. For modules in the ring's universe, `DerivedHomData` adds natural comparisons of ⊗ᴸ with the total tensor complex when the second factor is K-flat, and of RHom with the Hom complex when the target is K-injective. On such representatives the inverse equivalence is the cochain tensor–Hom transpose, the symmetry of two K-flat factors is the Koszul-signed interchange, and `DerivedHomAdjunction.internalCurryMor` is chain evaluation. `derivedHomAdjunction` constructs such data by descending the tensor and Hom complexes and their adjunction through the homotopy category and localization, using K-flat resolutions and K-injective models; `derivedHomAdjunction_tensorAssoc_comparison` represents its associator by the associator of complexes.

`homComplex_isKInjective_of_kFlat`: for L K-flat and I K-injective, the Hom complex Hom^•(L, I) is K-injective. Currying turns a map from an acyclic complex A into a 0-cocycle on A ⊗ L, which K-injectivity of I makes a coboundary; inverse currying gives the null homotopy.

`derivedHomAdjunctionOverRing` is a `DerivedHomAdjunction` for modules in the universe `max u v`, obtained by transporting `derivedHomAdjunctionULift` along restriction of scalars for R ≃ ULift R (`uliftDerivedEquivalence`); `derivedHomModelIso` gives the transported K-injective Hom comparison.

`derivedHomCurrying` gives RHom(K, RHom(L, M)) ≅ RHom(K ⊗ᴸ L, M) for `derivedHomAdjunction`, contravariantly natural in K and L and covariantly in M. It is defined by cochain currying and the comparisons on triples with L K-flat, M K-injective and K arbitrary, and extended to all objects, which all have such representatives; through the tensor unit (`DerivedHomData.homZeroEquiv`) it recovers the adjunction equivalence. `exists_evaluationToIteratedDerivedHom` proves that a family RHom(L, M) ⊗ᴸ K ⟶ RHom(RHom(K, L), M), natural in all three variables, exists and agrees with chain evaluation for K K-flat and L, M K-injective. The witness `internalCurryMor` transposes the composite of reassociation, the symmetry and two evaluations. Both results use modules in the ring's universe.

For supplied `DerivedHomData`, `exists_distinguished_derivedHom` extends RHom(Z, E) ⟶ RHom(Y, E) ⟶ RHom(X, E) to a distinguished triangle when X ⟶ Y ⟶ Z ⟶ X⟦1⟧ is distinguished. Use a K-injective model for E and a degreewise split exact sequence presenting the triangle, then transport the resulting triangle. The conclusion supplies a connecting map, not a bundled shift structure.

The module docstring announces, under Tag 0A63, a separately stated form of the adjunction equivalence that is not in the file; the equivalence itself is the `homEquiv` field of each structure.

References: Stacks Tags [0A65](https://stacks.math.columbia.edu/tag/0A65) and [0A67](https://stacks.math.columbia.edu/tag/0A67).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A65](https://stacks.math.columbia.edu/tag/0A65) | `derivedHomCurrying` |  |
| [0A67](https://stacks.math.columbia.edu/tag/0A67) | `exists_evaluationToIteratedDerivedHom` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 7.4 | `derivedHomCurrying` | affine case, 1st iso |
| SGA | 7 VIII 1.1 | `derivedHomCurrying` | (1.1.2) in D(R) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 325 declarations of the source file 297 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
