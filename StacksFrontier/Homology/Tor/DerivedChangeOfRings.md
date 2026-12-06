# Derived tensor product across a ring map

Module `StacksFrontier.Homology.Tor.DerivedChangeOfRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism f from a commutative ring R to a commutative ring A and a ℤ-indexed cochain complex N of A-modules, the file constructs the exact functor D(R) → D(A) given by derived tensoring over R with N. This functor factors as derived extension of scalars along f followed by derived tensoring over A with N.

In `CochainComplex.DerivedTensor`, the structure `DerivedTensorChangeOfRings f N` packages the direct A-valued tensor functor on complexes, the three derived functors `F`, `B`, `G`, their counits with their left-derived universal properties, the shift compatibility and triangulatedness of `F`, invertibility of the counit of `F` on K-flat complexes, and the change-of-rings isomorphism `F ≅ B ⋙ G` compatible with the counits. At the complex level, `directTensorUnderlying` identifies the underlying R-complex with the ordinary tensor total over R, and `directTensorComparison` compares the A-valued construction to ordinary extension of scalars followed by tensoring over A. `canonicalDerivedTensorChangeOfRings` (Tag 06Y6) constructs the bundle for every f and N, and `exists_derived_tensor_change_of_rings` states its existence in terms of the individual functors and comparisons.

A cochain map of right factors induces `DerivedTensorChangeOfRings.map`, characterized by compatibility with the counits (`map_fac`). `directCounit` is again a left-derived counit.

For a functor on R-complexes that descends to the homotopy category, `KFlatDerived.isLeftDerivedFunctor_of_isIso_on_kFlat` recognizes a derived functor from a counit invertible on K-flat complexes. The converse `KFlatDerived.isIso_app_of_kFlat` assumes that the descended functor inverts quasi-isomorphisms between K-flat complexes. `KFlatDerived.quasiIso_extendScalars_map_of_kFlat` shows that extension of scalars preserves quasi-isomorphisms between K-flat complexes; hence `KFlatDerived.isIso_extensionCounit_app_of_kFlat` computes any derived extension of scalars on K-flat inputs, and `KFlatDerived.isLeftDerivedFunctor_extension_postcomp` shows that its universal property survives arbitrary postcomposition with the whiskered counit.

K-flat resolutions (`exists_kFlat_resolution_homotopy`) supply the universal properties, and replacing N by a K-flat resolution gives triangulatedness of derived tensoring over A, which passes to the composite. The ordinary comparison on underlying R-complexes uses the degreewise projection formula and the signed interchange of tensor factors.

The ring universes are independent. The complexes use one module universe at least as large as both. The derived categories are supplied through `HasDerivedCategory` instances.

The module docstring announces a unique counit-compatible isomorphism between two bundles and says the compatibility determines the change-of-rings isomorphism uniquely; these uniqueness results are not in the file.

The file also cites Tag 06Y5. The table of references below identifies preservation of quasi-isomorphisms between K-flat complexes by scalar extension as a special case of EGA III 6.10.3, part (ii).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06Y6](https://stacks.math.columbia.edu/tag/06Y6) | `canonicalDerivedTensorChangeOfRings` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 6.10.3 | `quasiIso_extendScalars_map_of_kFlat` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/DerivedChangeOfRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 69 declarations of the source file 55 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
