# Monoidal transport and comparison of total complexes

Module `StacksFrontier.Homology.Tor.DerivedTensorUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F G : C₁ ⥤ C₂ ⥤ D` be curried bifunctors preserving zero morphisms in both variables, with `D` preadditive. For ℤ-indexed cochain complexes `K`, `L` and a natural isomorphism `e : F ≅ G`, `mapBifunctorHomologicalComplexIso` compares the associated bicomplexes and `mapBifunctorIso` compares their total complexes when both totalizations exist. By `ι_mapBifunctorIso_hom`, the total comparison on the `(i, j)`-summand in degree `i + j` is the component of `e` at `(Kⁱ, Lʲ)`. The comparison is natural in both complexes (`mapBifunctorIso_hom_naturality`). The proof checks the differentials by naturality and then tests maps on the coproduct inclusions.

For a commutative ring `A` in universe `u`, `canonicalDerivedMonoidalStructure` transports the monoidal structure over the lifted ring to the derived category of `A`-modules in universe `max u v` along the scalar equivalence; it is a definition, not an instance. Separately, `monoidalUnitIsoSingleFunctorObj` identifies the unit of the original, same-universe monoidal structure with the ring in degree zero ([Stacks, Tag 0FNQ](https://stacks.math.columbia.edu/tag/0FNQ)), using the tensor comparison and unitors.

The module docstring also announces the transported derived tensor bifunctor with its K-flat comparison and exactness, the identification of the transported tensor and unit, and the comparisons under restriction of scalars, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/DerivedTensorUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 51 declarations of the source file 6 are kept. The 45 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
