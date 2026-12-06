# Compatible resolutions of the truncations `K.truncLE n` of a complex

Module `StacksFrontier.Algebra.Homology.DerivedCategory.UnboundedComplexes.TruncLEResolutions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be an abelian category, `P` a class of objects of `A` and `K` a possibly unbounded cochain complex. The file proves Stacks 06XX: the canonical truncations `K.truncLE n` admit resolutions by bounded above complexes with terms in `P`, compatible with the maps `K.truncLE n ⟶ K.truncLE (n+1)`. The tool is a twisted extension by a resolution of a mapping cone.

## Main result

`CochainComplex.exists_sequence_quasiIso_truncLE`. Assume `P` contains a zero object, is closed under binary biproducts, and every object of `A` is the target of an epimorphism from an object in `P`. Then there are complexes `Q n` (`n : ℕ`), quasi-isomorphisms `f n : Q n ⟶ K.truncLE n` and maps `g n : Q n ⟶ Q (n+1)` such that:

- each `f n` is degreewise an epimorphism;
- `Q n` is strictly `≤ n` and all its terms satisfy `P`;
- in each degree, `Q (n+1)` is isomorphic to `Q n ⊞ C` with `C` in `P`, the isomorphism carrying `g n` to the inclusion `biprod.inl`;
- the ladder commutes after composition with the canonical maps `K.truncLE n ⟶ K`.

## The gluing construction

For `h : Q ⟶ L` and `u : R ⟶ cone(h)`, `glue h u` is degreewise `Q ⊞ R`, with the biproduct differential corrected by the first component of `u` (`ent`). It comes with `glueIn`, `gluePr`, a degreewise splitting, and `glueDesc : glue h u ⟶ L` extending `h`. The main facts:

- `homOfDegreewiseSplit_glueSC`: the connecting map of the degreewise split sequence `0 ⟶ Q ⟶ glue h u ⟶ R ⟶ 0` is `u` followed by the connecting map of the cone triangle;
- `quasiIso_glueDesc`: if `u` is a quasi-isomorphism, so is `glueDesc h u`; `epi_glueDesc_f`: it is degreewise epi when `u` is.

## Proof

By induction on `n`. The first stage, and the resolution of the cone of the transition map `Q n ⟶ K.truncLE (n+1)`, come from the imported `CochainComplex.exists_quasiIso_prop`. The next stage is `glue h u`, so the split-injection clause holds on the nose.

## Watch for

- `P` is not assumed closed under isomorphisms, so the cokernel of `g n` appears as an object `C` in `P` with an isomorphism to a biproduct.
- Mathlib has no transition maps between the truncations; commutativity is stated through the maps into `K`.
- The ladder starts at `n = 0` and records the sharp bound `IsStrictlyLE n`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06XX](https://stacks.math.columbia.edu/tag/06XX) | `exists_sequence_quasiIso_truncLE` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 1.2.1 | `coneδ` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/UnboundedComplexes/TruncLEResolutions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 54 declarations of the source file 53 are kept. The 1 left out are not needed by the results for which the extract is made: `CochainComplex.glue_X`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
