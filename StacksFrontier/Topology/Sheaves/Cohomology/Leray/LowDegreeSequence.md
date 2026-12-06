# The first Leray edge map for abelian sheaves

Module `StacksFrontier.Topology.Sheaves.Cohomology.Leray.LowDegreeSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in `TopCat.{u}`. Sheaves of abelian groups on X are taken with coefficients in `AddCommGrpCat.{max u v}`, a universe that may be larger than that of the space. There `abelianSheafHasSheafify` gives sheafification, and the instance `abelianSheafEnoughInjectives` says that these sheaves have enough injectives (Tag 01DG). `abelianSections X U` is the sections functor Γ(U, -) and `abelianPushforward f` the direct image f_* along a continuous map f : X ⟶ Y, both additive; `abelianCohomology X U n` is Hⁿ(U, -), the n-th right derived functor of Γ(U, -) on sheaves with coefficients in `AddCommGrpCat.{max u v}`.

## Main definitions and results

- `abelianEdgeMap f n`: the natural transformation Hⁿ(Y, f_* -) ⟶ Hⁿ(X, -). It is the edge morphism `Stacks.Cohomology.RightDerivedEdge.edge` of the composite of f_* and Γ(Y, -), which is Γ(X, -) by definition.
- `abelianEdgeMap_injective`: for every abelian sheaf F on X, the degree-one map H¹(Y, f_* F) ⟶ H¹(X, F) is injective. This is the general fact that the degree-one edge morphism of such a composite is a monomorphism (`Stacks.Cohomology.RightDerivedCoEdge.mono_edge_app_one`), read in abelian groups.
- `abelianPushforward_preservesInjectiveObjects`: f_* preserves injective objects when the coefficients are in the universe u of the space.

## Watch for

The edge map and its injectivity take as an instance hypothesis that f_* preserves injective objects at coefficients `AddCommGrpCat.{max u v}`; the file supplies this only when that universe is u, so for larger coefficient universes it remains a hypothesis. The module docstrings announce the five-term sequence of Tag 01F2, a second edge map, exactness and a local vanishing criterion; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01DG](https://stacks.math.columbia.edu/tag/01DG) | `abelianSheafEnoughInjectives` | enough injectives |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 II 6.9 | `abelianSheafEnoughInjectives` | site of opens of a space |
| SGA | 4 V 0.1.1 | `abelianSheafEnoughInjectives` | sheaves on a space |
| SGA | 3 XXIV 8.5 | `abelianEdgeMap_injective` | injectivity on H¹ |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Leray/LowDegreeSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 10 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
