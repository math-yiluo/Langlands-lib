# Restriction of modules along an open immersion of ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.RelativeMayerVietoris.ShortComplexOfDirectImages`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z → X be an open immersion of ringed spaces (one universe throughout). The file gives a concrete model of the pullback i^* of 𝒪_X-modules.

- `immImage i` is the image of i as an open subset of X. `immOpensFunctor i` sends an open W of Z to i(W); it is continuous for the open-set topologies, and `immOpensAdjunction i` is its adjunction with taking preimages.
- `invAppNatTrans i` packages the isomorphisms 𝒪_Z(W) ≅ 𝒪_X(i(W)), and `immStructureSheafHom i` is the resulting map of sheaves of rings.
- `immRestrict i` is pushforward of modules along `immOpensFunctor i`: the sections of its value at ℳ over W are the sections of ℳ over i(W).
- `immRestrictAdjunction i`: `immRestrict i` is left adjoint to i_*. The lemmas `immCounitCondition` and `immUnitCondition` check the two compatibilities with the structure sheaves that this adjunction needs.
- `immRestrictIsoPullback i`: `immRestrict i ≅ i^*`, by uniqueness of left adjoints.
- `immRestrict i` is a right adjoint and preserves finite limits; through the isomorphism, `modulePullback_preservesFiniteLimits_of_isOpenImmersion` shows that i^* preserves finite limits.

`pushforwardCompIso` and `pullbackCompIso` restate the composition isomorphisms (f ≫ g)_* ≅ f_* ⋙ g_* and (f ≫ g)^* ≅ g^* ⋙ f^*.

The module docstring describes the Mayer–Vietoris short complex of direct-image functors of Tag 01EC and its maps on sections; the file holds none of it, only the restriction along an open immersion above.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.2.6 | `pushforwardCompIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/ShortComplexOfDirectImages.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 16 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
