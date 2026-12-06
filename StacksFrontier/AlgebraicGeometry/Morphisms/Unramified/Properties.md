# Unramified morphisms as formally unramified morphisms locally of finite type

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ S, `AlgebraicGeometry.unramified_iff_locallyOfFiniteType_and_formallyUnramified` identifies `Unramified f` with the conjunction of `LocallyOfFiniteType f` and `FormallyUnramified f`. The proof uses `unramified_tfae` to check the condition on affine section maps Γ(S,V) → Γ(X,U) for U ⊆ f⁻¹(V), then splits algebraic unramifiedness on each map into finite type and formal unramifiedness.

`AlgebraicGeometry.locallyOfFiniteType_of_unramified` and `AlgebraicGeometry.locallyQuasiFinite_of_unramified` are instances. At each source point the affine chart witnessing unramifiedness supplies a finite-type algebra, respectively a quasi-finite algebra, and the local affine criteria give the corresponding morphism properties. The quasi-finiteness result is global local quasi-finiteness, not the pointwise implication from unramifiedness at a specified point. The module docstring also announces a G-unramified analogue, permanence results and residue field statements; the file does not hold them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02V5](https://stacks.math.columbia.edu/tag/02V5) | `locallyOfFiniteType_of_unramified` | local finite-type part of the global consequence |
| [02V5](https://stacks.math.columbia.edu/tag/02V5) | `locallyQuasiFinite_of_unramified` | fiber-isolation part of the global consequence |
| [02HE](https://stacks.math.columbia.edu/tag/02HE) | `unramified_iff_locallyOfFiniteType_and_formallyUnramified` | unramified case |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.4.3 | `locallyQuasiFinite_of_unramified` |  |
| EGA | IV 17.4.1.2 | `unramified_iff_locallyOfFiniteType_and_formallyUnramified` | a) formally unramified |
| EGA | IV 17.4.2 | `unramified_iff_locallyOfFiniteType_and_formallyUnramified` | a) ⇔ e) |
| EGA | IV 17.4.1 | `unramified_iff_locallyOfFiniteType_and_formallyUnramified` | a) <=> e) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/Properties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 5 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 17 others belong to declarations left out.
