# Finite-type relative spectra from quasi-coherent algebras

Module `StacksFrontier.AlgebraicGeometry.FiniteTypeDominating.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemma `finiteType_presheaf_map` shows that restriction of sections between nested affine opens is a finite-type ring map. If an affine morphism has finite-type direct image algebra, `locallyOfFiniteType_of_isFiniteType_pushforwardAlgebra` deduces local finite type of the morphism by the affine section-ring criterion.

For a quasi-coherent algebra sheaf A on X, `relativeSpecOver` packages its relative spectrum as an object over X, and `relativeSpecOverIso` identifies the direct image algebra with A. Its structure morphism is affine, and `locallyOfFiniteType_relativeSpecOver` makes it locally of finite type if A is of finite type. The converse of the finite-type criterion above, the fibre product of two relative spectra, the dominating algebra sheaf and the filteredness of finite-type subalgebras announced in the module docstring are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 4.2 | `relativeSpecOver` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteTypeDominating/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 6 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
