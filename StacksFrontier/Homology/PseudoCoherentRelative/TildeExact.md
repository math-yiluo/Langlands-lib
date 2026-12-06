# Exactness of the affine associated-sheaf functor

Module `StacksFrontier.Homology.PseudoCoherentRelative.TildeExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring. `preservesFiniteColimits_tildeFunctor`: the functor `tilde.functor R`, M ↦ M^~ from `R`-modules to `𝒪_{Spec R}`-modules, preserves finite colimits, being a left adjoint. With Mathlib's `AlgebraicGeometry.tilde.preservesFiniteLimits`, this gives `tildeFunctor_preservesHomology`: M ↦ M^~ is exact, in the form of preservation of homology (Stacks 01HV).

`preservesFiniteLimits_restrictFunctor`: for an open immersion of schemes `f`, restriction of modules along `f` preserves finite limits; on underlying presheaves it is precomposition with the functor on opens, and the forgetful functor to presheaves preserves and reflects finite limits.

The module docstring also announces the computation of sections over standard opens, the kernel comparison and the quasi-coherence of kernels, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01HV](https://stacks.math.columbia.edu/tag/01HV) | `AlgebraicGeometry.tilde.preservesFiniteLimits` | tilde_exact: left exactness |
| [01HV](https://stacks.math.columbia.edu/tag/01HV) | `Stacks.AffineTilde.tildeFunctor_preservesHomology` | tilde_exact: exactness as preservation of homology |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherentRelative/TildeExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 3 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
