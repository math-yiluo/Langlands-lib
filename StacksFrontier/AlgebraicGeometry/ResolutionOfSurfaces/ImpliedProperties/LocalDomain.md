# The integral closure of a local domain with a regular alteration

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ImpliedProperties.LocalDomain`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian local domain A admitting a regular alteration of Spec A, `module_finite_integralClosure_of_regular_alteration` proves that the integral closure in Frac A is finite over A. The ring of global sections of the alteration is a finite integrally closed domain with an injective map from A. The integral closure maps injectively into it (`integralClosureToIntegrallyClosed`, `integralClosureToIntegrallyClosed_injective`, for any integrally closed domain integral over A with injective structure map): pass to fraction fields and use integral closedness to land in the given domain. Module finiteness follows by the Noetherian submodule property.

`isNormalRing_adicCompletion_integralClosure_of_regular_alteration` proves normality of the completion of this integral closure at the extension of the maximal ideal of A. Flat base change identifies the completed-base algebra of sections with the sections of the base-changed alteration; regularity of that scheme makes its section ring normal. The argument transfers normality to the completed integral closure using finite-module completion and the integral-closure comparison. These are parts (2) and (3) of Tag 0BGI; the conclusion in part (3) is normality of a ring, not an assertion that this completion is a domain.

The module docstring also announces regularity of A after inverting one nonzero element and regularity of the generic formal fibre; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BGI](https://stacks.math.columbia.edu/tag/0BGI) | `module_finite_integralClosure_of_regular_alteration` | part (2) |
| [0BGI](https://stacks.math.columbia.edu/tag/0BGI) | `isNormalRing_adicCompletion_integralClosure_of_regular_alteration` | part (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.2.5 | `finite_irreducibleComponents_of_isLocallyNoetherian` | special case |
| EGA | I 7.3.3 | `finite_irreducibleComponents_of_isLocallyNoetherian` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/ImpliedProperties/LocalDomain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 13 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsRegular.of_iso`, `AlgebraicGeometry.exists_isRegularRing_localizationAway_of_isRegular_opens`, `AlgebraicGeometry.exists_isRegularRing_localizationAway_of_regular_alteration`, `AlgebraicGeometry.isRegularRing_genericFormalFibre_of_regular_alteration`, `AlgebraicGeometry.isRegularRing_of_isRegular_spec`, `isRegularRing_tensorProduct_fractionRing_of_baseChange`, `nontrivial_tensorProduct_fractionRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
