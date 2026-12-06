# Higher direct images commute with restriction to an open

Module `StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.LocalizationIsomorphisms`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces in `RingedSpace.{u, u}`, V an open of Y, U = f⁻¹V and f|_U : U ⟶ V the restricted morphism. `higherDirectImageRestrictIso p` is the natural isomorphism of functors on 𝒪_X-modules

  Rᵖ(f|_U)_*(ℱ|_U) ≅ (Rᵖf_*ℱ)|_V,

the statement on higher direct images of Tag 01E5.

The key input is Tag 01E1: restriction of sheaves of modules to an open subspace preserves injective objects. `jStar_preservesInjectiveObjects` and `jStar_injective_obj` prove it for modules over a sheaf of (not necessarily commutative) rings on a topological space, as the right adjoint of extension by zero j_!, which preserves monomorphisms; the instance `moduleRestriction_preservesInjectiveObjects` is the form for a ringed space. The instance `moduleRestriction_preservesFiniteColimits` records that restriction preserves finite colimits, being a left adjoint.

The isomorphism is defined by cases on p. `higherDirectImageRestrictIsoSucc` composes `rightDerivedPushforwardRestrictIso`, which uses exactness of restriction to V, with `Stacks.Cohomology.CompositeRightDerived.compRightDerivedNatIso` for the composite ℱ ↦ (f|_U)_*(ℱ|_U), which uses that restriction to U is exact and preserves injectives; it is used in positive degree. In degree 0, `higherDirectImageRestrictIsoZero` is the comparison `modulePushforwardRestrictIso` before deriving, read through the identifications R⁰f_* ≅ f_* and R⁰(f|_U)_* ≅ (f|_U)_*.

The module docstring also announces the isomorphism for derived pushforward on bounded below derived categories and compatibility statements for both isomorphisms; the file contains none of them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01E5](https://stacks.math.columbia.edu/tag/01E5) | `higherDirectImageRestrictIso` | higher direct images |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 5.1 | `higherDirectImageRestrictIso` | Clause 3, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/LocalizationIsomorphisms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 7 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.HigherDirectImage.derivedPushforwardPlusRestrictIso`, `Stacks.Cohomology.HigherDirectImage.derivedPushforwardPlusRestrictIso_unit_compatibility`, `Stacks.Cohomology.HigherDirectImage.higherDirectImageRestrictIso_zero_compatibility`, `Stacks.Cohomology.HigherDirectImage.isRightDerivedFunctor_successiveUnit_of_isIso_app_map`, `Stacks.Cohomology.HigherDirectImage.isRightDerivedFunctor_successiveUnit_of_isIso_unit`, `Stacks.Cohomology.HigherDirectImage.isRightDerivedFunctor_successiveUnit_of_preservesInjectiveObjects`, `Stacks.Cohomology.HigherDirectImage.modulePushforwardRestrictHomotopyIso`, `Stacks.Cohomology.HigherDirectImage.successiveRightDerivedFunctorPlusUnit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
