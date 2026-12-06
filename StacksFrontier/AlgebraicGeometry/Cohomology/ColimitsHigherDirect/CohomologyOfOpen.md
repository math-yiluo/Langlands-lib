# Cohomology over an open and on the open subspace

Module `StacksFrontier.AlgebraicGeometry.Cohomology.ColimitsHigherDirect.CohomologyOfOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a sheafed space in rings and `U` an open of `X`. For a sheaf of modules on `X`, `sectionsNatIso` identifies the sections over `U` with the global sections of the restriction to `U`, naturally in the sheaf, as abelian groups.

The isomorphism `cohomologyOverNatIsoRestriction` identifies the corresponding right derived functors in each degree `p : ℕ`: the `p`-th right derived functor of sections over `U`, forgotten to abelian groups, is restriction `restMod X U` followed by the `p`-th right derived functor of global sections on `U`. Restriction to the open is a left adjoint and a right adjoint, hence exact, and preserves injectives, so the right derived functor of the composite is restriction followed by the derived functor on the open. The local instance `sheafOfModulesEnoughInjectives` gives enough injectives in sheaves of modules over a sheaf of rings on a space, from the Grothendieck abelian structure; two further local instances make evaluation additive.

The module docstring also announces a version of this comparison before forgetting the module structure, and a lemma identifying the open spelled through the open embedding with `U`; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01E1](https://stacks.math.columbia.edu/tag/01E1) | `cohomologyOverNatIsoRestriction` | cohomology_of_open |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 6.2 | `sheafOfModulesEnoughInjectives` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/ColimitsHigherDirect/CohomologyOfOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.cohomologyOverModuleNatIsoRestriction`, `AlgebraicGeometry.jFun_obj_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
