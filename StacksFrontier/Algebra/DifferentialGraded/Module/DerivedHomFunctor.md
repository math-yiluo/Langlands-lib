# The derived Hom functor and its regular-bimodule case

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A and B over a commutative ring, all in one universe, and a DG (A,B)-bimodule N, `DifferentialGradedModule.derivedHomData` gives RHom(N,−) : D(B) → D(A) with no hypothesis (Tag 09LI). It uses property (I) resolutions: `exists_quasiIso_rightOrthogonal_acyclic_of_propertyI_resolutions` turns quasi-isomorphisms into modules with a property (I) filtration into quasi-isomorphisms into modules right orthogonal to the acyclics. `DerivedHomData.ofPropertyIResolutions` takes such resolutions as an input, whereas `derivedHomData` applies their existence theorem.

If internal Hom followed by target localization already inverts quasi-isomorphisms, `DerivedHomData.ofInverts` instead descends it directly. `functorIsoOfFactorization` identifies any named factorization with the derived functor by uniqueness of the right derived functor. For φ : A → B, `regularHomFactorization` shows that internal Hom out of the regular bimodule B followed by localization is isomorphic to localization followed by derived restriction of scalars along φ. `DerivedHomData.functorIsoDerivedRestriction` therefore identifies RHom(B,−) with derived restriction, for any derived Hom datum. The module docstring also describes a canonical isomorphism between the functors of two derived Hom data and a datum for the regular bimodule built with `ofInverts`; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LI](https://stacks.math.columbia.edu/tag/09LI) | `derivedHomData` |  |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `regularHomFactorization` | the factorization of derived Hom out of the regular bimodule |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `functorIsoDerivedRestriction` | RHom(B, -) is restriction of scalars, for any derived Hom datum |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHomFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.DerivedHomData.functorIso`, `DifferentialGradedModule.DerivedHomData.regular`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
