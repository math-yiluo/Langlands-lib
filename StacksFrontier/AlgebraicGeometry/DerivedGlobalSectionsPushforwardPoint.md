# Derived global sections over a base with exact sections

Module `StacksFrontier.AlgebraicGeometry.DerivedGlobalSectionsPushforwardPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If the functor of `A`-linear global sections on `Spec A` is exact, `derivedGlobalSectionsOverIsoDerivedPushforwardOfExact` identifies the derived global sections of any scheme over `Spec A` with its derived pushforward followed by derived global sections on the base. The finite-colimit preservation hypothesis expresses the remaining half of exactness, since global sections is left exact. Under it the base derived-global-sections unit is invertible on every complex (`isIso_derivedGlobalSectionsOverUnit_app_of_exact`), so the criterion for invertibility of the Leray comparison applies without a hypothesis on the morphism (`isIso_baseLerayComparison_of_exact`).

For a field `k`, `derivedGlobalSectionsOverIsoDerivedPushforwardOfField` proves this without an exactness assumption: `Spec k` has one point. On a nonempty open with at most one point, an epimorphism of sheaves of modules is surjective on sections, since a local lift at the unique point is a lift on the whole open (`preservesEpimorphisms_evaluation_of_subsingleton`, for any sheaf of rings on a topological space). Evaluation then preserves finite colimits (`preservesFiniteColimits_evaluation_of_subsingleton`), and `preservesFiniteColimits_globalSectionsOver_id` gives the required exactness whenever `Spec A` is a single point, in particular for `Spec k`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedGlobalSectionsPushforwardPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
