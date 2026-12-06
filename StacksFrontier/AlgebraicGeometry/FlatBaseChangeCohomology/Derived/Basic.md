# The derived base-change comparison for an affine morphism

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Derived.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`schemeModuleBaseChange` is the ordinary base-change map of a commutative square of schemes, and `schemeBaseChange` is the derived comparison `g^* Rf_* ⟶ Rf'_* g'^*` on bounded-below derived categories, defined when g and g' are flat. `preservesFiniteLimits_pullback` obtains exactness on the left from flatness, and `isIso_pullbackUnit` shows the derived unit of flat pullback is invertible. `moduleBaseChange_eq` identifies the ordinary mate with the canonical scheme-module base-change transformation; `natTransCommShift_schemeBaseChange` gives compatibility with shifts for the derived comparison.

For a cartesian square `IsPullback g' f' f g` with g and g' flat (both as instance arguments) and `f : X ⟶ S` affine, `isIso_schemeBaseChange_of_isAffineHom` shows the comparison is invertible on a quasi-coherent module placed in degree zero. Affine acyclicity of the module and its pullback computes the two derived pushforwards without resolution corrections. In degree zero the ordinary flat base-change comparison is invertible, and outside degree zero the input single complexes have zero terms. This is the affine case at a module, not a claim for arbitrary derived objects.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FlatBaseChangeDerived.enoughInjectivesModules`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
