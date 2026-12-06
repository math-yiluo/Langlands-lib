# Coherence and finite type are local on a scheme

Module `StacksFrontier.AlgebraicGeometry.Modules.CoherentLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file transports finite type in both directions across the equivalence `overEquiv` between modules on the slice site over an open and modules on the open subscheme. It constructs a cover by finite generating families and proves that finite type is preserved by restriction along any open immersion (`isFiniteType_restrict`) and can be checked on an open cover (`isFiniteType_of_restrict`).

The property `KernelIsFiniteType` asks that the kernel of every map to a module from a finite free module be of finite type. The theorem `isCoherent_iff` characterizes coherence by finite type and the kernel condition on every open subscheme. To use the criterion locally, restriction along an open immersion preserves finite limits (`preservesFiniteLimits_restrictFunctor`), hence the relevant kernels, and the comparisons for iterated open restrictions identify the restricted free maps. This gives `isCoherent_restrict` and `isCoherent_of_restrict`: coherence passes to any open subscheme and glues along a family of opens with `iSup U = ⊤`. The statements that restriction preserves colimits and zero morphisms, listed in the module docstring, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/CoherentLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 26 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Modules.preservesColimits_restrictFunctor`, `AlgebraicGeometry.Modules.preservesZeroMorphisms_restrictFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
