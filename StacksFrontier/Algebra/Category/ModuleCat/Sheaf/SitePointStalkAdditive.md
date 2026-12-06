# Composition of additive functors

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkAdditive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For preadditive categories, `Stacks.additive_comp` supplies an instance declaring F ⋙ G additive whenever both F and G are additive. The proof unfolds the map of the composite and uses preservation of addition by F and then by G.

The module docstring discusses stalk functors on a site, but the statement here is categorical and does not assert additivity of any particular stalk functor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SitePointStalkAdditive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.additive_colimitFunctor`, `Stacks.additive_presheafModuleFiber`, `Stacks.additive_pushforward_pi`, `Stacks.additive_sheafModuleFiber`, `Stacks.additive_sheafModuleFiberOfCommRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
