# Functoriality of internal Hom in the target

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomVariance`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a sheaf of commutative rings on a site and suppose forgetting commutativity gives a sheaf of rings. For a fixed module sheaf `F`, `Stacks.SheafOfModules.InternalHom.internalHomSecondFunctor` sends `G` to the internal Hom of module presheaves, equipped with its sheaf property because `G` is a sheaf. It acts on a map `G ⟶ G'` by postcomposition on local morphisms, with identity and composition checked on the underlying presheaves. It is an endofunctor of sheaves of modules in the universe `max u v w m`, with `u`, `v` the site universes and `w` the ring universe. The module docstring also announces that this functor preserves arbitrary limits (Tag 03EN); that is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InternalHomVariance.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.InternalHom.internalHomSecondFunctor_preservesLimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
