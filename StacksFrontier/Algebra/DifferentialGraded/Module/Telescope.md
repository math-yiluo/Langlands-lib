# The telescope of a property (P) filtration

Module `StacksFrontier.Algebra.DifferentialGraded.Module.Telescope`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let P be a right DG module over a DG algebra over a commutative ring, with ring, algebra and modules in one universe, equipped with `PropertyPFiltration P`. The theorem `DifferentialGradedModule.exists_telescope_of_propertyPFiltration` (Tag 09KL) gives a coproduct S of its stages Fᵢ with inclusions jᵢ, and an admissible short exact sequence S → S → P. The first map sends jᵢ(x) to jᵢ(x) − jᵢ₊₁(inclᵢ(x)); the second sends jᵢ(x) to the image of x in P. The theorem specifies S by its universal property and the arrows by these formulas. It replaces each stage by the range of its embedding, applies the telescope theorem `Stacks.DifferentialGraded.DGModule.admissible_ses_of_propertyP` for the resulting unbundled submodule filtration, and transports exactness and graded splittings back. The filtration is an input.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/Telescope.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
