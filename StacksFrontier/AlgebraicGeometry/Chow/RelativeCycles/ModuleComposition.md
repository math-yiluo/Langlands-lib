# Topological dimension bounded by delta-dimension over a Jacobson base

Module `StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.ModuleComposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be a `ChowSituation` whose base is a Jacobson space and whose dimension function vanishes at every closed point. For a morphism `X ⟶ C.S` locally of finite type and a natural number n, `topologicalKrullDim_le_of_schemeDeltaDimension_le` shows that if the delta-dimension of X is at most n, then the topological Krull dimension of X is at most n; this is Stacks 02QO read as a bound on the topological dimension.

A private lemma, `topologicalKrullDim_le_of_forall_irreducibleComponents`, reduces the statement to the irreducible components: the dimension of a topological space is at most any bound satisfied by the dimensions of all its irreducible components, because every irreducible closed subset lies in a component and its height is at most the dimension of that component. For a component W, give it the reduced closed subscheme structure (the vanishing ideal of W); that subscheme is integral, and its generic point maps to the generic point of W. The delta-dimension of W is the relative dimension there, hence at most n, and by Stacks 02QO under the Jacobson hypotheses this relative dimension is nonnegative and its natural-number truncation is the topological dimension of the subscheme, which is homeomorphic to W. X itself need not be reduced or irreducible.

The module docstring also announces Stacks 0H6L, the composition [F/X/Y]ᵣ ∘ [G/Y/S]ₑ = [F ⊗ f^*G/X/S]ᵣ₊ₑ of the families of cycles attached to two modules when F is flat over Y, with the flatness, finiteness, tensor-product and support-dimension results used for it; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/ModuleComposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 2 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
