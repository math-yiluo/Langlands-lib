# Bounding relative dimension from generic points of components

Module `StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_mem_irreducibleComponents` finds an irreducible component through any point of a topological space, by extending the irreducible closure of the point to a component.

For X locally of finite type over the base of a `ChowSituation`, suppose the relative dimension at the generic point of every irreducible component of X is the integer n. `relativeDimension_le_of_forall_genericPoint` shows that the relative dimension at every point of X is at most n. Universal catenarity and the base dimension function give a dimension function on X representing the relative dimension. Every point is a specialization of the generic point of a component containing it (a private lemma, `isGenericPoint_genericPoint_component`, says that this generic point is a generic point of the component), and the dimension function strictly decreases along a specialization between distinct points. The bound requires neither flatness nor integrality of X.

The module docstring also announces Stacks 0EPH, the formula f^* div_Y(g) = ∑ⱼ nⱼ iⱼ,* div_{Xⱼ}(g ∘ f|_{Xⱼ}) for a flat morphism f : X → Y of constant relative dimension and a nonzero rational function g on an integral Y, together with the length computations behind it; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/RationalEquivalence/FlatPullbackPrincipalDivisor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 3 are kept. The 39 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
