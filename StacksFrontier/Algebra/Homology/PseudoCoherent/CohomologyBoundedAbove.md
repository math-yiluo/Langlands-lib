# A cohomology criterion for pseudo-coherence

Module `StacksFrontier.Algebra.Homology.PseudoCoherent.CohomologyBoundedAbove`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `E` belong to the derived category of modules on a ringed space `X`. Suppose `E` has a **global** upper cohomological bound `b`. If for every `i ≥ m` the cohomology sheaf `Hⁱ(E)`, placed in degree zero, is `(m - i)`-pseudo-coherent, then `E` is `m`-pseudo-coherent. This is `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_isLE_homology`, the globally bounded-above case of [Stacks Project, Tag 09V8](https://stacks.math.columbia.edu/tag/09V8).

The proof is an induction on the number of degrees at least `m` in which `E` may have cohomology: the triangle `τ^{<d}E ⟶ E ⟶ τ^{≥d}E` for the top such degree `d` has third term concentrated in degree `d`, with cohomology `Hᵈ(E)`, and first term covered by the induction. These terms give the middle object by the distinguished-triangle closure result of [Tag 08CD](https://stacks.math.columbia.edu/tag/08CD). The separate truncation lemma `DerivedCategory.isLE_truncGE_obj` works in any abelian category with a derived category: if `E` is bounded above by `n`, the truncation at degrees at least `n` still has that upper bound.

The file also defines the weaker local upper boundedness condition `IsLocallyBoundedAbove` and gives the comparison `derivedRestrictHomologyIso`, `Hⁱ(E|_U) ≅ Hⁱ(E)|_U`, from exactness of restriction to an open subspace. The criterion assuming only local upper boundedness, which the module docstring announces as Tag 09V8 itself, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/PseudoCoherent/CohomologyBoundedAbove.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_homology`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
