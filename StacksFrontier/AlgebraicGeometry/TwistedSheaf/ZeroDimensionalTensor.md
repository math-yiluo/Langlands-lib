# An invertible twist on zero-dimensional support

Module `StacksFrontier.AlgebraicGeometry.TwistedSheaf.ZeroDimensionalTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be locally Noetherian, G a coherent 𝒪_X-module whose support has topological Krull dimension at most zero, and M invertible. `nonempty_tensorModulesIso_of_topologicalKrullDim_supp_le_zero` gives G ⊗ M ≅ G (Tag 0AYT at rank one); `tensorModules` is the tensor product of sheaves of modules written at the type `X.Modules`.

`exists_germ_basis_of_isInvertible` chooses a section near each point whose germ is a basis of the stalk of M there, using an inverse tensor pairing. Each point x of the support has a neighbourhood meeting the support only in x; intersected with the opens carrying the basis sections, these, together with the complement of the support, cover X. `tmulSection` is the map s ↦ s ⊗ a on sections for the chosen section a (zero on the complement); `exists_hom_app_eq_tmulSection` glues those maps because the distinct overlaps avoid the support and the tensor sheaf vanishes there.

`tensorStalkIso_stalkMapL_eq` identifies each local multiplication with tensoring by the corresponding germ. `bijective_stalkMapL_of_germ_basis` uses the rank-one basis on the support, and `bijective_stalkMapL_of_subsingleton` uses vanishing off it. So the glued morphism G ⟶ G ⊗ M is an isomorphism, and its inverse is the stated one; it depends on the chosen sections. The module docstring also announces two consequences for the induction of Tag 0BEM (`hbase` and Tag 0BEM from `hstep`); those are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistedSheaf/ZeroDimensionalTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 19 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_hstep`, `AlgebraicGeometry.tensorInvertibleIso_of_natDimSupp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
