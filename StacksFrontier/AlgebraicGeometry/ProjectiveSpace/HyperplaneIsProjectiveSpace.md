# Pullback of twists along a surjective graded map

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneIsProjectiveSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `ψ : S ⟶ B` be a surjective map of nonnegatively graded commutative rings that preserves degrees. Assume the irrelevant ideal of B is contained in the mapped irrelevant ideal of S, and S is generated over `S₀` by `S₁`. For every integer n, `nonempty_pullbackTwist_projMap` gives an isomorphism between the pullback of `𝒪_Proj(S)(n)` along `Proj B ⟶ Proj S` and `𝒪_Proj(B)(n)`.

Surjectivity makes the open domain of the Proj map the whole source, and degree-one generation makes the twist comparison on that domain invertible. Pullback composition and identity isomorphisms then identify it with the comparison on the whole source. The conclusion is existence of a twist isomorphism, not a hyperplane identification: the module docstring announces that a hyperplane of `ℙⁿ_k` is isomorphic to `ℙ^{n-1}_k`, together with the kernel and zero-scheme results leading to it, and those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/HyperplaneIsProjectiveSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
