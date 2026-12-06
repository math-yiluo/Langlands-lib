# Factoring through the blowup of an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Blowup.Existence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I ⊆ R` be an ideal and `φ : R →+* B` a ring map with `I.map φ = (b)` for a nonzerodivisor `b`. `reesDivide` is a ring map from the Rees algebra `reesAlgebra I` to `B` sending `x ∈ Iⁿ` in degree `n` to the unique `c` with `bⁿ c = φ x` (`pow_mul_reesDivide_monomial`); in degree zero it is `φ` (`reesDivide_algebraMap`). It is built inside `B[1/b]`: `reesEval` evaluates a polynomial at `1/b` with coefficients carried along `φ`, `reesAlgebra_le_reesDivisible` shows, on the degree-one generators, that every element of the Rees algebra takes a value in `B`, and `B → B[1/b]` is injective because `b` is regular. By `map_reesDivide_irrelevant_eq_top` the image of the irrelevant ideal is the unit ideal, since the images of the degree-one elements `reesDegOne` generate it.

For `B = Γ(X, ⊤)`, `toBlowUpSpec` is the morphism `X ⟶ blowUpSpec I` that `Proj.fromOfGlobalSections` gives for this ring map, and `toBlowUpSpec_toSpec` shows that it lies over `Spec R`. `exists_hom_toSpec`: a morphism `f : X ⟶ Spec R` such that `I` generates in `Γ(X, ⊤)` the principal ideal of a nonzerodivisor factors through `toSpec I`. This is the existence half of Tag 0806 only for the blowup of an affine scheme and a globally principal inverse image of the centre.

`exists_hom_of_isOpenCover` is a gluing criterion. Let `b : S' ⟶ S` be separated and an isomorphism over an open `V`, and let `f : T ⟶ S` be such that the inverse image of `V` is scheme-theoretically dense in every scheme mapping to `T` by an open immersion. Then lifts of `f` through `b` on the members of an open cover of `T` glue to a lift on `T`; they agree on overlaps by the uniqueness half of Tag 0806.

The module docstring also announces the uniqueness of ring maps out of the Rees algebra, the case of a principal centre and the local form of the existence statement; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Existence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 22 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Blowup.eq_reesDivide`, `Stacks.Blowup.exists_hom_toSpec_of_isOpenCover`, `Stacks.Blowup.exists_hom_toSpec_span_singleton`, `Stacks.Blowup.mem_reesDivisible_iff`, `Stacks.Blowup.reesHom_ext`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
