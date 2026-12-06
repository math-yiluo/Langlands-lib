# Relative generation and fixing sections of twists

Module `StacksFrontier.AlgebraicGeometry.RelativeTwistRigidity.Criterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded ring homomorphism `ψ : ℬ →+*ᵍ 𝒜` and a family α of endomorphisms of the twisting sheaves 𝒪(n) on Proj 𝒜, `FixesResDegreeSections ψ α` says α fixes the homogeneous global sections attached to images of homogeneous elements of ℬ. `fixes_of_eq_res` applies the hypothesis when a given homogeneous element is identified with such an image. `Generates ψ` requires every a ∈ 𝒜_k to become such an image after multiplication by the image of a degree-zero element of ℬ avoiding the prime of any prescribed point of Proj 𝒜. The multiplier may vary by point.

`app_eq_self_of_values_mkOne'` fixes a section of 𝒪(m) on an open W, for `(N : ℤ) = m`, when its pointwise values are a/1 for some a ∈ 𝒜_N whose global degree-N section is fixed by α. It identifies the given section with the restriction of that global section and uses naturality.

The module docstring also announces relative rigidity (a multiplicative family satisfying the relative fixing hypothesis for a generating ψ is the identity) and the lemmas leading to it; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeTwistRigidity/Criterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 4 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeTwistRigidity.app_degreeSection_apply`, `Stacks.AlgebraicGeometry.RelativeTwistRigidity.eq_id`, `Stacks.AlgebraicGeometry.RelativeTwistRigidity.eq_of_mul_mkOne_eq`, `Stacks.AlgebraicGeometry.RelativeTwistRigidity.fixesDegreeSections`, `Stacks.AlgebraicGeometry.RelativeTwistRigidity.fixesDegreeSections_of_apply`, `Stacks.AlgebraicGeometry.RelativeTwistRigidity.fixesDegreeSections_of_forall_point`, `Stacks.AlgebraicGeometry.RelativeTwistRigidity.mkOne_mul_mkOne`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
