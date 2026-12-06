# Pointwise generation by restriction of graded sections

Module `StacksFrontier.AlgebraicGeometry.RelativeTwistRigidity.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For affine opens U ⊆ V of a scheme S and a sheaf of graded algebras A on S, `generates_res` proves `Generates` for the restriction `A.res h` from the graded ring of sections over V to that over U. Given a homogeneous a of degree k over U and a point of Proj Γ(U, A), choose a basic open of V contained in U whose degree-zero function avoids that point's prime. A power of that function times a is the restriction of an element of degree k over V, and the multiplier itself is the restriction of a degree-zero element and still avoids the prime. The restriction itself need not be surjective in any degree.

The module docstring also announces the relative rigidity of the graded twists (a multiplicative family of endomorphisms fixing the restricted homogeneous sections is the identity); that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeTwistRigidity/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeTwistRigidity.eq_id_res`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
