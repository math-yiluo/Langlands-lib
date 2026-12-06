# Homomorphisms out of odd and even one-variable extensions

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.VariableLift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file gives the mapping properties of the odd square-zero and even divided-power extensions. It also proves a divided-power identity in the target that makes the odd extension map preserve divided powers when its restriction does.

## Mapping properties

- `existsUnique_oddVariableExtension_ringHom` takes a degree-preserving ring map `h : B →+* D` from a graded algebra to a strictly graded-commutative algebra and an element `t` of odd degree `d` in `D`. There is a unique degree-preserving ring homomorphism extending `h` and sending `T` to `t`. Its value on `a + bT` is `h(a) + h(b)t`.
- `existsUnique_evenVariableAlgebra_ringHom` takes a ring map `h` respecting the degrees and an element `t` of positive even degree `d` in a strictly graded-commutative target with divided powers `δ`. It gives a unique degree-preserving ring map extending `h` and sending each `T⁽ⁿ⁾` to `δₙ(t)`. On a monomial with coefficient `b` the value is `h(b) δₙ(t)`.
- Under the odd mapping hypotheses, `oddVariableExtension_ringHom_dpow` also takes strictly graded-commutative source and target with divided powers and requires `h` to preserve them on the positive even part. Any ring map with the prescribed coefficient and generator values then preserves divided powers of positive-even elements.
- In a strictly graded-commutative algebra with divided powers `γ`, `DividedPowerStructure.dpow_odd_mul_odd_eq_zero` shows that the divided powers of `yt` above the first vanish when `y` is in the odd part and `t` is odd homogeneous. Then `DividedPowerStructure.dpow_add_odd_mul` gives `γₙ(x + yt) = γₙ(x) + γₙ₋₁(x)yt` for positive-even `x` and `n > 0`.

The odd construction uses the grading sign and `t² = 0` for multiplication, and the divided-power addition formula above for compatibility in the target. The even construction uses centrality and the divided-power product law to check multiplication on monomials.

The maps are ring homomorphisms. The two algebra structures over the commutative ring `R` supply the gradings and can be unrelated. Even-side uniqueness prescribes the images of every divided power of `T`, and the statement uses divided powers in the target.

## References

Tag 09PH covers the odd mapping property and its divided-power compatibility. Tag 09PI covers the even mapping property. The file also cites Tag 09PN.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09PH](https://stacks.math.columbia.edu/tag/09PH) | `existsUnique_oddVariableExtension_ringHom` | mapping property |
| [09PH](https://stacks.math.columbia.edu/tag/09PH) | `oddVariableExtension_ringHom_dpow` | mapping property |
| [09PI](https://stacks.math.columbia.edu/tag/09PI) | `existsUnique_evenVariableAlgebra_ringHom` | mapping property |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/VariableLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
