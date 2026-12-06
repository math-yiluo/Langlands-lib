# Localized degree-zero module of a twist

Module `StacksFrontier.RingTheory.GradedAlgebra.Proj.StandardOpenBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative `R`-algebra with grading `𝒜 : ℕ → Submodule R A`. For `f : A`, `d : ℕ` and `n : ℤ`, `Stacks.ProjStandardOpenBaseChange.twistAway 𝒜 f d n` is the `A₍f₎`-submodule of `A[1/f]` spanned by the fractions `x / f ^ k` with `x` homogeneous of degree `e` and `e = k * d + n` in `ℤ`. For `f` homogeneous of degree `d`, this is the degree-zero part of the localization of the twist `A(n)`. Writing the degree condition in `ℤ` permits `n < 0`; only numerators in actual nonnegative degrees are used. The definition takes `f`, `d`, `n` without a homogeneity witness.

The module docstring announces base-change isomorphisms on standard opens of Proj; none of them is in the file, which holds only this definition. Reference: Stacks [01N0](https://stacks.math.columbia.edu/tag/01N0).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 8.2.1 | `twistAway` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GradedAlgebra/Proj/StandardOpenBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 65 declarations of the source file 1 are kept. The 64 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
