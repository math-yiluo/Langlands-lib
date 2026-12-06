# Integrality of an element over an ideal

Module `StacksFrontier.RingTheory.IntegralClosure.OverIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`RingHom.IsIntegralElemOverIdeal φ I g`: for a ring map `φ : R →+* S` from a commutative ring and an ideal I of R, the element `g ∈ S` is integral over I when some monic `P ∈ R[X]` of degree d has `P.coeff j ∈ I ^ (d - j)` for every j and `eval₂ φ g P = 0`. The condition on the leading coefficient is automatic, since `I ^ 0` is the whole ring.

The statement that every element of an extended ideal `IS` of an integral algebra is integral over I is Mathlib's `Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_mem_map`, named in a comment of the file. The module docstrings also announce the Rees-algebra characterization and the submodule of elements integral over I; the file does not contain them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00H2](https://stacks.math.columbia.edu/tag/00H2) | `IsIntegralElemOverIdeal` |  |
| [00H5](https://stacks.math.columbia.edu/tag/00H5) | `Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_mem_map` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/IntegralClosure/OverIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 1 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
