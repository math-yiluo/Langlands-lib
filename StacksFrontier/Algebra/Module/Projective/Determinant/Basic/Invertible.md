# Invertibility of the determinant line

Module `StacksFrontier.Algebra.Module.Projective.Determinant.Basic.Invertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite projective module `M` over a commutative ring `R`, the determinant line is the sum inside the exterior algebra of `M` of the exterior powers `⋀[R]^n M` cut down by the idempotents `eₙ` of the rank strata. `ProjectiveDeterminant.component_iSupIndep` proves independence: multiplying a sum by `eₙ` retains only its `n`-th component by orthogonality. A finite set of rank strata covers the spectrum, so the determinant module is a finite direct sum of finite projective components.

At a prime `p` where `M` has rank `r`, the exterior power `⋀[R]^n M` has rank `r.choose n`, by exterior base change and the exterior basis of the localized free module. Only the idempotent `e_r` survives, and that component is the top exterior power at `p`, of rank one. The finite projective rank-one criterion then gives `ProjectiveDeterminant.invertible`, asserting invertibility in the sense of `Module.Invertible`. No constant-rank hypothesis on `M` is needed. The rank-one statement at each prime, which the module docstring lists as a result, appears only inside this proof.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 16.6.5 | `exteriorPower_rankAtStalk` | Count clause |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Projective/Determinant/Basic/Invertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 20 are kept. The 1 left out are not needed by the results for which the extract is made: `ProjectiveDeterminant.rankAtStalk_eq_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
