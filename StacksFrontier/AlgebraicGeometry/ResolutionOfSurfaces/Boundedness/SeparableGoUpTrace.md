# The structure-sheaf trace of a finite morphism

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.SeparableGoUpTrace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite surjection π : Y → X of integral schemes, the induced extension of function fields is finite dimensional (`finiteDimensional_functionField`). If X is normal, field traces of sections on π⁻¹(U) give sections on U (`exists_trace_section`, `traceApp`): the trace of the generic germ is integral over each local ring 𝒪_{X,x} with x ∈ U, which is integrally closed, so it lies in every such local ring and hence in Γ(X, U). Checking identities at the generic point shows these section maps are additive, linear over 𝒪_X and compatible with restriction, giving `traceHom` from π_* 𝒪_Y to 𝒪_X.

The file also constructs the sheaf maps `mulHom` (𝒪_X → π_* 𝒪_Y, t ↦ t e) and `pushMulHom` (s ↦ b s on π_* 𝒪_Y) for global functions e, b of Y. By `sum_traceHom_comp_mulHom`, an identity d σ = ∑ᵢ Trace(bᵢ σ) eᵢ, for a global function d of X, on the function field of Y implies that ∑ᵢ `pushMulHom` bᵢ ≫ `traceHom` ≫ `mulHom` eᵢ is multiplication by d on π_* 𝒪_Y.

The module docstring describes `traceHom` as carrying a coefficient b and lists a germ lemma for it under another name; in the file the coefficient is the separate map `pushMulHom`, and the germ formula is `germ_traceApp`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 I 10.1 | `finiteDimensional_functionField` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpTrace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
