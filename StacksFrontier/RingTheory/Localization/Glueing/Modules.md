# Gluing modules along a finite principal cover

Module `StacksFrontier.RingTheory.Localization.Glueing.Modules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `f : ι → R`. A `ModuleGluingData ι f` consists of modules `M i` over `R_{fᵢ}` (compatibly `R`-modules, in any universe) and `R`-linear isomorphisms `ψ i j : (M i)_{fⱼ} ≃ (M j)_{fᵢ}` satisfying a cocycle condition after localizing once more.

For finite `ι`, `ModuleGluingData.glueMap : ⨁ᵢ M i → ⨁_{(i,j)} (M i)_{fⱼ}` has `(a, b)` component `m_a/1 − ψ b a (m_b/1)` (`ModuleGluingData.component_glueMap`), and `ModuleGluingData.gluedModule` is its kernel, with projections `ModuleGluingData.proj i` to the `M i`.

- `ModuleGluingData.psi_apply_of_mem_gluedModule`: for `m` in the glued module, `ψ i j (mᵢ/1) = mⱼ/1`.
- `ModuleGluingData.exists_smul_eq_zero_of_proj_eq_zero`: if `proj i m = 0`, some power of `fᵢ` kills `m`.
- `ModuleGluingData.proj_isLocalizedModule`: `proj i` is a localization of the glued module at the powers of `fᵢ`.

No hypothesis that the `fᵢ` generate the unit ideal is made. In the proof of the last result, the `fᵢ` act invertibly on `M i`; for surjectivity up to powers of `fᵢ`, an element `y` of `M i` is sent to representatives of `fᵢⁿ ψ i j (y/1)` in every `M j`, which by the cocycle condition and `ψ i i (y/1) = y/1` glue after multiplying by a further power of `fᵢ`; the kernel statement gives the other condition. The helper lemmas `ModuleGluingData.exists_pow_smul_eq_zero_of_mk_eq_zero` and `ModuleGluingData.exists_uniform_pow_annihilator` choose exponents.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00EQ](https://stacks.math.columbia.edu/tag/00EQ) | `psi_apply_of_mem_gluedModule` | moreover clause: `ψ i j (m/1) = m/1` for `m` in the glued module |
| [00EQ](https://stacks.math.columbia.edu/tag/00EQ) | `proj_isLocalizedModule` | localization comparison |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/Modules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
