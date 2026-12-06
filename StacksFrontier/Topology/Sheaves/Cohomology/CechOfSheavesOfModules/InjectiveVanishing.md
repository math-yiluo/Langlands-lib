# Čech cohomology of an injective sheaf of modules in positive degrees

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.InjectiveVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, I a sheaf of R-modules and (U_i)_{i∈ι} a family of opens with union an open V (`hU`), where `UnivLE.{uI, uM}` holds. `isZero_cechComplex_homology_of_injective` proves that if I is injective, the homology of `cechComplex V U hU I` in every degree p > 0 is zero (Tag 01EP, positive degrees). The degree-zero clause of Tag 01EP is not in this file.

## Tag 09SZ in component form

`inter W x` is the intersection of the W_{x_k} for a tuple x, and `inter_le_reindex` gives `inter W x ≤ inter W (x ∘ h)`. Write δ_a for `a.succAbove`. `exists_sum_res_eq` takes a flasque sheaf of abelian groups F and any family (W_k)_{k∈κ} of opens, κ in the universe of the coefficients. Given sections g_y over `inter W y` for the tuples y of length q + 2 such that Σ_a (−1)^a g_{x∘δ_a}, restricted to `inter W x`, vanishes for every tuple x of length q + 3, it gives sections h_y for the tuples of length q + 1 whose alternating sums of restrictions are the g_x. Its docstring calls this Stacks 09SZ in component form; the proof uses `FlasqueCech.vanishing_isFlasque`.

## Cochains as families of sections

`abSections I` and `abSheaf I` are the presheaf and sheaf of abelian groups underlying I. For a nonempty tuple x, `inter_le_covered` gives `inter U x ≤ V`, and `inter_coverObject_left` identifies the open underlying the product in `Over V` of the `coverObject U hU x_k` with `inter U x`. For a cochain s of degree n:

- `rawcomp` is its component at x over that product, and `mcomp` the same component as a section over `inter U x` (`res_mcomp` goes back).
- `mlift f` is the map from `ULift ℤ` with components f (`mlift_comp_π`); `mmk f` is the image of 1, with components f by `rawcomp_mmk` and `mcomp_mmk`.
- `mcech_ext`: a cochain is determined by its components; `mcomp_zero`: those of zero vanish.
- `md` is the differential on elements, and `rawcomp_md`, `mcomp_md` give (md s)_x = Σ_a (−1)^a s_{x∘δ_a} restricted to `inter U x`.
- `sum_res_mcomp_eq_zero`: if md s = 0, that sum restricted to any W ≤ `inter U x` vanishes. `res_mcomp_congr` compares components at equal tuples; `moduleCat_hom_sum_apply` evaluates a finite sum of module maps.

## Proof

`exists_md_eq` shows that for injective I every cocycle of degree n + 1 is md b for some b: `abSheaf I` is flasque by `underlying_isFlasque`, ι is replaced by `Shrink.{uM} ι` through maps τ, σ with σ ∘ τ = id, `exists_sum_res_eq` is applied to k ↦ U_{σ k}, and b is built with `mmk` and checked with `mcech_ext`. The theorem follows by `ShortComplex.moduleCat_exact_iff`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01EP](https://stacks.math.columbia.edu/tag/01EP) | `isZero_cechComplex_homology_of_injective` | positive degrees |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/InjectiveVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 25 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CechSheaf.coverObject_left`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
