# Resolutions of ideal-power torsion modules

Module `StacksFrontier.Algebra.Module.IPowerTorsion.Resolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `I` an ideal. The file shows that an `I`-power torsion `R`-module (the library's predicate `IsIPowerTorsion`: every element is killed by a positive power of `I`) has a resolution by direct sums of modules `R ⧸ Iⁿ` with `n > 0`.

## Main result

- `exists_directSum_quotient_resolution` (Tag 05E8): for an `I`-power torsion module `M`, there are index types `α i` for `i ∈ ℕ` and exponents `n i a > 0` such that, writing `D i` for the direct sum over `a : α i` of the modules `R ⧸ I ^ (n i a)`, there are maps `d i : D (i+1) → D i` and a surjection `ε : D 0 → M`, such that `d 0, ε` is exact and every pair `d (i+1), d i` is exact. No finiteness is assumed on `I` or `M`.

## Proof

Each element `x` of an `I`-power torsion module `N` is killed by some `Iⁿ` with `n > 0`, so `r ↦ r • x` factors through `R ⧸ Iⁿ`; summing these maps over all elements of `N` gives a surjection from a direct sum. That direct sum is again `I`-power torsion, hence so is the kernel, and the construction is iterated through an auxiliary private structure `Stage` that bundles a module with its torsion witness.

## Watch for

- The resolution is infinite and exact in the sense of `Function.Exact` at each spot; it is not packaged as a complex of Mathlib's homological algebra.
- The index types live in `Type (max u v)`, with `R : Type u` and `M : Type v`; the first index set is (a lift of) the underlying set of `M` itself, so the direct sums are very large.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05E8](https://stacks.math.columbia.edu/tag/05E8) | `exists_directSum_quotient_resolution` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/IPowerTorsion/Resolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
