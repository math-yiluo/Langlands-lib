# Restriction to an open subspace preserves injective modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.RestrictionPreservesInjectives`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a space X with a sheaf of (not necessarily commutative) rings 𝒪, given as a `SheafedSpace` over `RingCat.{u}` with carrier in universe u, and an open U of X, `restMod_preservesInjective` proves that the restriction (`restMod X U`) of an injective sheaf of 𝒪-modules to U is injective (Tag 01E1).

The proof is `jStar_injective_obj` of the imported file on higher direct images: restriction is the right adjoint of extension by zero j_!, which preserves monomorphisms. The restriction functor there, `ExtensionByZeroModules.jStar`, and `restMod` agree after unfolding, so the term applies as it stands.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01E1](https://stacks.math.columbia.edu/tag/01E1) | `restMod_preservesInjective` | restriction_preserves_injectives |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/RestrictionPreservesInjectives.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
