# Basic

Module `StacksFrontier.CategoryTheory.Sites.Gerbe.Basic`.

Coverings are covering sieves rather than covering families. The two agree for a category
fibred in groupoids, because the condition on a family propagates to the sieve it generates
by pulling the witnesses back along the factoring morphism.

## Selected declarations

- `CategoryTheory.IsGerbeOver.comp` (theorem)
- `CategoryTheory.IsGerbeOver` (inductive)
- `CategoryTheory.IsGerbeOver.exists_fiberHom_iff_mem_imageSieve` (theorem)
- `CategoryTheory.GrothendieckTopology.exists_covering_of_refine` (theorem)

## Local dependencies

- `StacksCore.CategoryTheory.FiberedInGroupoids`
- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.CategoryTheory.FiberedCategory.HomLift`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Gerbe/Basic.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 235 · add_to_stacks 06R8 CategoryTheory.IsGerbeOver.comp
