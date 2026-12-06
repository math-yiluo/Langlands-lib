# Essential smallness of objects with bounded subobject sets

Module `StacksFrontier.Homology.Injectives.Size.BoundedSizeObjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Grothendieck abelian category `C` (with colimits in the universe `w`), `essentiallySmall_subobject_cardinality_le` proves, for every `κ : Cardinal.{w}`, that the objects `M` with `#(Subobject M) ≤ κ` (compared after `Cardinal.lift`) form an essentially small class in the universe `w`: they have only a set of isomorphism classes.

Take the coproduct `P` of `κ` copies of the separator `U`. For each proper subobject of `M`, choose a map `U ⟶ M` not factoring through it; the induced map `P ⟶ M` is epic, since its image cannot be one of the proper subobjects (the private lemma `exists_epi_coproduct_out`). Every such `M` is thus isomorphic to the cokernel of a subobject of `P`, namely its kernel, and these subobjects form a small set.

The module docstring lists the epimorphism from a bounded coproduct of copies of a generator as a main result under its own name; in the file it is only the private lemma above.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [079E](https://stacks.math.columbia.edu/tag/079E) | `essentiallySmall_subobject_cardinality_le` | part (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/Size/BoundedSizeObjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Injectives.exists_epi_coproduct_of_subobject_cardinality_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
