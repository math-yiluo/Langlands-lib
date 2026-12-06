# Essential smallness of size-bounded schemes

Module `StacksFrontier.AlgebraicGeometry.Size.EssentiallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Commutative rings below a fixed cardinal form an essentially small class: each is isomorphic to a model with carrier a subset of a fixed representative of the cardinal (`CommRingCat.essentiallySmall_cardinalMk_lt`). A scheme below the size cutoff is a colimit of the spectra of its affine section rings, indexed by the affine Zariski site. The bound on affine opens and thinness of this index category control its number of arrows, so the same cardinal bounds the colimit diagrams.

This proves essential smallness for the strict scheme-size bound when `ℵ₀ ≤ κ` (`essentiallySmall_schemeSizeBelow`). Enlarging an arbitrary cutoff to the successor of its maximum with the countable cardinal gives essential smallness for every `SchemeBelow` category, with no hypothesis on `κ` (`essentiallySmall_schemeBelow`, Stacks 000J). The module docstring also announces Stacks 000I, a set of schemes representing every scheme of bounded size, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Size/EssentiallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_family_iso_of_size_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
