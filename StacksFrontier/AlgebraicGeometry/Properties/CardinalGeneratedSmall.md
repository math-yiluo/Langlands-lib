# Smallness of the isomorphism classes of cardinal-generated sheaves

Module `StacksFrontier.AlgebraicGeometry.Properties.CardinalGeneratedSmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`essentiallySmall_isCardinalGenerated` proves that, for a fixed cardinal κ, sheaves of modules on a ringed space that admit at most κ local generators up to covering form an essentially small class, in the maximum of the module and space universes. The statement uses weak sheafification and its local bijectivity condition on the sites over each open, and the sheaf of rings obtained from the structure sheaf, for which it assumes that the forgetful functor from commutative rings to rings preserves sheaves.

When the opens are small in the module universe, the proof uses one source object: take a coproduct of κ copies of the sheafified free representable for each open. Local generating families give an epimorphism from this source, and the class of its quotients up to isomorphism is small because quotients correspond to subobjects in the opposite abelian category. In the other universe case, smallness of the lower-universe cardinals in the larger universe (`small_cardinal_of_not_small`) gives a small family of module representatives (`module_representatives`). Transporting restrictions to these representatives gives a small family of presheaves up to isomorphism (`small_presheaf_fixedObjects`, `essentiallySmall_presheaf_of_small_cardinal`), and hence of sheaves.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [077M](https://stacks.math.columbia.edu/tag/077M) | `essentiallySmall_isCardinalGenerated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/CardinalGeneratedSmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 26 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CardinalGenerated.hasCoproductsOfShape_presheafOfModules_prod`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
