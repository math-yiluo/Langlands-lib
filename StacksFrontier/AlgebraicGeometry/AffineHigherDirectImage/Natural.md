# Natural comparison of cohomology and affine pushforward

Module `StacksFrontier.AlgebraicGeometry.AffineHigherDirectImage.Natural`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism of schemes `f : X ⟶ S`, `cohomologyPushforwardIso` identifies the functor taking a quasi-coherent module `F` on `X` to `Hⁱ(X,F)` with the functor taking it to `Hⁱ(S,f_* F)`, for `i : ℕ`. This is an isomorphism of functors on the full subcategory of quasi-coherent modules, and `cohomologyPushforwardIsoApp` gives its component at a specified quasi-coherent module.

## The comparison

For a morphism of ringed spaces, `singlePushforwardUnit` compares ordinary pushforward of a module, placed in degree zero, with derived pushforward of the module in degree zero. Its component is invertible at any module right acyclic for pushforward. Applying derived global sections on the target and using the derived-composition isomorphism gives `derivedPlusPushforwardNatTrans`, the comparison from cohomology of the pushforward to cohomology on the source in integer degree. This step does not require affine hypotheses; invertibility of the component requires right acyclicity.

The scheme version is `schemeDerivedPlusNatTrans`. If the morphism is affine, quasi-coherent modules are right acyclic for pushforward by Tag 01XC. Thus every component is invertible after restriction to that full subcategory, yielding `quasicoherentDerivedPlusNatIso`. The comparison between integer and natural-number indexing, and inversion of the resulting isomorphism, give the orientation of Tag 089W. The module docstring also lists a statement of Tag 089W for a single module obtained through Tag 01F4; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [089W](https://stacks.math.columbia.edu/tag/089W) | `cohomologyPushforwardIso` | the natural isomorphism |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.2.3 | `cohomologyPushforwardIso` |  |
| EGA | III 1.3.4 | `cohomologyPushforwardIso` | g to a point |
| EGA | III 1.3.3 | `cohomologyPushforwardIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineHigherDirectImage/Natural.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AffineCohomologyPushforward.cohomologyIsoPushforwardOfAffine`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
