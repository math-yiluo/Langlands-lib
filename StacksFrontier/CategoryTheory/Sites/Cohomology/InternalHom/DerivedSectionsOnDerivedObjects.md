# Global sections of derived internal Hom for arbitrary objects

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedSectionsOnDerivedObjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For objects L and M of the unbounded derived category on a ringed site, `derivedSheafHomGlobalSectionsEquiv` identifies H⁰ of the derived global sections of RSheafHom(L,M) with the additive group of morphisms L → M. The proof chooses a K-flat model `kFlatModel X L` of L and the K-injective model of M, uses the comparison `derivedSheafHomGlobalSectionsEquivOfKFlat` at that pair, and conjugates by the model isomorphisms (`kFlatModelIso`, and `derivedSheafHomObjectsModelIso` on the derived internal Hom). The K-flat model is a chosen K-flat resolution `kFlatModelMap X L : kFlatModel X L ⟶ kInjectiveModel X L` of the chosen K-injective representative; it is K-flat (`isKFlat_kFlatModel`) and its augmentation is a quasi-isomorphism (`quasiIso_kFlatModelMap`).

The module docstring also announces the analogous identification over an object of the site; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JA](https://stacks.math.columbia.edu/tag/08JA) | `derivedSheafHomGlobalSectionsEquiv` | global sections |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 8.1 | `derivedSheafHomGlobalSectionsEquiv` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsOnDerivedObjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedSheafHomSectionsEquiv`, `AlgebraicGeometry.RingedSite.restrictModelIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
