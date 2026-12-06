# Target locality and the syntomic criterion for complete intersections

Module `StacksFrontier.RingTheory.CompleteIntersection.RingMap.Criteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map `R → S` and a finite family `g_j` generating the unit ideal of `S`, `RingHom.isLocalCompleteIntersection_of_localization_away` descends the local complete intersection property from the composites `R → S_{g_j}`. Finite type descends from this cover. In a common polynomial presentation, adjoining the inverse amounts to adding `Th − 1` for a lift `h` of `g_j`. A derivation detects a unit coefficient in this relation after localization; it can be used as a Koszul generator and eliminated.

`RingHom.isKoszulRegular_relation_of_isRelativeGlobalCompleteIntersection` proves that the relations, indexed by `Fin c`, of a relative global complete intersection presentation with finitely many variables have zero positive Koszul homology over the polynomial ring. This is checked at each maximal ideal of the polynomial ring. At those containing the relations, the expected fibre dimension gives the regular-sequence criterion in the localized polynomial fibre and flat lifting; at the others a relation is a unit. This is Koszul regularity, not global regularity in the sense requiring a proper generated ideal.

`RingHom.syntomic_iff_flat_and_isLocalCompleteIntersection` equates syntomicity, for the algebra induced by the map, with flatness and the ring-map local complete intersection property. It uses relative global complete intersection neighbourhoods in one direction and base change of local `H₁`-regularity with flat quotients to check the fibres in the other.

References: Stacks Tags [07D1](https://stacks.math.columbia.edu/tag/07D1), [07D2](https://stacks.math.columbia.edu/tag/07D2), and [07D3](https://stacks.math.columbia.edu/tag/07D3).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07D1](https://stacks.math.columbia.edu/tag/07D1) | `isLocalCompleteIntersection_of_localization_away` |  |
| [07D2](https://stacks.math.columbia.edu/tag/07D2) | `isKoszulRegular_relation_of_isRelativeGlobalCompleteIntersection` |  |
| [07D3](https://stacks.math.columbia.edu/tag/07D3) | `syntomic_iff_flat_and_isLocalCompleteIntersection` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.3.10 | `essentiallyOfFinitePresentation_atPrime_mvPolynomial` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CompleteIntersection/RingMap/Criteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 63 declarations of the source file 52 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
