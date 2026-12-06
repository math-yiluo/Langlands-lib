# Normal schemes and their irreducible components

Module `StacksFrontier.AlgebraicGeometry.Properties.Normal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Normality is a condition on the local rings of a scheme. The file develops affine and open-cover tests and gives conditions for the irreducible components to form a disjoint union.

## Normality criteria

- `AlgebraicGeometry.IsNormal` is the library’s typeclass requiring every stalk to be a domain and integrally closed. `isNormal_iff_stalk_normal` expresses this as pointwise witnesses, and the stalk domain structure is available by instance inference.
- `isNormal_tfae` equates normality with normality of every affine section ring, normality of the section rings on some affine open cover, and the existence of an open cover by normal open subschemes. The ring predicate is `IsNormalRing`, defined by normality at prime localizations.
- `isNormal_open` and `isReduced_of_isNormal` give normality of open subschemes and reducedness of normal schemes. `isNormal_of_openCover` obtains normality from a cover by normal schemes.
- `isNormal_iff_forall_affineOpen_normal` says that an integral scheme is normal exactly when the section ring of every nonempty affine open is integrally closed.

The local criteria identify affine stalks with prime localizations and use invariance under open-immersion stalk isomorphisms.

## Decomposition

`isNormal_iff_exists_iso_coproduct` assumes every quasi-compact open has finitely many irreducible components. Under that hypothesis normality is equivalent to being isomorphic to a coproduct of normal integral schemes. Finite minimal primes on each affine open give a product of normal domains and hence irreducible open neighbourhoods. `component_eq_of_open_irreducible_nhd` then shows that components meeting the same irreducible open coincide, making the components open and pairwise disjoint. Conversely, a coproduct of normal schemes is covered by its summands, so `isNormal_of_openCover` makes it normal. The decomposition uses a cover index type in the scheme’s universe.

For an integral normal scheme, `normal_globalSections` proves integral closedness of the domain of global sections. Embed its fraction field into the scheme's function field. The image of an element integral over global sections is integral over every stalk and hence belongs to every stalk. It therefore comes from a global section, and injectivity returns the desired equality in the fraction field.

The standalone `isNormal_sigma` uses the cover by summands to prove normality of a coproduct of normal schemes; it does not require integrality or the component finiteness hypothesis.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [033I](https://stacks.math.columbia.edu/tag/033I) | `IsNormal` |  |
| [033J](https://stacks.math.columbia.edu/tag/033J) | `isNormal_tfae` | equivalent conditions |
| [033J](https://stacks.math.columbia.edu/tag/033J) | `isNormal_open` | open subschemes |
| [033K](https://stacks.math.columbia.edu/tag/033K) | `isReduced_of_isNormal` |  |
| [033L](https://stacks.math.columbia.edu/tag/033L) | `isNormal_iff_forall_affineOpen_normal` |  |
| [0358](https://stacks.math.columbia.edu/tag/0358) | `normal_globalSections` |  |
| [0357](https://stacks.math.columbia.edu/tag/0357) | `isNormal_iff_exists_iso_coproduct` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 7.3.7 | `isReduced_of_isNormal` | partial |
| EGA | IV 20.4.12 | `isReduced_of_isNormal` | partial |
| EGA | II 8.8.6.1 | `normal_globalSections` |  |
| EGA | 0 2.1.6 | `component_eq_of_open_irreducible_nhd` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/Normal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
