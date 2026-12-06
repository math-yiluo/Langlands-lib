# Five characterizations of finite locally free quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeTFAE`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module F on a scheme, `finiteLocallyFree_tfae` gives Tag 05P2. Its five equivalent conditions are: (1) flat and finitely presented; (2) finitely presented with all stalks free; (3) locally free and of finite type; (4) finite locally free; (5) finite type with all stalks free and locally constant fibre rank.

The proof runs 4 ⇒ 3, 4 ⇒ 2, 4 ⇒ 1, 4 ⇒ 5, 3 ⇒ 4, 1 ⇒ 2, 2 ⇒ 3 and 5 ⇒ 3. Local free data with finite index sets give flatness, finite presentation and free stalks (`finiteLocallyFreeData_stalkFree`), and the fibre rank on a trivialising open is the size of the index set (`fiberRank_eq_card_of_trivialization`), hence locally constant. A finite flat module over a local ring is free, which gives 1 ⇒ 2. For 2 ⇒ 3, finite presentation and a free stalk at x give a free restriction near x, after the module structures of the stalk over the stalk ring computed in commutative rings and in rings are compared. For 3 ⇒ 4, `localGeneratorsDataOfTrivializations` turns pointwise trivializations into local generator data, which is locally free data by `localGeneratorsDataOfTrivializations_isLocallyFreeData`, and finite type makes the index sets finite.

The fibre rank `fiberRank F x`, natural-number valued, is the dimension over the residue field of the fibre at x; it is defined in another file, although the module docstring lists it as a main definition here. `fiberRank_eq_finrank` shows that for F of finite type with free stalk at x it is the rank of the stalk. For 5 ⇒ 3, lift a basis of the stalk at x to sections, shrink until their germs generate nearby stalks, and use constancy of the rank and freeness of the stalks to make them bases there. The resulting map from the free module is an isomorphism by the stalk criterion, giving a local trivialization. No Noetherian hypothesis is imposed on the scheme.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05P2](https://stacks.math.columbia.edu/tag/05P2) | `finiteLocallyFree_tfae` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 7.3.4 | `finiteLocallyFree_tfae` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/FiniteLocallyFreeTFAE.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
