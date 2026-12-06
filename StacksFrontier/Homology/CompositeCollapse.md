# Computing right derived functors with acyclic resolutions

Module `StacksFrontier.Homology.CompositeCollapse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let G : C ⥤ D be additive and left exact between abelian categories. If an object A is G-acyclic (RⁿG(A) = 0 for n > 0), applying G to an injective resolution I of A gives a resolution of G(A) (`quasiIso_mapι`). When G also preserves injective objects, this is an injective resolution (`mapOfAcyclic`), and for any additive T : D ⥤ E it gives `objIso`: Rⁿ(G ⋙ T)(A) ≅ RⁿT(G(A)).

More generally, for an additive left exact functor T on an abelian category with enough injectives, a resolution ε : X[0] ⟶ K whose terms are T-acyclic (`acyclic`) computes RⁿT(X) ≅ Hⁿ(T(K)) (`isoRightDerivedObjOfAcyclic`, and `isoRightDerivedObjOfAcyclicOfDesc` with a given comparison to an injective resolution). The proof applies the computation of RⁿT on resolutions by a class adapted to T: every object embeds in an injective, hence T-acyclic, object (`exists_mono_acyclic`), and in a short exact sequence whose first two terms are T-acyclic the third is T-acyclic and T keeps the sequence short exact (`acyclic_shortExact`, through `rightAcyclic_iff_acyclic`, which identifies this vanishing with right acyclicity in the derived-category sense). In particular `objIsoOfAcyclicImage` identifies Rⁿ(G ⋙ T)(A) with RⁿT(G(A)) when T is also left exact, D has enough injectives, G carries injectives to T-acyclic objects and A is G-acyclic. This is a comparison in the acyclic case, not a construction of the composite spectral sequence.

The module docstring also announces a natural form of the collapse isomorphism, its independence of the chosen resolution and its compatibility in degree zero; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 11.5.2.2 | `descOfResolution` | partial |
| EGA | 0 12.1.4 | `descOfResolution` |  |
| EGA | 0 11.5.2.4 | `isoRightDerivedObjOfAcyclicOfDesc` |  |
| SGA | 4 V 0.4 | `isoRightDerivedObjOfAcyclicOfDesc` | partial |
| EGA | 0 11.5.2.4 | `isoRightDerivedObjOfAcyclic` |  |
| SGA | 4 V 0.4 | `isoRightDerivedObjOfAcyclic` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/CompositeCollapse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 19 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
