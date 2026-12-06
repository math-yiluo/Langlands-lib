# Universality of the higher right derived δ-functor

Module `StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : C ⥤ D be additive between abelian categories with chosen derived categories, and suppose C has enough injectives. The theorem `rightDerivedPlus_isDeltaFunctor_and_isUniversal` takes a δ-functor structure on the functor X ↦ RF(X[0]) into D⁺(D), and connecting maps δ specified to be those of the associated triangles. It proves additivity of RⁱF for i ≥ 0, that R⁰F sends the first map of a short exact sequence to a monomorphism, exactness at each of the three types of term in the long sequence, and naturality of the connecting maps.

If every object embeds by a monomorphism into an object I with `F.stacksRightAcyclic I`, any transformation t₀ : R⁰F ⟶ G⁰ into the degree-zero part of an additive cohomological δ-functor G extends uniquely to all degrees, compatibly with connecting maps. With enough injectives this embedding hypothesis always holds, since injective objects are right acyclic. Exactness and naturality come from the long cohomology sequences of the given triangles. The proof of universality is Grothendieck's criterion (Stacks 010T): it effaces each positive-degree functor by embedding into a right-acyclic object; the connecting map for the quotient then determines the next component, with naturality giving independence of effacing embeddings. The input triangle structure is assumed, not constructed in this statement.

Of the part on right derived functors moving cohomology to the right, only `StacksDraft.RightDerivedMovesRight.isGE_of_retract` is here: a retract in D(B) of an object cohomologically ≥ n is cohomologically ≥ n, since in each lower degree the identity of its cohomology factors through zero.

The module docstring also lists a version for an arbitrary δ-functor into D⁺(D) and the result that right derived functors move cohomology to the right (Stacks 05TC); neither is in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 5.2.1 | `existsUnique_of_effaceable` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/DeltaFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 36 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
