# Local lifting of maps out of a retract of a finite free module over a slice

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfect.LocalLiftingOverASlice`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be a category with pullbacks and a Grothendieck topology J, and R a sheaf of rings on C (in `RingCat.{u}`), such that every slice topology J.over X has sheafification of abelian sheaves in universe u and `WEqualsLocallyBijective` holds for it. Modules have sections in the ring universe u.

`exists_local_lift`: let Y be an object of C, M, N, P sheaves of modules over the slice sheaf of rings `R.over Y`, f : M → N a morphism, p : P → N an epimorphism, and M a retract of the free module `free I` on a finite type I in `Type u`. Then there is a covering sieve S of Y such that for every arrow g : V → Y in S, f lifts through p after change of base along g: writing g^* for `overMap R g`, there is l : g^*M → g^*P with l ≫ g^*p = g^*f. The cover lies in the original topology on C, not in a slice.

The proof is the argument of Tag 08C6 for ringed spaces. The map `free I` → N obtained from the retraction and f is a family of global sections of N indexed by I. Each section lifts through the epimorphism p along a covering sieve, since epimorphisms of sheaves of modules are locally surjective. By `iInf_mem`, a finite intersection of covering sieves is covering. Along each arrow of the intersection the chosen preimages give sections of the base change of P (`overMapSectionOfOver`, with `mem_of_mem_overEquiv` translating membership of sieves over the slice), hence a map out of the base change of `free I`, and composing with the inclusion of M finishes.

The hypothesis is a retract of `free I` on a site, not the direct-summand predicate on a ringed space. `iInf_mem` corresponds to SGA 4 II 1.1.1.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 II 1.1.1 | `iInf_mem` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfect/LocalLiftingOverASlice.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
