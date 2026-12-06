# An object of the derived category with zero cohomology is zero

Module `StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.PushforwardAndRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds one lemma. Let C be an abelian category with a chosen derived category D(C) (`[HasDerivedCategory C]`). `Stacks.Cohomology.PushforwardRestriction.isZero_derived_of_homology_isZero`: an object E of D(C) with Hⁿ(E) = 0 for every n ∈ ℤ is zero. The proof notes that the zero endomorphism of E induces isomorphisms on all Hⁿ, hence is an isomorphism in D(C), which forces E to be zero.

The module docstring describes results on complexes of sheaves of modules on a ringed space whose cohomology is supported in a closed subset T of an open subspace U (Tag 08DF: such an object is the derived pushforward of its restriction to U, and extension by zero agrees with derived pushforward on it), together with the definitions they need; none of this is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/PushforwardAndRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 1 are kept. The 47 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
