# Derived internal Hom out of a distinguished triangle on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedSheafHomExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), with sheafification of abelian sheaves on its opens. `exists_distinguished_derivedSheafHom_first` proves: for an object E and a distinguished triangle T₁ → T₂ → T₃ → T₁[1] of D(𝒪_X), there is a morphism δ : RSheafHom(T₁, E) → RSheafHom(T₃, E)[1] such that

RSheafHom(T₃, E) → RSheafHom(T₂, E) → RSheafHom(T₁, E) → RSheafHom(T₃, E)[1],

with the first two maps induced by the maps of T, is distinguished. It is the ringed-site statement `RingedSite.exists_distinguished_derivedSheafHom` (Tag 08JC) read on the site of opens.

The connecting morphism is only asserted to exist and is not related to the third map of T, so this is weaker than Tag 08I0. The module docstring also announces the same statement in the second variable, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSheafHomExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.exists_distinguished_derivedSheafHom_second`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
