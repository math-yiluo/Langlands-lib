# A bundled extension by variables of one degree

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.DividedPowerTower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DividedPowers.TateResolution.exists_setVariableExtension_bundled` restates the set-variable divided power extension of Tag 0F4I for bundled graded divided power algebras. Given a `GradedDPAlgebra` A over R with carrier in universe `max u v z`, a type J (in universe v) and a degree d > 0, there are a `GradedDPAlgebra` C in the same universe, a morphism ι : A ⟶ C and elements T j of C such that `IsSetVariableExtension` holds for ι, T and d, and such that for every `GradedDPAlgebra` D with carrier in universe z, every morphism g : A ⟶ D and all t j ∈ D of degree d there is a unique morphism F : C ⟶ D with F ∘ ι = g and F(T j) = t j. It is obtained from `exists_setVariableDividedPowerExtension` by bundling its output.

The module docstring also describes the tower obtained by iterating this over all degrees, its colimit and its universal property; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/DividedPowerTower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
