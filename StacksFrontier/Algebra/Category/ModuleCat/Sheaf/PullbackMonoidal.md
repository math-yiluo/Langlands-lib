# Monoidal pullback of module presheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a functor F : C → D and a compatible map of commutative ring presheaves, `stacksPushforwardLaxMonoidal` equips pushforward with the tensor and unit maps of restriction of scalars, object by object. When pushforward is a right adjoint, `stacksPullbackOplaxMonoidal` gives the adjoint comparisons on pullback. The lemma `delta_pullbackAdjUnit_tmul` computes the tensor comparison on unit images of local pure tensors. By adjunction these images suffice to test maps out of the pulled-back tensor. The unit comparison is invertible when F is final.

For a morphism of ringed spaces, `delta_eq_pullbackTensorIso` identifies the tensor comparison with the presheaf pullback-tensor isomorphism. Together with the unit it gives `presheafPullbackMonoidal`. In the general setting the pullback is only oplax monoidal. Everything here is about presheaves of modules; the sheaf-level statement discussed in the module docstring is not in the file. The module docstring also calls the two (op)lax structures by their names in the source library and lists two lemmas on the structure maps of `presheafPullbackMonoidal` that the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 21 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.PullbackMonoidal.presheafPullbackMonoidal_delta`, `Stacks.PullbackMonoidal.presheafPullbackMonoidal_eta`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `PresheafOfModules.pullbackOplaxMonoidal` is `PresheafOfModules.stacksPullbackOplaxMonoidal` here; `PresheafOfModules.pushforwardLaxMonoidal` is `PresheafOfModules.stacksPushforwardLaxMonoidal` here.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
