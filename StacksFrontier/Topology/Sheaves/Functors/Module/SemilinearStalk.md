# The two stalks of a presheaf of commutative rings

Module `StacksFrontier.Topology.Sheaves.Functors.Module.SemilinearStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a presheaf of commutative rings on a topological space X and x a point. The stalk R_x can be formed in `CommRingCat` or, after forgetting commutativity, in `RingCat`. `SemilinearStalk.commStalkIso` is the isomorphism in `RingCat` from the stalk of `R ⋙ forget₂ CommRingCat RingCat` to the commutative stalk viewed as a ring; it comes from the preservation, by the forgetful functor, of the filtered colimit computing the stalk. `SemilinearStalk.commStalkRingEquiv` is the same comparison as a ring equivalence e, and `SemilinearStalk.commStalkRingEquiv_germ` says that e sends the germ of a section r over an open U ∋ x to the germ of r.

For a presheaf M of modules over `R ⋙ forget₂ CommRingCat RingCat`, Mathlib makes the stalk M_x a module both over the `RingCat` stalk and over the `CommRingCat` stalk. `SemilinearStalk.comm_smul_eq` says that the two actions agree: e(s) • m = s • m for all s and m. `SemilinearStalk.comm_smul_germ` is the case of germs of sections over one open U, and the general case follows by writing s and m as germs over a common neighbourhood of x.

The space, the rings and the modules share one universe. The module docstring and the section headers also announce semilinearity results for stalk maps, for the stalks of pullbacks and inverse images and for restriction of scalars; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Module/SemilinearStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 6 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
