# Projective internal Hom models and chain currying

Module `StacksFrontier.Homology.HomComplex.Evaluation.TensorHom.ProjectiveComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If the source complex is bounded above with projective terms, its ordinary Hom complex computes the derived internal Hom, for an arbitrary target complex (the private `projectiveHomComparison`). Applying Hom out of this K-projective source preserves target quasi-isomorphisms, so comparison with a K-injective resolution gives the model isomorphism. The construction verifies its naturality and agreement with the K-injective comparison.

The file also defines `uncurry`, the chain map K ⊗ L ⟶ M of a chain map K ⟶ Hom(L,M), computes it on homogeneous tensor terms (`uncurry_apply`) and checks its compatibility with precomposition, postcomposition, tensor maps and internal Hom composition (`Phi_postcomp_uncurry`, `Phi_postcomp_compMor_currying`). `Phi_tensor_compMor` writes the tensor–Hom chain map θ as the unit K ⟶ Hom(L, K ⊗ L), tensored with Hom(M,L), followed by composition. The derived identity `composition_map` expresses composition after two given maps as the adjoint transpose of the appropriate substitution through currying.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/ProjectiveComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 44 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.DerivedHom.DerivedInternalHom.Model.compMor_precomp`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
