# The middle quasi-isomorphism in a map of short exact sequences

Module `StacksFrontier.Algebra.DifferentialGraded.Module.AdmissibleQuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right differential graded modules over a differential graded algebra over a commutative ring, `DifferentialGradedModule.admissibleCochainShortComplex` forms the short complex of underlying cochain complexes of an admissible short exact sequence. Its composite is zero by `comp_eq_zero_of_isAdmissibleShortExact`. The lemma `admissibleCochainShortComplex_shortExact` checks short exactness on homogeneous components: degree-preserving maps have the required exactness, injectivity and surjectivity there.

In any abelian category, `quasiIso_τ₂_of_shortExact` proves that a morphism of short exact sequences of cochain complexes is a quasi-isomorphism on the middle complex if it is so on the outer two. The proof uses the five lemma on the long exact cohomology sequence. The theorem `quasiIso_natTrans_app_of_isAdmissibleShortExact` concerns a natural transformation t : F ⟶ G of functors into differential graded modules and a diagram X → Y → Z whose images under F and G are admissible short exact sequences: if the components of t at X and Y are quasi-isomorphisms on underlying complexes, so is the one at Z (Mathlib's `HomologicalComplex.HomologySequence.quasiIso_τ₃`), and if those at X and Z are, so is the one at Y. The algebra and the modules lie in the universe of R.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/AdmissibleQuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
