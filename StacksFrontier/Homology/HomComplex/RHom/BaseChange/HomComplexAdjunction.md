# Scalar base change on the Hom complex

Module `StacksFrontier.Homology.HomComplex.RHom.BaseChange.HomComplexAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : R →+* A` be a map of commutative rings and `K`, `L` cochain complexes of `R`-modules. All declarations except one instance are private.

- A local instance makes extension of scalars along `f` additive (the public `instAdditiveModuleCatExtendScalars_stacksFrontier`).
- `extendCochainLinearMap` extends the coefficients of a homogeneous cochain K → L of degree n along `f`, an `R`-linear map; `homComplexExtendScalarsMap` is the resulting map of complexes from Hom•(K, L) to the restriction of scalars of Hom•(K ⊗ A, L ⊗ A).
- `homComplexBaseChange` is its transpose under the extension–restriction adjunction on complexes: a map (Hom•(K, L)) ⊗_R A ⟶ Hom•_A(K ⊗ A, L ⊗ A). On pure tensors it sends a ⊗ z to a times the extended cochain (`homComplexBaseChange_f_one_tmul`, `homComplexBaseChange_f_tmul`), and evaluates as (a ⊗ z)(b ⊗ x) = ab ⊗ z(x) (`homComplexBaseChange_f_tmul_v`).
- `homComplexBaseChange_projection` (rings and modules in one universe): for maps j : L ⊗ A ⟶ J and q : J|_R ⟶ I, the restriction of `homComplexBaseChange` followed by postcomposition with `j` and the change-of-rings map `homComplexChangeOfRingsMap` along `q` equals the extension–restriction isomorphism, the tensor–Hom map `theta` for B = A in degree 0, and postcomposition with the composite B ⊗ L ≅ (L ⊗ A)|_R → J|_R → I. It is checked on pure tensors through `homComplexChangeOfRingsMap_baseChange_f_tmul`.
- `homComplexScalarAdjunction` is the change-of-rings map with q the identity; `homComplexScalarAdjunction_f_apply` shows it is the termwise adjunction bijection.

These are identities between maps of complexes; nothing here is an isomorphism in the derived category. The module docstring also announces the naturality of a Hom model, a chain-level tensor–Hom adjunction and its scalar-extension form, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/RHom/BaseChange/HomComplexAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 11 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
