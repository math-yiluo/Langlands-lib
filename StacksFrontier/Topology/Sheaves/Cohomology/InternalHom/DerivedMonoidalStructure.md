# Unit and associativity constraints of the derived tensor product on K-flat complexes

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedMonoidalStructure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an abelian monoidal category whose tensor product is additive in each variable and preserves the initial object in each variable, with the hypotheses on graded objects (`GradedObject.HasTensor`, `HasTensor₄ObjExt`, `HasGoodTensor₁₂Tensor`, `HasGoodTensorTensor₂₃`) that make complexes Comp(A) monoidal. K-flatness is taken for the bifunctor `curriedTensor A`.

## Main definitions and results

- `ObjectProperty.liftCoreMonoidal`, `liftMonoidal`, `lift_mu_hom`, `liftLaxBraided`: a monoidal functor C ⥤ D with values in a monoidal full subcategory P of D is monoidal as a functor into P, with the same tensorator, and lax braided if it is braided.
- `kFlatComplexes_containsUnit`, `kFlatComplexes_tensorLE`, `kFlatComplexes_isMonoidal`: the K-flat complexes form a monoidal full subcategory of Comp(A).
- Given a symmetric structure on Comp(A): `quotientMonoidal` and `quotientBraided` make Comp(A) → K(A) monoidal and braided; `toKFlatObjects`, the functor from K-flat complexes to K-flat objects of K(A), is monoidal and lax braided, with tensorator the comparison `homotopyMu` (`mu_toKFlatObjects_hom`) and identity unit constraint (`epsilon_toKFlatObjects_hom`, `epsilon_toKFlatObjects`).
- Given moreover a derived category of A and `hres` (every complex receives a quasi-isomorphism from a K-flat complex), D(A) carries the monoidal structure `derivedMonoidal A hres`. The functors `kFlatToDerivedFunctor` (through K(A)) and `kFlatQRestriction` (Q restricted to K-flat complexes) are isomorphic by `kFlatToDerivedFunctorIso`; `kFlatQMonoidal` makes the localization `kFlatQ` of the K-flat objects of K(A) monoidal, and `kFlatToDerivedMonoidal` and `kFlatQRestrictionMonoidal` make the two functors monoidal. `mu_kFlatQRestriction` and `epsilon_kFlatQRestriction` identify the tensorator and unit constraint of the restriction of Q with `derivedTensorIso` and `derivedUnitIso`.
- `rightUnitor_derivedTensorIso`, `leftUnitor_derivedTensorIso` and `associator_derivedTensorIso`: for K-flat complexes K, L, N, the comparison Q(K) ⊗ Q(L) ≅ Q(K ⊗ L) and `derivedUnitIso` carry the unitors and the associator of Comp(A) to those of D(A).

The last three are the unitality and associativity axioms of the monoidal functor `kFlatQRestriction`, rewritten with the two identifications; no coherence diagram is checked by hand. The structure on the restriction of Q is transported from the composite of the two localizations.

## Watch for

The module docstring describes a symmetric monoidal structure on D(𝒪_X) of a ringed space and a compatibility of the braiding; the file holds only the general statements above, none on the braiding of D(A), and its final namespace `Stacks.Cohomology.MonoidalDerived` contains no declaration.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedMonoidalStructure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 27 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
