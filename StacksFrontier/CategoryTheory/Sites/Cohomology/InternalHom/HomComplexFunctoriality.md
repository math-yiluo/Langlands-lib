# Functorial action on internal Hom complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplexFunctoriality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For chain maps k : K' ⟶ K and m : M ⟶ M', `cochainConj` acts on a cochain from K|_U to M|_U by precomposing with the restriction of k and postcomposing with the restriction of m. `cochainConj_v` computes its components; `cochainConj_δ` checks it commutes with the Hom differential because the two maps are chain maps.

`SheafHomComplex.sectionsEquiv` reads sections of an internal Hom term as cochains between restricted complexes. The restriction, scalar and differential lemmas describe how this equivalence interacts with those operations. `homMapFun` transports cochain conjugation through that equivalence; linearity and restriction give the sheaf maps `homMapHom`. Differential compatibility then gives `homMap`, a chain map SheafHom(K, M) ⟶ SheafHom(K', M') of the internal Hom complexes `sheafHomComplex`. `sectionsIso_homMap_v` states its local component formula, and `homMap_id` shows that identity maps induce the identity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexFunctoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 31 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.cochainConj_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
