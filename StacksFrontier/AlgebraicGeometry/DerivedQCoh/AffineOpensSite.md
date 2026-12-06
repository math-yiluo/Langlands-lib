# The affine-open sites and their derived quasi-coherent objects

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineOpensSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X in `Scheme.{u}`, `Scheme.affineOpensToOpens` is the full and faithful inclusion of its affine opens, with all inclusions as arrows, into all opens; objects and morphisms live in `Type u`. It is cover-dense by the affine basis. `Scheme.affineOpensTopology` is the induced Zariski topology; `Scheme.mem_affineOpensTopology` says a sieve covers precisely when every point of the target affine open lies in a source of one of its arrows. `Scheme.affineZariskiRingedSite` and `Scheme.affineChaoticRingedSite` use the restricted structure sheaf with the Zariski and chaotic topologies, respectively.

`flat_presheaf_map_of_isAffineOpen` and `flat_affineChaoticRingedSite_O_map` prove all ring restrictions between affine opens flat, the inclusion V ≤ U inducing an open immersion of affine schemes. Commutativity gives `affineChaoticBaseChangeData`. Flatness identifies the object properties of having quasi-coherent cohomology and satisfying derived quasi-coherent base change (`affineChaotic_isQC_eq_hasQuasicoherentCohomology`); `affineChaoticDerivedQuasiCoherentEquivQC` gives the resulting equivalence on the chaotic site. The subcategory is closed under coproducts indexed by any type (`affineChaotic_qcohCohomologyProperty_isClosedUnderColimitsOfShape`) by the corresponding closure for derived base-change objects.

`exists_generating_family_affineChaoticDerivedQuasiCoherent` gives, in the category `QC` of objects satisfying derived base change, a family indexed by a `Type u`, with no hypothesis on X, detecting nonzero objects by nonzero maps and with the stated factoring property for maps to countable coproducts. `exists_generating_family_qcohCohomology_affineChaotic` transports both properties along the equivalence to the subcategory with quasi-coherent cohomology. The factoring property does not say that only finitely many summands are used, and the equivalence here does not compare the Zariski and chaotic topologies. The right adjoints of Tag 0GZ0 part (3) on this subcategory, listed in the module docstring, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 20 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.affineChaoticDerivedQuasiCoherentEquivQC_functor_comp_ι`, `AlgebraicGeometry.affineChaotic_qcohCohomologyProperty_isTriangulated`, `AlgebraicGeometry.exists_isTriangulated_rightAdjoint_affineChaoticDerivedQuasiCoherent`, `AlgebraicGeometry.exists_iso_preadditiveYoneda_affineChaoticDerivedQuasiCoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
