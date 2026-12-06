# The relative pseudo-coherence condition on unbounded derived sections

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.DerivedSectionsUnbounded`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open U of a scheme X, `derivedSectionsUnbounded X U` is RΓ(U, −) : D(𝒪_X) → D(Γ(X, U)), the total right derived functor of sections over U along the quasi-isomorphisms, on the unbounded derived category; `derivedSectionsUnboundedUnit` is its unit, the natural comparison from localized termwise sections to RΓ(U, −) after localization. For f : X → S locally of finite type and compatible affine opens U ⊆ f⁻¹(V), `Scheme.Hom.DerivedSectionsPseudoCoherentOn'` means that RΓ(U, E) is m-pseudo-coherent relative to Γ(S, V), using the finite-type algebra Γ(X, U) induced by f.

`DerivedSectionsPseudoCoherentComparison'` records, for E with quasi-coherent cohomology sheaves (a hypothesis it takes as an argument but does not use in its statement), the proposed equivalence of the global scheme condition, the derived-sections condition on an affine cover and covers of its preimages, and the derived-sections condition on every compatible affine pair. `exists_affineCover_derivedSectionsPseudoCoherentOn'` proves the all-pairs-to-covers implication by taking all affine opens of the base and all affine opens inside each preimage. The other implications are not proved here.

The module docstring also announces a bounded below form of the unit and the agreement of unbounded with bounded below derived sections on bounded below objects, with the resulting agreement of the pairwise condition; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedSectionsUnbounded.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.derivedSectionsPseudoCoherentOn'_ι_obj_iff`, `AlgebraicGeometry.derivedSectionsUnboundedUnitPlus`, `AlgebraicGeometry.derivedSectionsUnboundedιIso`, `AlgebraicGeometry.isRightDerivedFunctor_derivedSectionsUnboundedUnitPlus`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
