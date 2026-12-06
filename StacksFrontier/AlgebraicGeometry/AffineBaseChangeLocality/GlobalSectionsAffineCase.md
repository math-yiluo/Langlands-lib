# Factorization of the canonical base-change map

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChangeLocality.GlobalSectionsAffineCase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative square of schemes with g′ : X′ ⟶ X, f′ : X′ ⟶ S′, f : X ⟶ S and g : S′ ⟶ S, `baseChangeNatTrans_app_eq` expresses the canonical map g^* f_* M ⟶ f′_* g′^* M as three factors: pull back the f-pushforward of the unit for g′, pull back the comparison of the composite pushforwards, and apply the counit for g. This specializes `mateEquiv_symm_natTrans_app`, the unit–given map–counit formula for the mate of a square. The formula needs commutativity, not a pullback hypothesis, and it does not assert invertibility.

The module docstring announces the global-sections comparison for squares of spectra, the affine case and the unconditional base-change assertion of Tag 02KG; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChangeLocality/GlobalSectionsAffineCase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 2 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
