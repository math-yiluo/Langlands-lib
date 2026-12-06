# Realizing specializations by discrete valuation rings

Module `StacksFrontier.AlgebraicGeometry.Properties.DiscreteValuation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a locally Noetherian scheme, `exists_dvr_morphism_of_specializes` realizes any specialization from x′ to x by a scheme morphism from the spectrum of a discrete valuation ring, taking the generic point to x′ and the closed point to x. If the two points coincide the construction factors through their common residue field, using the polynomial ring over it localized at the variable.

For a strict specialization, `exists_dvr_morphism_of_specializes_with_residueField_equiv` allows the generic residue field to be prescribed as an essentially finite-type field extension of the residue field at x′, with the given inclusion on residue fields. The proof views x′ as a nonmaximal prime of the local ring at x, constructs a discrete valuation ring over the corresponding local quotient with the specified fraction field, and composes its spectrum with the canonical map from the local spectrum to the scheme.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [054F](https://stacks.math.columbia.edu/tag/054F) | `exists_dvr_morphism_of_specializes_with_residueField_equiv` | part (2) |
| [054F](https://stacks.math.columbia.edu/tag/054F) | `exists_dvr_morphism_of_specializes` | part (1) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 7.1.4 | `exists_dvr_morphism_of_specializes_with_residueField_equiv` | special case |
| EGA | II 7.1.9 | `exists_dvr_morphism_of_specializes_with_residueField_equiv` | more general |
| EGA | IV 15.5.2.2 | `exists_dvr_morphism_of_specializes_with_residueField_equiv` | 1° |
| SGA | 3 XV 3.3 | `exists_dvr_morphism_of_specializes_with_residueField_equiv` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/DiscreteValuation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
