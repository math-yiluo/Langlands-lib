# Admissible monomorphism replacements for DG module maps

Module `StacksFrontier.Algebra.DifferentialGraded.Module.AdmissibleFactorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring. For a map α : K → L of right DG A-modules, `DifferentialGradedModule.exists_factorization_isAdmissibleMono` gives K → L′ → L with composite α. The first map is split on graded modules; the projection π : L′ → L admits a DG section s with πs = id and sπ homotopic to id. In particular, `IsHomotopyEquivalence` requires a DG inverse only up to homotopy, but π has the stated strict section.

The intermediate module is the cone of the zero map from Cone(id_K)[−1] to L. In its coordinates K maps by α and the inclusion into Cone(id_K); the first coordinate in the identity cone supplies the graded retraction, and the contracting homotopy of that cone gives sπ ∼ id.

`exists_admissibleMono_sequence` replaces any sequence of n arrows by admissible monomorphisms, with componentwise homotopy equivalences to the original objects and strictly commuting squares. Inductively factor the composite from the last replacement object to the next original object. The assertion is for finite sequences.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09JW](https://stacks.math.columbia.edu/tag/09JW) | `exists_factorization_isAdmissibleMono` |  |
| [09JX](https://stacks.math.columbia.edu/tag/09JX) | `exists_admissibleMono_sequence` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/AdmissibleFactorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
