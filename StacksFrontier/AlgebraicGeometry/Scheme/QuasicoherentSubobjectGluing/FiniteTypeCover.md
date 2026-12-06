# Quasi-compactness of the inclusion of a compact open

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasicoherentSubobjectGluing.FiniteTypeCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A quasi-compact open U in the underlying space of a quasi-separated scheme X has quasi-compact inclusion U → X (`AlgebraicGeometry.quasiCompact_ι_of_isCompact`, assuming `QuasiSeparatedSpace X`). The proof uses that a compact open in a quasi-separated space is retrocompact: its intersection with every compact open is compact. Thus the inclusion is a spectral map, which gives quasi-compactness as a scheme morphism.

The module docstring describes how a quasi-coherent module is the colimit of its finite type quasi-coherent submodules, conditionally on an extension lemma; those results are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 9.1.6 | `quasiCompact_ι_of_isCompact` | special case |
| EGA | IV 1.2.7 | `quasiCompact_ι_of_isCompact` | b′ ⇒ b (immersion form) |
| SGA | 3 VIA 2.6.3 | `quasiCompact_ι_of_isCompact` | more general |
| SGA | 3 VIB 3.7 | `quasiCompact_ι_of_isCompact` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasicoherentSubobjectGluing/FiniteTypeCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_finiteTypeQuasicoherentSubobject_of_section`, `AlgebraicGeometry.exists_finiteTypeQuasicoherentSubobject_section_of_extension`, `AlgebraicGeometry.iSup_finiteTypeQuasicoherentSubobject_eq_top_of_extension`, `AlgebraicGeometry.iSup_finiteTypeQuasicoherentSubobject_eq_top_of_forall_isAffineOpen`, `AlgebraicGeometry.isColimit_finiteTypeQuasicoherentSubobjectCocone_of_extension`, `AlgebraicGeometry.isColimit_finiteTypeQuasicoherentSubobjectCocone_of_forall_isAffineOpen`, `AlgebraicGeometry.restrictTopSectionsIso`, `AlgebraicGeometry.restrictTopSectionsIso_naturality`, `AlgebraicGeometry.sectionsOfTop`, `AlgebraicGeometry.sectionsOfTop_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
