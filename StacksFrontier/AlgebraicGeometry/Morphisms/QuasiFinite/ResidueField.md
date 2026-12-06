# Closed points of fibres and residue-field extensions

Module `StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The canonical extension κ(f(x)) → κ(x) controls closedness of x in the scheme-theoretic fibre of f : X ⟶ S.

- `isClosed_asFiber_of_isAlgebraic_residueField` makes `f.asFiber x` closed if this extension is algebraic.
- `isClosed_of_isAlgebraic_residueField` also makes x closed in X when f(x) is closed in S.
- `isClosed_asFiber_iff_finite_residueField` assumes f is locally of finite type and equates closedness in the fibre with the extension being finite.

Algebraicity makes the residue-field spectrum map into each affine fibre chart that contains the point integral and hence closed. Conversely, a closed fibre point gives a closed immersion from its residue-field spectrum. Local finite type of the fibre over the base field then makes κ(x) a finitely generated κ(f(x))-algebra, so the field extension is finite.

The algebraicity implications apply to arbitrary scheme morphisms. The converse uses local finite type.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01TE](https://stacks.math.columbia.edu/tag/01TE) | `isClosed_asFiber_of_isAlgebraic_residueField` | part (1) |
| [01TE](https://stacks.math.columbia.edu/tag/01TE) | `isClosed_of_isAlgebraic_residueField` | part (2) |
| [01TF](https://stacks.math.columbia.edu/tag/01TF) | `isClosed_asFiber_iff_finite_residueField` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 6.4.2 | `isClosed_of_isAlgebraic_residueField` | sufficiency |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/ResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
