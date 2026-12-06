# Fibre and affine criteria for quasi-finiteness at a point

Module `StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Criteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X ⟶ S locally of finite type, quasi-finiteness at x can be tested in the scheme-theoretic fibre over f(x) or on affine coordinate rings.

`quasiFiniteAt_tfae` gives four equivalent conditions.

- `quasiFiniteAt f x` holds.
- The point `f.asFiber x` is isolated in its fibre.
- That point is closed in the fibre and has no proper generalization there.
- For every compatible pair of affine neighborhoods of x and f(x), the induced ring map is quasi-finite at the prime corresponding to x.

The locally finite type hypothesis makes the fibre locally Noetherian and Jacobson. On an affine chart of the fibre this makes a closed point with no proper generalization an open singleton. The affine criterion combines the affine description of quasi-finiteness at a point with the existence of a compatible pair of affine neighborhoods on which the section map is of finite type.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01TH](https://stacks.math.columbia.edu/tag/01TH) | `quasiFiniteAt_tfae` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 6.2.2 | `quasiFiniteAt_tfae` | a) <=> c) |
| EGA | II 6.2.1 | `quasiFiniteAt_tfae` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/Criteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
