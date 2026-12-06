# The affine blowup subalgebra in a principal localization

Module `StacksFrontier.RingTheory.AffineBlowup.Valuation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a in I, `affineBlowupAlgebra` defines the R-subalgebra of the localization away from a consisting of the elements y with y·aⁿ = x for some n and some x in Iⁿ, that is, the fractions x/aⁿ with x in Iⁿ. Closure under products uses multiplication of ideal powers, and closure under sums uses a common denominator and the hypothesis a∈I. For a = 0 the localization, hence the subalgebra, is the zero ring. The module docstring describes a valuation ring dominating a local domain as a union of affine blowup algebras; that theorem is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AffineBlowup/Valuation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 1 are kept. The 34 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 11 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
