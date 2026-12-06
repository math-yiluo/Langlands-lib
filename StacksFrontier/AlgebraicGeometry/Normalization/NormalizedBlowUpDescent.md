# Descending sequences of normalized blowups from completion

Module `StacksFrontier.AlgebraicGeometry.Normalization.NormalizedBlowUpDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian local domain whose maximal-ideal adic completion `Â` is normal and Nagata. If `Y ⟶ Spec Â` is reached by a finite sequence of normalized blowups at closed points (`NormalizedBlowUpSeq`), `exists_normalizedBlowUpSeqDescent_of_adicCompletion` gives a proper `X ⟶ Spec A` and a map `Y ⟶ X` with `NormalizedBlowUpSeqDescent`. This predicate records towers of normalized blowups with cartesian comparisons at every step. `NormalizedBlowUpSeqDescent.seqCompletion` recovers the upper sequence, and `NormalizedBlowUpSeqDescent.isPullback` pastes its squares to identify the top stage as the base change of `X` along `specMapAdicCompletion A : Spec Â ⟶ Spec A`.

In each induction step, properness puts the upper closed centre over the special point. The special-fibre point comparison identifies the lower closed centre and pulls its reduced ideal back to the upper centre. Ordinary blowup commutes with the flat base change; its complement of the special fibre upstairs is normal because the blowup is an isomorphism there. Normalization is then finite downstairs and commutes with completion by the normalization comparison. Properness descends through the construction as a composition of a proper blowup with a finite normalization. The assertion supplies a compatible upper sequence with the prescribed top stage, not a comparison indexed by externally specified centres as extra data. The module docstring, and the docstrings of `NormalizedBlowUpSeqDescent` and of the main theorem, also refer to a descent of a sequence given as data (Tag 0BGA), to a separate step lemma and to an accessor for the lower sequence; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Normalization/NormalizedBlowUpDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 18 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
