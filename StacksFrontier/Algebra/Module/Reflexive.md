# The depth bound for a Noetherian normal local domain

Module `StacksFrontier.Algebra.Module.Reflexive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian integrally closed local domain A, `min_two_le_moduleDepth_of_isIntegrallyClosed` gives `min 2 ((ringKrullDim A).unbotD 0) ≤ moduleDepth A A`, that is depth A ≥ min(2, dim A). The private lemma `length_le_moduleDepth` bounds the depth below by the length of a regular sequence in the maximal ideal. If the maximal ideal is nonzero, choose a nonzero element a in it, which is regular because A is a domain; this gives depth at least one, enough when the maximal ideal has height at most one. Otherwise the maximal ideal is not contained in any associated prime of A ⧸ (a), since those primes have height one by normality. Prime avoidance supplies b in the maximal ideal regular on A ⧸ (a), so (a, b) is a regular sequence.

Reflexivity itself is Mathlib's `Module.IsReflexive`. The module docstring announces the theory of reflexive modules (the reflexive hull, torsion-freeness, short exact sequences, `Hom` modules, flat base change, local criteria, normal domains and the example of tag 0EBB); none of these results is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AUZ](https://stacks.math.columbia.edu/tag/0AUZ) | `Module.IsReflexive` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Reflexive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 86 declarations of the source file 2 are kept. The 84 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 22 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 5 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
