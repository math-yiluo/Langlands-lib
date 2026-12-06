# Universal catenarity of regular and complete local rings

Module `StacksFrontier.RingTheory.Catenary.Formal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isUniversallyCatenary_of_forall_isMaximalCohenMacaulay` proves `Ring.IsUniversallyCatenary R` for a Noetherian ring R whose localizations at primes are maximal Cohen–Macaulay as modules over themselves, by the Cohen–Macaulay criterion `Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ` (Tag 00NM) applied to R as a module over itself. Regular local rings satisfy this criterion by localization, giving `isUniversallyCatenary_of_isRegularLocalRing`.

For a Noetherian local ring precomplete for its maximal ideal, `isUniversallyCatenary_of_isPrecomplete_maximalIdeal` supplies adic completeness and uses the Cohen structure theorem to present the ring as a quotient of a regular local power series ring over a field or Cohen ring. Universal catenarity passes to this quotient by `Ring.IsUniversallyCatenary.of_surjective`. This is the last assertion of Tag 032C.

`Ring.IsUniversallyCatenary` tests only finite-type algebras in the universe of the ring. The module docstring announces formal catenarity and Ratliff's theorem in both directions; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.6.4 | `isUniversallyCatenary_of_isRegularLocalRing` | special case |
| EGA | IV 7.1.11 | `isUniversallyCatenary_of_isRegularLocalRing` | clause (i), special case |
| EGA | IV 5.2.5 | `isUniversallyCatenary_of_isPrecomplete_maximalIdeal` | special case |
| EGA | IV 5.6.4 | `isUniversallyCatenary_of_isPrecomplete_maximalIdeal` | special case |
| EGA | IV 7.1.11 | `isUniversallyCatenary_of_isPrecomplete_maximalIdeal` | clause (i), special case |
| EGA | IV 7.5.3 | `isUniversallyCatenary_of_isPrecomplete_maximalIdeal` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Catenary/Formal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 73 declarations of the source file 3 are kept. The 70 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 14 others belong to declarations left out.
