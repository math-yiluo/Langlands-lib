# Untwisting a free presentation

Module `StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L` be an invertible module on a scheme `X`. If `F ⊗ L^⊗n` is a quotient of a finite free module `𝒪_X^{⊕ι}`, then tensoring with `L^⊗(−n)` presents `F` as a quotient of `⊕_{i ∈ ι} L^⊗(−n)`. This is the step of the proof of Tag 0EBD that turns clause (7) of Tag 01Q3 into clause (8); ampleness plays no role. The file also proves that invertible modules on a scheme are quasi-coherent.

## Definitions and results

- `freeModule X ι`: the free module `SheafOfModules.free ι`, typed as an object of `X.Modules`; `unitModuleIsoUnit`: `𝒪_X` is the monoidal unit; `sheafCondition` is an abbreviation.
- `twistCancelIso`: `(F ⊗ L^⊗n) ⊗ L^⊗(−n) ≅ F`; `unitTensorIso`: `𝒪_X ⊗ L^⊗n ≅ L^⊗n`.
- `isEquivalence_tensorRight`, `preservesColimitsOfSize_tensorRight`: tensoring on the right with `L^⊗n` is an equivalence and preserves colimits.
- `isQuasicoherent_of_isInvertibleModule`: an invertible module on a scheme is quasi-coherent; hence `isQuasicoherent_tensorPowModule` for every integer power.
- `isQuasicoherent_biproduct_const`: a direct sum of copies of a quasi-coherent module is quasi-coherent.
- `exists_epi_biproduct_of_epi_free`: for `ι` finite and an epimorphism `𝒪_X^{⊕ι} ⟶ F ⊗ L^⊗n`, there are a biproduct of `ι` copies of `L^⊗(−n)`, quasi-coherent, and an epimorphism from it onto `F`.

## Proofs

The untwisting applies the equivalence `− ⊗ L^⊗(−n)` to the presentation, moves the free module through it as a coproduct, and cancels the twist with the associator, the isomorphism `L^⊗n ⊗ L^⊗(−n) ≅ 𝒪_X` (Tag 01CU) and the right unitor. Quasi-coherence of an invertible module comes from its being finite locally free of rank one (clause 1 of Tag 0B8M, proved in another file).

## Watch for

- Nothing here is the statement of a tag, and no tag is attached. The tensor powers are the library's integer powers `tensorPowModule`, and invertibility is its `IsInvertibleModule`.
- The direct sum is returned as a bilimit bicone, not as a chosen `⨁`.

## References

Tag 01Q3, Tag 0EBD, Tag 01CU, Tag 0B8M.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.1.1 | `freeModule` | O_X^(I) on a scheme |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleGlobalGeneration/Twist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AmpleGlobalGeneration.freeModule_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
