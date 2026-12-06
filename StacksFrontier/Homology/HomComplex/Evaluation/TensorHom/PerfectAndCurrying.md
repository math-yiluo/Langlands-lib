# Isomorphism criteria for the derived tensor–Hom diagonal

Module `StacksFrontier.Homology.HomComplex.Evaluation.TensorHom.PerfectAndCurrying`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For objects K,L,M in the derived category of modules over a commutative ring, the canonical map K⊗ᴸRHom(M,L)→RHom(M,K⊗ᴸL) is an isomorphism if M is perfect, if K is perfect, or if M is pseudo-coherent, L is bounded below and K has a lower Tor-amplitude bound. The theorem `isIso_derivedTensorHomDiagonal` collects all three cases as one disjunctive hypothesis; the Tor-amplitude bound is the vanishing of the homology of K⊗ᴸN[0] below a for every module N.

For a perfect factor, bounded finite projective representatives supply a duality pairing, reducing invertibility to the tensor–Hom comparison of a dualizable object. The pseudo-coherent case uses the bounded-below model result. The module docstring also announces a currying law transposing composition of derived internal Homs and a fourth, relative K-flat case of the diagonal theorem; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0ATK](https://stacks.math.columbia.edu/tag/0ATK) | `isIso_derivedTensorHomDiagonal` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 7.6 | `isIso_derivedTensorHomDiagonal` | affine case, E perfect |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 10 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 16 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
