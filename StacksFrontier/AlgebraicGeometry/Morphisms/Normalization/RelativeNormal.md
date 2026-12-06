# Normality of the relative normalization

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact, quasi-separated morphism `f : X → Y`, `isNormal_normalization` proves the relative normalization of Y in X is normal when X is normal and every quasi-compact open of X has finitely many irreducible components. Over an affine open of Y, the inverse image in X decomposes into finitely many integral normal pieces. Its section ring is a finite product of normal domains; the integral closure of the base ring in that product is the product of the integral closures in the factors, which are normal domains. These affine charts cover the normalization. No normality assumption on Y is used.

The module docstring also announces the finiteness of irreducible components of the normalization, its decomposition into integral normal schemes and the bijection on irreducible components induced by `f.toNormalization`; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 6.3.6 | `integralClosurePiAlgEquiv` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/RelativeNormal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 16 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
