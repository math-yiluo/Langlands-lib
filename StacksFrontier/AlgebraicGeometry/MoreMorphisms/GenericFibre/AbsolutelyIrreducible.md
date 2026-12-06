# Irreducibility of a polynomial after field extension

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.AbsolutelyIrreducible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose a polynomial over a field is nonzero and its principal quotient algebra embeds in an algebra L. If the tensor product of L with a specified extension field is a domain, the polynomial remains irreducible over that extension (`MvPolynomial.irreducible_map_of_isDomain_tensor`, part of Step D of Tag 0559). Tensoring the embedding is injective by flatness over the base field, and the base change of the quotient is the polynomial algebra modulo the extended polynomial. Hence that principal ideal is prime. The module docstring also announces a version whose hypothesis is geometric integrality of L over K; the file does not hold it.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 9.7.4 | `irreducible_map_of_isDomain_tensor` | a ⇒ b |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/AbsolutelyIrreducible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `MvPolynomial.irreducible_map_of_isGeometricallyIntegral`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
