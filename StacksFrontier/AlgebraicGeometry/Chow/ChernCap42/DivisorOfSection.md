# A section of an invertible module is determined by any germ on an integral scheme

Module `StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.DivisorOfSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integral scheme X and an invertible L, `eq_zero_of_germ_eq_zero` proves that a global section with zero germ at one point is zero; the invertibility of L is taken in the ringed-space formulation, through a trivialization L ⊗ N ≅ 𝒪_X. The section vanishes on a neighbourhood W of that point. At any other point, choose a section of the inverse module representing a stalk generator. The pairing with the original section vanishes on the overlap with W by `tensorPairing_zero_left` and compatibility with restriction. The overlap is nonempty by irreducibility, and restriction of functions to a nonempty subopen of an integral scheme is injective, so the pairing vanishes on the generator's neighbourhood. At its stalk the generator cancels, giving zero germ of the original section. The sheaf condition then gives global vanishing.

`isInvertible_stacks_of_algebraicGeometry` transfers the invertibility hypothesis from the scheme-module formulation to the ringed-space one used by the pairing construction.

The module docstring also announces that the stalks are free of rank one, that the stalk of L embeds in that of its meromorphic sections, and the meromorphic image of a section; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ChernCap42/DivisorOfSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 3 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.ChernCap42.germ_meromorphicSectionOfSection`, `Stacks.ChernCap42.germ_meromorphicSectionOfSection_ne_zero`, `Stacks.ChernCap42.injective_toMeromorphicSectionStalk`, `Stacks.ChernCap42.isSMulRegular_of_invertible`, `Stacks.ChernCap42.meromorphicSectionOfSection`, `Stacks.ChernCap42.moduleInvertible_grpStalk`, `Stacks.ChernCap42.moduleInvertible_stalk`, `Stacks.ChernCap42.nonempty_stalkLinearEquiv_of_isInvertible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
