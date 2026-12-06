# Rank of the tensor-product stalk

Module `StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.RankOneTensorMonoid`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definition `tensorModules` gives the sheaf tensor product as a module sheaf on a scheme. At a point where the two factor stalks are free over the local ring, `finrank_stalk_tensorSheaf` shows that the rank of the tensor-product stalk over that local ring is the product of their ranks. No integrality or finiteness hypothesis is made. The proof transports the rank along the imported stalk comparison `tensorStalkIso`, (F ⊗ G)ₓ ≅ Fₓ ⊗ Gₓ of Tag 01CB, and applies the product formula for free modules. The three stalk module structures are explicit parameters, each required to equal the scalar action of Tag 01CB, for which that comparison is linear.

The module docstring announces the commutative monoid of isomorphism classes of rank-one coherent reflexive modules under the hull tensor product (part of Tag 0EBL); the file contains none of it and no reflexive hull.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/RankOneTensorMonoid.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 2 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
