# Objectwise base change of the algebra of an affine morphism

Module `StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.BaseChangeIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : T ⟶ S` be a morphism of schemes and `X` affine over `S`. The canonical map from the pullback to `T` of the algebra `(X → S)_*𝒪_X` to the algebra `(X ×_S T → T)_*𝒪_{X ×_S T}` is invertible by `isIso_baseChangeAlgebraHom`. This is objectwise base change as in Tag 01SA; no flatness of `g` is required.

`overHomEquiv` identifies maps over the base to an affine scheme with maps in the opposite direction between their pushed-forward structure algebras. The source of the scheme map need not be affine. `isAffineHom_pullback_obj_hom` allows the same correspondence to be used after base change. Combined with the pullback–pushforward adjunction for algebras, `algebraEquiv_baseChangeAlgebraHom_comp` identifies precomposition by the canonical algebra map with the pullback universal property for scheme maps. Consequently `bijective_precomp_baseChangeAlgebraHom` proves bijectivity of precomposition into the pushed-forward structure algebra of any scheme over `T`.

Both algebras in the base-change map are quasi-coherent. `isIso_of_bijective_precomp` tests the map against two targets represented by relative spectra, the ones corresponding to its source and target algebras. Surjectivity at the first gives a left inverse after transporting along the representing isomorphism, and injectivity at the second makes it a right inverse. The conclusion is an isomorphism at the specified affine object, not a packaged natural isomorphism. The naturality statement, the two Tag 01SA clauses and the assembled nine-clause structure announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/BaseChangeIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 12 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
