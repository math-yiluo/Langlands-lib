# Transport of finite presentation across rings

Module `StacksFrontier.Algebra.Module.FinitePresentation.Transport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All rings in the statements are commutative. `Module.finitePresentation_of_compHom_comp`: for ring maps `g : T →+* U` and `p : S →+* T` with `p` surjective and a `U`-module `N`, if `N` is finitely presented over `S` through `g.comp p`, it is finitely presented over `T` through `g`; this is Mathlib's `Module.finitePresentation_of_compHom` applied to the `T`-module structure `Module.compHom N g`.

`finitePresentation_of_ringEquiv`: given `e : S ≃+* S'`, an `S`-module `N`, an `S'`-module `N'` and `φ : N ≃+ N'` with `φ (s • x) = e s • φ x`, finite presentation of `N` over `S` gives it for `N'` over `S'`. Viewing `N'` over `S` through `e` makes `φ` linear; a finite spanning set then spans over `S'`, and its module of relations is carried across the `e`-semilinear equivalence `(s →₀ S) ≃ₛₗ[e] (s →₀ S')` (two private lemmas). `fp_transport` is the case `N = N'` with `φ` the identity: a finitely presented `T`-module is finitely presented over `S` through `e : S ≃+* T`.

`fp_iff_of_finite_fp_algebra` (Tag 0564 in its docstring): if the `P`-algebra `Q` is finite as a `P`-module and finitely presented as a `P`-algebra, and `M` is a `Q`-module with `IsScalarTower P Q M`, then `M` is finitely presented over `P` if and only if over `Q`. From `P` to `Q`: `M` is finite over `Q`, and the kernel of a surjection `(Fin n → Q) → M` is finitely generated over `P`, hence over `Q`. From `Q` to `P`: `Q` is a finitely presented `P`-module, and Mathlib's `Module.FinitePresentation.trans` applies.

The module docstring also announces restriction of scalars of finite modules along a surjection, two-out-of-three in short exact sequences and direct summands; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.4.7 | `fp_iff_of_finite_fp_algebra` | necessity |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/FinitePresentation/Transport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 6 are kept. The 5 left out are not needed by the results for which the extract is made: `Module.FinitePresentation.fst`, `Module.FinitePresentation.snd`, `Stacks.Module.finitePresentation_of_bijective_of_smul_eq`, `finite_restrict`, `fp_two_of_three`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
