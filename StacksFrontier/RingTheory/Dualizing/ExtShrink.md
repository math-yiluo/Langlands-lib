# Derived localization and Čech terms in a smaller module universe

Module `StacksFrontier.RingTheory.Dualizing.ExtShrink`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring in `Type u` and `f ∈ A`. Localization at the powers of `f` is available in any module universe `w`, independent of `u`, because the powers of one element form a small submonoid. The declarations below specialise the general small localization `Dualizing.smallLocalization` to `Submonoid.powers f`.

In the namespace `Dualizing.PowerTorsionBaseChange`:

- `locModShrink f M`: the `w`-small model of `M[1/f]` for `M : ModuleCat.{w} A`; `locFunctorShrink f` is localization away from `f` as an endofunctor of `ModuleCat.{w} A`, with unit `locUnitShrink f : 𝟭 ⟶ locFunctorShrink f`. Instances make it additive and exact (`locFunctorShrink_additive`, `locFunctorShrink_preservesFiniteLimits`, `locFunctorShrink_preservesFiniteColimits`).
- `isIso_locUnitShrink_of_isUnit`: if `f` acts invertibly on `N`, the unit `N ⟶ N[1/f]` is an isomorphism.
- `locDerivedShrink f` and `locDerivedUnitShrink f`: the induced endofunctor of the derived category and its unit.

In the namespace `Stacks.LocalCohomology`:

- `subsingleton_hom_singleFunctorShrink_of_isUnit_smul`: if `locDerivedShrink g` kills `W` and `g` acts invertibly on `N`, then every morphism from `W` to `N` placed in degree `q` is zero. It is `Dualizing.PowerTorsionBaseChange.hom_eq_zero_of_isLocal`, the derived unit being invertible on `N` in degree `q`.
- `subsingleton_hom_singleFunctorShrink_directSum`: the same for a finite direct sum `⊕ N_j`, each `g_j` acting invertibly on `N_j` and `W` killed by every `locDerivedShrink g_j`.
- For a finite family `f : Fin r → R` generating `I` and a `w`-small module `M`: `cechComplexShrinkXAsDirectSum` writes the degree-`p` term of the small Čech complex as a direct sum; `isZero_extendedCechComplexShrink_X_of_gt` says the integer-indexed complex vanishes above degree `r`; and `subsingleton_hom_singleFunctorShrink_extendedCechComplexShrink_X` says that an object with `I`-power-torsion cohomology admits no nonzero morphism to any term of nonzero degree, placed in any degree.

The module docstring also announces the characterization of the unit as a localization, the vanishing criterion for `locFunctorShrink`, and comparisons with the functors `locFunctor` and `locDerived`; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.3.1 | `locModShrink` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/ExtShrink.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 15 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
