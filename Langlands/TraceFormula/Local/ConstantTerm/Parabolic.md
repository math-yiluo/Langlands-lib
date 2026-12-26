# The constant term on Schwartz–Bruhat functions

Over a nonarchimedean local field, the compactly supported smooth functions on `G̃(F)` are the
locally constant compactly supported functions, `Langlands.HarmonicAnalysis.SchwartzBruhat X`. The
module `Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral` already holds a normalized
constant term for them: `SimultaneousTransfer.ParabolicChart` with its test integral
`ParabolicChart.constant`, which follows the same formula of Waldspurger, *La formule des traces
locale tordue*, §5.4 p. 125, with Haar measures `du`, `dk` given as data and a locally constant
square root `root` of the modulus. This module identifies that construction with
`LeviChart.constantTerm` of the module `Langlands.TraceFormula.Local.ConstantTerm.Basic`, so that
the results proved there for `ParabolicChart` (`SimultaneousTransfer.parabolicTest`,
`SimultaneousTransfer.parabolicOrbit`) apply to the constant term of Mœglin–Waldspurger §I.3.1.

## The chart

`LeviChart.parabolicChart P h du dk` takes a twisted Levi chart `P`, a proof `h` that its
modulus `δ_P` is locally constant, and Haar measures `du` on `U` and `dk` on `K`. It keeps the
maps `i`, `j`, the subgroups `U`, `K` and the topological facts of `P`, and sets

- `adU := P.adU`, so that the field `restrict` is `LeviChart.adU_apply`;
- `root y := δ_P(y)^{1/2}` (`NNReal.sqrt (P.modulus y)`), positive because `mulEquivHaarChar`
  is positive, and locally constant by `h`;
- the field `modulus`, `du.map (adU y) = (root y ^ 2)⁻¹ • du`, comes from Mathlib's
  `mulEquivHaarChar_smul_map` (`mulEquivHaarChar φ • du.map φ = du`) and `root y ^ 2 = δ_P(y)`;
- injectivity of `i` comes from the closed embedding `(m, u) ↦ i(m) u` at `u = 1`.

Over a nonarchimedean field `δ_P` takes values in the discrete set of powers of the residue
cardinality, so a continuous `δ_P` is locally constant; the module takes this as the hypothesis
`h` rather than deriving it.

## Statements

The module contains two statements and does not prove them.

`ConstantTermParabolicStatement`. If `du.prod dk` satisfies the Iwasawa integration formula for
the Haar measures `dg` and `dm` (`IwasawaChart.IsIwasawaMeasure`), then the chart
`parabolicChart h du dk` satisfies the measure convention `ParabolicChart.Iwasawa dg dm`, and its
test integral `ParabolicChart.constant ω f` equals `constantTerm dg dm ω f` for every
Schwartz–Bruhat function `f`. The first part is the same formula up to associativity
(`i(m) (u k) = (i(m) u) k`). For the second, the two integrands and the factors `√δ_P(y)` agree,
and `IwasawaChart.radicalMeasure dg dm` equals `du.prod dk` by the uniqueness clause of
`IwasawaMeasureStatement`.

`ConstantTermSchwartzStatement`. For a twisted Levi chart with locally constant modulus between
Hausdorff twisted spaces, Haar measures `dg`, `dm`, and a continuous character `ω`, there is a
unique `ℂ`-linear map `SchwartzBruhat X → SchwartzBruhat Y` whose values are given by
`constantTerm dg dm ω`. With the existence clause of `IwasawaMeasureStatement` this follows from
`ConstantTermParabolicStatement` and `SimultaneousTransfer.parabolicTest`. It is the
homomorphism `C_c^∞(G̃(F)) → C_c^∞(M̃(F))`, `f ↦ f_{M̃,ω}` of Mœglin–Waldspurger p. 56 over a
nonarchimedean field, with the normalized formula.

Schwartz–Bruhat functions satisfy the continuity and compact support hypotheses of
`ConstantTermOrbitalStatement` in `Basic`. The remaining hypotheses include integrability of the
ambient weighted orbit for the chosen quotient measure. Under `ConstantTermParabolicStatement`
the identity also follows from `SimultaneousTransfer.parabolicOrbit`, with
`root p = δ_P(p)^{1/2}`.
