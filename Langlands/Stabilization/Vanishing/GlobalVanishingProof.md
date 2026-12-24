# Proof of the two global vanishings

`globalVanishing` proves [`GlobalVanishingStatement`](GlobalVanishing.md),
Arthur's Theorem 9.1 and Corollary 9.4 in the form stated there. It rests
on the auxiliary theorem `StableInduction.total_zero`, which is stated for
an arbitrary family `B : StableInduction P α` of stable forms.

## Vanishing on every extended test

`StableInduction.total_zero` applies
[`globalSplitting`](GlobalSplittingProof.md) to a missing Levi and a
`StableSplitting B`. Use the finite enlargement and interchange of sums
there. For each tuple on the support of the splitting coefficient, the
corresponding inner sum on that enlargement vanishes by
`StableSplitting.Cancels`. Multiplication by the coefficient preserves
zero. Summing gives `B.total a f = 0` for every index `a` and every test
`f` before restriction to the height domain, so the answer is independent
of the chosen extension.

## The geometric and spectral forms

`geometricForm H B σ f` and `spectralForm H B ψ f` are by definition
`B.total` evaluated at `GlobalTests.extend H f`. Apply
`StableInduction.total_zero` to each. The first application uses the
geometric induction data `B : GeometricInduction P`, their splitting
equations and the stable geometric basis element `σ`. The second uses
their spectral counterparts `B : SpectralInduction P` with the stable
spectral parameter `ψ`. The non-quasi-split assumption records the setting
of §9. Once failure of correspondence is given, the cancellation argument
needs no further use of that assumption.
