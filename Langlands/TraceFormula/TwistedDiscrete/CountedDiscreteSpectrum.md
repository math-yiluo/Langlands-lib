# Trace estimates from the discrete spectrum at finite levels

This module combines the elliptic argument motivated by Müller–Wakatsuki, *On the absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, Theorem 11.1, with the selection in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206. The result is conditional on spectral resolutions and dimension counts on the discrete parts of the representations.

## Two levels

`CountedDiscreteSpectrum` specifies a finite family of infinite adelic directions and, for every compact open subgroup $U$ of the finite adelic group, a `FixedSpectrum` on the discrete part at its adelic image `finiteLevel U`. Thus the differential directions are common to the levels, and the polynomial counting constants and exponents may vary with $U$.

`CompactTest.exists_level` starts from the open subgroup of left invariance in the definition of an adelic test. A compact open subgroup $U$ contained in it exists by `finiteAdelicGroupCompactOpenBasis`. Its image in the full group is compact and acts trivially by left translation on the test. This works for general compact adelic tests.

Independently, the outside level $K^V$ used to define the labels is assumed compact. The local groups $L_p$ defining it are open and each adelic point belongs componentwise to $L_p$ for almost every finite place $p$. In particular the selected closed spans for `DistinctLabels` are orthogonal by `LabelOrthogonality`. Each span is invariant by `SelectedTrace.invariant` and is contained in the discrete part because every irreducible entering each isotypic part belongs to the discrete sum. `CountedDiscreteSpectrum.rows` therefore applies `FixedSpectrum.exists_ellipticRows` at the test level $U$ simultaneously to all the selections made with $K^V$.

## The normalized trace

Use a counted discrete spectrum for the main representation and for each of the proper inducing representations in `ProperTerms`. Assume the automorphism carries the canonical split centre into itself, and the inducing actions are trivial on the central lifts. Use the finite Levi and regular-class index sets and the normalization in `NormalizedDiscrete`.

`trace_estimates_of_countedSpectrum` chooses one test level and a disintegration of Haar measure, then applies `EllipticRows.traceNormEstimate` to the main operator and each proper component. This gives trace class at every frequency and integrable majorants for the trace norms almost everywhere, with summable integrals over the labels. The main central identity follows from `Datum.action_lift`. Applying `labelTraceBound_of_ellipticRows` gives integrability of the individual traces and summability over labels of the integrals of the absolute values of the weighted virtual traces. `traceable_and_labelTraceBound` extracts the pointwise assertion for `piDisc` and this scalar bound together.

The construction needs no prescribed bases of the selected spaces. Existence of the counted discrete spectra, the realization of the proper actions and their central identities remain separate mathematical inputs.
