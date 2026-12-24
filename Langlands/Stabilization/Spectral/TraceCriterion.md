# Separation from trace estimates on the untwisted spaces

`TraceCriterionStatement` gives a sufficient condition for the height-zero identity of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206. It concerns individual labels. It does not require a radius, a Cartan frame, stability of the level under the twist or a Hecke eigencharacter condition on the input values.

For any normalized datum and `ProperFamily` the statement supplies `ProperInputs` and finite enumerations of the Levi and regular classes. Two analytic hypotheses remain.

* `CanonicalDiscreteTraceClass` requires trace class for the action of every adelic test on the canonical discrete spectrum.
* `HasHilbertSchmidtTests` requires that on every untwisted induced source the integrated action of each compact test be Hilbert–Schmidt.

`SeparatesAtEveryLabel` asserts existence of a height slice and the following conclusions on every such slice $S$. Fix `AdelicLevels`, a finite set $V$, any label $s$ and a family of restricted tensors $f_t$. The adelic tests and their normalized restrictions to height zero are integrable. The proper operators realize the prescribed transports and standard intertwiners. The frequency traces are integrable in the sense of `IntegrableTraces` and the individual selected proper compressions on the slice are trace class. For every choice of realizing transports and standard intertwiners, the proper MW sum is integrable and its integral equals `orbitSum`. This is the sum of the proper compression traces with Arthur's weights multiplied by the sizes of the rational Weyl orbits.

`DiscreteTermSeparation` identifies the coefficient at zero with the trace of the selected canonical compression plus this same `orbitSum`. The integrated operator uses `S.measure` on the height-zero slice and `SelectedFourier.shift` by the normalizing character $\xi$. Its twist is `B.U` and the selection uses `levelSelectedParts` at `canonicalLabel` of $s$. The label stays equal to $s$ when $\xi=1$.

The reductions to counted spectra are `nonempty_countedSpectrum_iff_canonicalTraceClass` in `ResidualTraceClass` and `HasHilbertSchmidtTests.countedSpectrum` in `HilbertSchmidtCount`. `CharacterSpectrumStatement` handles the twist in the counts. Applying `trace_estimates_of_countedSpectrum` and `CountedDiscreteSpectrum.rows` to the singleton label set gives the estimates used in `ProperSliceSeparationStatement` and `ProperFibreStatement`. This reduction uses no dimension bound on the full selected span.
