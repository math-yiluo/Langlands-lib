# Compactness under parabolic induction

For a connected reductive group $M$ over a number field,
`CanonicalCompactTests` asks that every smooth compact adelic test give a
compact operator on the canonical discrete spectrum of $M$. The integrated
action here uses `Measure.haar` and the orthogonal compression to the
discrete subspace of the canonical quotient.

`compact_inducedTestOperator` transfers this hypothesis on $M$ to each
smooth compact test on the ambient group $G$, acting in the inducing
parabolic's space with the specified right action at parameter zero.
The proof adapts the translated restriction and measure arguments of
`AveragedTestKernel` and `ParabolicTestKernel` to a qualitative operator
estimate. No bound on the number of representations is part of the
hypothesis.

* `CanonicalCompactTests.exists_parameterKernel` uses
  `exists_translatedRestriction_family` on the translates of the ambient
  test restricted to $M$, weighted by the pullback of the parameter power.
  The continuity lemma for elliptic test families applies already to the
  empty tuple of directions. Each compression is compact by hypothesis.
  Integrating over the auxiliary compact space with its finite measure
  preserves compactness by `compact_integral`. Mapping the average into
  the ambient quotient gives the claimed iterated integral.
* `exists_compact_parabolicKernel` takes the auxiliary space to be a common
  compact support in the radical variable and shifts the parameter by
  minus the half-modulus. It weights the restricted radical measure by
  the Haar scalar of the chosen Levi measure relative to `Measure.haar`.
  Moving this real scalar into the Levi integral and using vanishing off
  the compact support restores both prescribed measures. The operator
  on the full compact picture is compact by
  `compact_continuousOperatorKernel`. This kernel assertion holds for all
  complex parameters.
* At zero, `leviSection_mem_discreteSpectrum` and
  `exists_kernel_compression` identify the induced test operator with
  $J^*TJ$, where $J$ is the compact picture isometry and $T$ the integral
  operator just constructed. Composition on either side by a bounded
  linear map preserves compactness.
