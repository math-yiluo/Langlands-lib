# Measurability of the spectral coefficient

Arthur, *A stable trace formula I. General expansions*, §3, pp. 45–46,
uses constituent multiplicities in (3.11) and (3.12) before passing to
generic irreducible inductions. The following criterion for the measurable
spaces of `InducingFamilies` works with the entire multiset, including
exceptional twists.

For a target `N`, `TwistLists` provides a sequence of measurable functions
of the target class `π` for every `M ≤ N` and local discrete class `ρ` of
`M`. Their values are relative twists of `ρ`. Every twist for which `π`
occurs must be listed. Repetitions and extraneous entries are allowed.
The multiplicity of `π` must also be jointly measurable in `π` and the
twist. These are additional hypotheses on the inducing data. The list
criterion is an internal way of passing from possible parameters to the
transpose sum in `SpectralCoefficient`.

The fixed index set records `M`, `ρ`, a list position and a copy number.
It is countable by finiteness of the Levi system and countability of the
local discrete sets. An index is valid at `π` if its copy number is below
the multiplicity and no earlier entry gives the same twist. For
measurability of this last test, `OutsideData.parameter` identifies the
twists with a finite-dimensional real space. Choosing the least position
for each twist gives a bijection from valid indices to `Occurrence N π`.
In particular the spectrum is a countable union of measurable sets and
has full spectral measure in the sense of `ae_mem`.

`OutsideData.measurable_weight` uses analyticity of each outside ratio and
countability of the global fibre proved in `DiscreteCountability`. The
bijection reindexes (3.12) as a sum over the fixed indices, with each
summand extended by zero off its validity set. Countable sums into `ℂ`
are measurable with Lean's default value of zero for a nonsummable family.
This argument proves measurability and does not establish absolute
convergence. Finally `measurable_mul` extends the restriction of a test
value from the measurable spectrum. The product is independent of the
extension because the coefficient vanishes outside the spectrum.
