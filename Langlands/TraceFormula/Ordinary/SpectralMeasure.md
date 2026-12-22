# The measure on induced unitary classes

The source is Arthur, *A stable trace formula I. General expansions and
asymptotic formulae*, §3, pp. 45–46, (3.11) and the discussion after
(3.12). Work at one radius and one family of levels. For each represented
Levi $N$, use the unitary classes on $N_V^Z$ with prescribed central
character and a given measurable structure. The intended measurable sets
are the Borel sets. `InducingFamilies` takes as inputs

* countable sets of discrete classes on $M_V^Z$,
* Haar measures on the relative twist groups of `RelativeTwists`, with
  mass one on the one-point diagonal,
* the finite multisets of constituents of the inductions to $N_V^Z$ for
  each discrete class and twist, equal to the input singleton for $M=N$,
* almost everywhere measurable choices agreeing with those multisets as
  singletons almost everywhere.

Construction of normalized parabolic induction, generic irreducibility,
measurability and the identification of the discrete classes are separate
representation-theoretic inputs.

`InducingFamilies.spectrum` includes every constituent, even at reducible
parameters. `spectralMeasure` on the ambient class space is the sum over
$M\subseteq N$ of the pushforwards of the relative Haar measures, one per
discrete class, multiplied by $|W_0^M|/|W_0^N|$. The ratio is positive
and finite, and its scalar action agrees with `LeviSystem.weight` on
complex integrals. `ae_spectrum` shows concentration when the spectrum
is measurable. `induced_eq_of_translate` uses Haar invariance to show
that changing each orbit origin by translation and changing the branch
on a null set preserve the measure. `spectralMeasure_split` separates
the sum of point masses on the discrete classes from the proper terms.

`inducedValue` sums the integrand over the multiset with multiplicities.
It agrees almost everywhere with evaluation on the chosen branch. By
countable summation of measures, transport of Bochner integrals, and
finite summation over Levis, `integral_spectralMeasure` gives (3.11)
for every integrable complex function. `integrable_iff` and
`integrable_induced_iff` reduce integrability of a strongly measurable
function to integrability on each orbit and summability over discrete
classes of the orbit integrals of the norms. These results do not assert
that a particular test function satisfies the estimates.
