# Summing the parameter expansions in triplet descent

`spectralTripletDescent` proves `SpectralTripletDescentStatement`, the
change of indices of Mœglin–Waldspurger X.5.8–X.5.11 on top of the
combinatorial result VI.6.5. Apply the hypothesis `TripletDescentStatement`
to the two representative maps `T.p` and `T.q`, the orbit presentations
`T.presents` and the transport data `T.transport`. The proof uses the
finiteness of the dependent sums over the proper Levis and over the fixed
lifts, and the two changes of summation. The private lemma `finite_fibres`
injects each fibre into the corresponding finite dependent sum; this gives
the finiteness of each `T.H j` and of each set of fixed lifts.

For each Levi series, `hasSum_centralSum` uses a finite enumeration of the
fixed lifts. Multiply each convergent series by the corresponding `iLevi`
factor and add them with `hasSum_sum`. At a nonrelevant entry the resulting
series is termwise zero by `Nonrelevant`, so its sum vanishes; the private
lemma `Nonrelevant.zero` records that the contribution `unprimed` of such an
entry to the third presentation is zero. At a relevant entry
`ExpandsAtLabels.hasSum` applies `hasSum_centralSum` to the outer label sums
and identifies each term by applying it again to the inner source sums, so
the order of the two series is preserved. Multiplying by $b_{m,a}$ and
summing over the finite set of endoscopic data of the Levi with `hasSum_sum`
gives the asserted convergence of `atLabel`.

The private lemma `Weights.first` splits the finite dependent sum in the
first presentation of VI.6.5 by ambient datum and factors out its global
coefficient $z_j$. The private lemma `Weights.third` splits the third
presentation into relevant and nonrelevant parts, drops the zero terms,
groups the relevant terms by Levi and factors out the inverse Weyl order
$n_m^{-1}$ and the coefficients $b_{m,a}$. Chaining those identities with
both changes of summation in VI.6.5 and using uniqueness of the sum of
`atLabel` at each Levi gives the formula.
