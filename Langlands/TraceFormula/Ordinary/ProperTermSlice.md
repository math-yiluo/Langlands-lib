# The ordinary proper term on the zero fibre

`Langlands.TraceFormula.Ordinary.ProperTermSlice` compares the adelic Fourier
construction in `TwistedDiscrete.NormalizedSliceTrace` with the operator on
the norm-one group in `Ordinary.ProperTerm`. This comparison follows from the
definitions and disintegration in `Ordinary.NormalizedHaar`.

Write $N=G(\mathbb A)^1$ and $dn$ for `ordinaryDatum.fibreHaar hG e`. Thus
$dn$ is the norm-one Haar multiplied by `ordinaryDatum.haarFactor hG e`, so
that the product of $dn$ and height volume maps to the given adelic Haar
under multiplication by the positive lift. For an integrable adelic test $f$
satisfying `FourierRegular` for this slice, `ordinaryDatum.slice_operator_apply`
evaluates the slice operator for an isometric action $\rho$ with measurable
orbits on which the lift acts trivially. Its value at $x$ is

$$\int_N f(n)\rho(n)x\,dn.$$

Indeed, unfold the integrated action. The slice measure is the pushforward
of $dn$ by the inclusion of the closed subgroup $N$. Change variables using
this measurable embedding and evaluate the ordinary split test at height
zero. The central determinant is one.

For ordinary geometric data with a realization `R : AtZero C`,
`AtZero.full_lift` verifies the lift hypothesis using `Ordinary.induced_lift`
on each source space. Fix a proper regular index $i$, with transfer $T_i$
and return operator $I_i$ standard at zero. `AtZero.sliceProper` composes
the slice operator with $I_i T_i$ before spectral compression.
`AtZero.sliceProper_apply` gives the formula

$$\int_N f(n)\rho_{i,\mathrm{source}}(n) I_i T_i x\,dn.$$

Here `AtZero.action` removes the trivial character twist. If $k$ is a
continuous compactly supported test on $N$ agreeing with the restriction of
$f$ almost everywhere for $dn$, then `AtZero.sliceProper_eq` identifies this
operator with `(R.properTerm i).operator dn k`. The proof compares the two
integrands almost everywhere and uses extensionality. This equality of
bounded operators requires no trace or summability assumptions. It does
require the stated realization and Fourier regularity.
