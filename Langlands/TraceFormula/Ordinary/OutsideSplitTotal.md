# The rational split torus outside pairing summed over all radii

For the split diagonal torus of $\mathrm{SL}_2$ over $\mathbb Q$, take an
ordinary discrete component $D$ and an ordinary torus Hecke test $f$ for
its test compacts. Use the quotient coordinate $X=\mathrm{axis}\cap L^\perp$.
For a family of scalar weights $r_t(\pi,x)$, `totalPairing` is

$$
\sum_{(t,\pi),\ \pi\in D.\mathrm{support}(t)}
\int_X a_{\rm disc}(\pi)\,r_t(\pi,x)\,
\widehat f(\chi_\pi |\cdot|^{ix})\,d\nu(x).
$$

Here $\chi_\pi$ is `orbitCharacter`, and the transform uses `testTransform`
with the character itself in the integrand. `totalTerm` is the integrand.
`totalPairing_hasSum` regroups the sum of the Lean integrals by $t$, giving
`radiusPairing` on each fibre. Integrability is established separately.

For any additive Haar measure on $X$ and $L$ in `leviSpaces roots axis`,
`totalWeight_integrable` and `totalWeight_absolute` apply to the actual
outside factor `radiusWeight` of `OutsideSplitSum`. They give integrability
on each orbit, summability of the integrals of the norms, integrability of
the sum and equality of its integral with `totalPairing`. For $V\subseteq T$
`totalChange_integrable` and `totalChange_absolute` give the same conclusions
for each `changeWeight` indexed by a pair of Levi spaces of the subsystem.
`totalPairing_split` expresses the original pairing as the sum of these
pairings. All weights retain the convention of `OutsideSplitTest` extending
by zero when ramified outside the indicated places.

These are consequences of the integrated splitting for individual orbits in
`OutsideSplitIntegral`. The common finite set in `finite_rationalVisible`
works for all weights since the transform vanishes identically off it.
This yields `totalPairing_finite` and summability for regrouping by radius.
For `totalPairing_absolute`, reduce the sums to this finite set before
integrating. The per-orbit bounds follow from `integrable_outsideAt` and
`integrable_changeTerm` by scalar multiplication. Finally multiply
`testIntegral_split` by the discrete coefficient, sum over the common finite
set and commute the finite sums. The result concerns torus tests and does
not identify a transform of an ambient $\mathrm{SL}_2$ test.
