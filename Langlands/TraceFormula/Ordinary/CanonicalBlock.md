# From the unnormalized forward operator to a normalized block

Arthur, *Canonical normalization of weighted characters and a transfer
conjecture*, §2, pp. 4–6, defines the density by the reciprocal product of
the two rank-one normalizations and uses the half increment in the canonical
family preceding (2.4). The same family appears in the comparison following
(3.14) of *A stable trace formula I. General expansions*, pp. 47–48.

`forwardFactor` and `densityFactor` are the scalar products over the roots
reversed between the reference chamber and $Q$. In the reference coordinate,
a reversed root contributes the negative orientation $n$ to the forward
normalization and $(pn)^{-1}$ to the density, with $p$ the positive
orientation. All arguments include the base parameter. `densityShift` is
the relative density at half the increment. The identity `fixedRatios_eq`
expresses the fixed scalar as
$$
 r(0)^{-1} r(\Lambda)\, \mu(0)^{-1}\mu(\Lambda/2).
$$
It follows by distributing products and inverses over the roots and checking
the two signs. On the set specified by `PhaseFactors`, continuity and
nonvanishing of each negative factor at its center give nonvanishing of
the forward product near zero.

`CanonicalBlock` specifies a finite block for a vector $y$. Its forward
operator $J(t)$ acts on source coordinates by a scalar $r(t)$ times a
matrix in target coordinates. The matrix has `UnitaryBlock` bounds. The
center operator is injective and the specified vector $z(t)$ satisfies
$$
 J(0)z(t)=m(t)J(t)y
$$
near zero, where $m$ denotes the relative density. These are hypotheses
on the operators. `CanonicalBlock.normalized` replaces $J(t)$ by
$r(t)^{-1}J(t)$ where the scalar is nonzero, preserving injectivity at
the center. Its action identity acquires the scalar $r(0)^{-1} r(t)m(t)$.
For increments continuous at zero and vanishing there,
`PhaseFactors.normalize` applies the product identity and the preceding
nonvanishing argument to obtain an `IntertwiningBlock` with precisely the
fixed scalar of the phase construction on the retained set.
