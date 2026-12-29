# The trace of a twisted diagonal torus representation

For the split diagonal torus of $\mathrm{SL}_2$ over a number field $K$, let
$\pi$ be a unitary class on its adelic norm-one subgroup occurring in the
range of `mainTerm.classOf`. Inflate its model by the canonical norm-one
projection and twist by the circle character `normPhase` obtained from
`HeckeCharacter.unitaryNormPower K t` for $t\in\mathbb R$. This gives
`SplitDual.twistedModel`, with the same irreducible subspace. Its orbit
maps are continuous by continuity of both the projection and the character.

For every compactly supported continuous complex test $f$ on the full
adelic torus, `SplitDual.twistedModel_trace` proves traceability and
identifies the ordinary character at $f$ for `Measure.haar` with
`testTransform (discreteCharacter π hπ) f t`. This is the torus trace
entering the pairing with outside coefficients in the spectral expansion
of Arthur, *A stable trace formula I*, §3. The comparison is derived from
`discreteCharacter_action` and the integral definition of `testTransform`
in `OutsideSplitHeight`. It uses the positive character in the integral.

The general calculation `scalar_trace` works for a unitary model with
scalar action $c$ on its irreducible subspace and a Borel measure finite
on compact sets on a second countable group. The span of the distinguished
unit vector is closed and invariant, hence is the entire subspace by
irreducibility (`scalar_finrank`). Integration therefore gives the identity
operator multiplied by $\int f(g)c(g)\,dg$. The operator is trace class
by finite dimensionality, and its trace is this scalar by the comparison
with the linear map trace and the dimension formula for the trace of the
identity. `twistedModel_act` supplies the scalar action in the application
by multiplying the inflated action by the norm character.
