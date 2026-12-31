# Inertia on components of integral twisted orbits

`Langlands.Stabilization.TwistedElliptic.twistedOrbitInertia` proves
`TwistedOrbitInertiaStatement`. Write $K=\overline F$ and $G=L.\mathrm{group}$.
The proof first works with the full geometric centralizer $C$ of $q\theta$.
It concludes with the stronger intermediate assertion that the inertial
difference lies in $C^\circ$ after passage to the given coefficient field.

## The geometric hypotheses

The two range equalities in `QuasiSplitChart.PreservedPair` identify two
representatives of each subgroup functor. Uniqueness of representatives gives
automorphisms of the Borel subgroup and torus compatible with the adjoint
action. Thus `twistedClassZariskiClosedGeneral` applies over $K$. The lemma
`closedClass_of_rational` uses `rationalCoeffEquiv` to transfer the resulting
closed subset description to affine points. No power condition on the twist
is required.

The group $G_K$ is connected reductive by `QuasiSplitChart.reductiveClosure`.
Smoothness and connectedness give the domain property of its coordinate ring
by `CharacterLatticeProof.isDomain_coord`. The closed representative
`Centralizer.full` is affine and smooth in characteristic zero. By its defining
equalizer, the equation $d^{-1}q\theta(d)=q$ puts $d$ in its image. The proof
of `mem_full` rewrites this as $q\theta(d)q^{-1}=d$ using the constant point
attached to $q$.

## Uniformity and transport

Apply `OrbitInertia.finiteTests` with $H=C$. Its proof uses an ultraproduct of
valued fields, a lift of the orbit point over a valuation ring containing $K$,
and the closed equations for components outside $C^\circ$. The details are in
`TwistedOrbitCompact`, `TwistedOrbitValuation`, `TwistedOrbitLifting`,
`TwistedOrbitGeometry` and `TwistedOrbitComponent`.

Let $D$ and $S$ be the resulting finite coefficient and function sets.
Choose the fixing subgroup of $F(D)$ for $W$. It is open in the Krull topology
since $F(D)/F$ is finite. For $\sigma\in W$, the compatibility of $\tau$ with
$e$ implies that $\tau$ fixes $e(D)$. Give $E$ its $K$-algebra structure via
$e$. The comparisons `res_const` and `res_orb` identify the affine base change
of the constant point and its orbit with the formulas in the statement.
Apply the tests to the two points corresponding to $g$ and $\tau(g)$, obtaining
neutral membership of $c=g\tau(g)^{-1}$.

By `Centralizer.neutral_le_stable`, this gives membership in the geometric
stable centralizer at $q$. If $q^y=r$, then $r^{y^{-1}}=q$.
`StableModel.range_conj` applied to the model at $r$ and to $y^{-1}$ expresses
$c$ as conjugation by $y$ of a point from the model after base change.
Transporting this equality to $E$ gives the required image membership for
$e(y)^{-1}ce(y)$. The choices of $D,W,S$ precede every choice of $y,r$ and
of the model.
