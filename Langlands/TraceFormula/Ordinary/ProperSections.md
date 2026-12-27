# Compression on proper Levi branches

Arthur, *A Stable Trace Formula I*, §3, p. 39 and pp. 48–49, uses an
extension of the test in the local weighted character and separates the
remaining twist directions in (3.14)–(3.15). This module derives the
fibre integral identity in a model where the extension is given in
product coordinates. It combines the central quotient comparison,
restriction of chamber operators and Fourier inversion at height zero.

## A single parameter

Let $M\le K\le N$ and fix a spherical discrete label $\sigma$ for $M$,
a twist $\omega$ of $M$ relative to $N$, and a full twist $\tau$ of $N$.
For weighted operators $U$ on the local test space, `ProperModel`
requires the following data.

* An isometry $i$ from the Hilbert space of $U$ onto the outside fixed
  subspace of the selected global sections. The local weight has a
  chamber model `ModelsWeight` relative to the normalized operators
  and this isometry.
* A `SectionAction` $P$ on the local height subgroup which intertwines
  there as specified by `Localizes` for elements central away from the
  selected places. A representation $R$ on the full group of local
  points restricts to $P$ and acts on the height section $s(Y)$ by the
  scalar $\tau(s(Y))$.
* The matrix elements of the local action are the product integrals

$$
 \langle u,U(f)v\rangle=\int\!\int b(Y)f(x_q)
   \langle u,R(s(Y)x_q)v\rangle\,dq\,dY.
$$

Here $b$ is a smooth height bump centred at zero and $x_q$ is the chosen
representative of a local central quotient class. The product formula
is a hypothesis on the extension and its integrated action.

With compatible quotient measures `LevelMeasures`, `ProperModel.action`
identifies this expression with

$$
 B(\tau)\langle iu,T(\widetilde f)iv\rangle,
$$

where $T(\widetilde f)$ is the integrated global action at the selected
label, $\widetilde f$ the norm-one lift, and $B$ the scalar `cutoff`.
Indeed, multiplicativity of $R$ and triviality of $\tau$ on $x_q$
separate the twist from the matrix coefficient of $P$. The iterated
integral of `HeightSection.integral` contributes $B(\tau)$ and
`SectionAction.Localizes.inner_lift` identifies the local quotient
integral with the global matrix element. When all normalized matrix
coefficients satisfy `IsFamily`, `fixed_weight` gives equality of the
compressed weight with the local weight. `ProperModel.compresses`
then uses `FixedModel.compresses` to obtain the operator factorizations.

## Integrating the branch

`BranchModels` requires the measures and almost-everywhere existence of
the ordinary diagonal models and of the proper models above. In the
proper case set $\omega=\mathrm{join}(\xi,\psi)$ for successive relative
twists of $M$ over $K$ and $K$ over $N$. Use the local weighted operators
at the branch representation $\pi_\xi$ and the full twist of $K$ joining
$\psi$ and $\tau$.

Under `NormalizedAxes` the first join preserves measure, so the
regularity of the normalized family holds for almost every $\xi$ and
then almost every $\psi$. For those parameters the compression holds
for almost every $\tau$, and the cutoff has integral one. Together with
`diagonal` this proves `BranchModels.compress`, supplying the compression
hypothesis of `ChamberFactorization.Estimates`. Finally
`BranchModels.integral` applies `BranchCompression.integral`. For almost
every $\xi$, integrating the local trace at $\omega$ over $\psi$ gives
the weighted character of $\pi_\xi$ on $f$. The construction of the
representations, measure normalizations and chamber models remains
separate from this implication.
