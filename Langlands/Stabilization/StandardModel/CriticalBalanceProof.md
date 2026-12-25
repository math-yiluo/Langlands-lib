# Proof of the critical trace identities

The theorem `criticalBalance` proves `CriticalBalanceStatement` from the
module `Langlands.Stabilization.StandardModel.CriticalBalance`. The proof is
finite algebra. Its inputs are the hypotheses of the statement:
`TwistedBalance.Balanced`, the identification `hQ` of the spectral side of
`FamilyTraces.families` with the full trace sum `∑' e, J.traced … e Y`, and
the `Weighted`, `Away`, genericity and Levi-form hypotheses of the separate
fields of `CriticalBalance.Identities`. The theorem builds the three fields
`single`, `ordinary` and `doubled` of `Identities` from five private lemmas.
It does not use the set $U$ of trace pieces or the surjectivity `he`, except
through the spectral side `Q` that `hQ` relates to the trace sum.

## Collecting the weights

`collect_weights` works with arbitrary `ComponentTerms` `C`, a finite set
$S$ of components, rationals $b$, $k$, $c$ and a rational function $a$ on
`C.S` such that $b\,k\,a(x) = c$ for $x \in S$ and $b\,k\,a(x) = 0$ for
$x \notin S$. It shows that

$$b\cdot\Bigl(-k\sum_{x}a(x)\,\varepsilon(x)\bigl(f_G(\psi,x)-f'_G(\psi,s_\psi x)\bigr)\Bigr)
= c\cdot\sum_{x\in S}\varepsilon(x)\bigl(f'_G(\psi,s_\psi x)-f_G(\psi,x)\bigr),$$

where the right side is `ComponentTerms.signedSum S f`. The constants are
moved inside the sum and the pointwise identity is cast from $\mathbb Q$ to
$\mathbb C$. `Finset.sum_subset` then drops the terms outside $S$, whose
coefficient $b\,k\,a(x)$ is $0$. On $S$ the coefficient is $c$, and the
minus sign turns operator minus endoscopic into endoscopic minus operator.
The left side has the casts $\mathbb Q \to \mathbb R \to \mathbb C$ of the
real constant of `FibreComparison.Compared`.

## The difference at one datum

`at_datum` gives the field `single`. Suppose `Weighted J φ M hs ha h g X S c`
holds with witnesses $b$ and $k$. So `B.iota g = b`, the comparison
`Compared X hs ha h (distributions J φ M g) k` holds, and the weights of
$i_\psi$ satisfy the pointwise identity. By `Balanced.simple` the
`TwistedBalance.difference` at `g` is
$b\,(\mathrm{zeroR} - \mathrm{zeroS})$, evaluated at the member
`J.system.member g Y`. This equals $b\cdot(-(\mathrm{zeroS} -
\mathrm{zeroR}))$. The field `Compared.difference` writes
$\mathrm{zeroS} - \mathrm{zeroR}$ as $k$ times the sum over components
of $i(x)\,\varepsilon(x)\,(f_G(\psi,x) - f'_G(\psi,s_\psi x))$. Here
`FibreComparison.i X h x` is by definition the barred weight
`X.barred.iPsi h.1 (ψ.barredEquiv X.barred x)` of `Weighted`.
`collect_weights` with this weight function then gives
`difference J φ M g Y = c * signedSum S (J.system.member g Y)`.

## Reducing the trace sum

`reduce_sum` takes `Balanced` and `Away J φ M S` for a finite set $S$ of
data in `E`. It shows that `∑' e, J.traced … e Y` equals the finite sum of
the differences over $S$. `Balanced.total` gives this sum once every
difference outside $S$ vanishes. Let `e ∉ S`. If `e` is a simple datum,
`Away` gives equal residual distributions `zeroR = zeroS` at `e`, so
`Balanced.simple` makes the difference `B.iota e * 0 = 0`. Otherwise
`Balanced.other` gives the vanishing. `HasSum.tsum_eq` then identifies the
`tsum` with the finite sum.

## The ordinary identity

For `ordinary`, take `S = {g}` in `reduce_sum`. Then `hQ`, `reduce_sum`
and `Finset.sum_singleton` give `Q.spectral.lhs Y = difference J φ M g Y`.
`at_datum` with the elliptic set `(X.terms hs ha).ell` and weight $c$
rewrites this as `c * C.signedSum C.ell (Q.member Y)`. Here
`Q.member Y` is `J.system.member g Y` by the definition of
`FamilyTraces.families`.

## The doubled identity

Let `d` be a second simple datum with `g ≠ d`. The weights are $1/8$ on
the elliptic set at `g` and $-1/8$ on the whole component group at `d`.

* `companion_value` treats component terms that are `Generic`, with a
  subsingleton component group and endoscopic form at $1$ equal to
  `levi`. In that case `Finset.univ = {1}` and
  `ComponentTerms.signedSum_of_generic` removes the sign and $s_\psi$, so
  $(-1/8)\cdot$`signedSum univ f` equals
  $-(1/8)\,(\mathrm{levi}(f) - f_G(\psi,1))$.
* `at_datum` at `d`, followed by `companion_value` for
  `X'.terms hs ha` at the member `J.system.member d Y`, gives
  `difference J φ M d Y = -extra Y`.
* `at_datum` at `g` gives `difference J φ M g Y = (1/8) * C.signedSum C.ell
  (Q.member Y)`. The rational $1/8$ is cast to the complex $1/8$ with
  `Rat.cast_div`, `Rat.cast_one` and `Rat.cast_ofNat`.
* `add_piece` splits the sum over `Option Q.Gs` in
  `GlobalFamilies.spectralWith` with `Fintype.sum_option`. It gives
  `(Q.spectralWith extra).lhs Y = Q.spectral.lhs Y + extra Y`.
* `hQ` and `reduce_sum` with `S = {g, d}` express `Q.spectral.lhs Y` as the
  sum of the two differences. Since `g ≠ d`, `Finset.sum_insert` and
  `Finset.sum_singleton` split it into `difference J φ M g Y + (-extra Y)`.

Adding `extra Y` cancels the companion term. The doubled spectral side is
therefore the difference at `g`, which is
`(1/8) * C.signedSum C.ell (Q.member Y)`.

The main theorem raises `maxHeartbeats` to the finite value 500000.
