# Normalized opposite operators for a maximal proper parabolic

Let a cocharacter of a connected reductive group over a nonarchimedean
local field define a maximal proper parabolic with Levi $M$.
`MaximalUnitaryStatement` gives a generator $k$ of the kernel of the map
on valuation images from $M$ to the ambient group, and an imaginary
direction $v$ as in `TransverseAxis`. If the kernel vanishes, $k=0$.
Otherwise $v(k)=i$. These choices depend only on the group data.

Take any smooth Levi representation equipped with `LeviNormalization`,
including irreducibility and square integrability modulo the indicated
split center. An adapted `OppositeCompact` exists. For each such model,
intertwining data and an invariant positive form exist. For every choice
of these, `OppositeCompact.MaximalNormalization` supplies a pole product
$q$ and regular functions $m,d$ as in `FixedNormalization`. The canonical
composite scalar $j$ satisfies $j^{-1}=q^2m/d$ in the rational function
field. Write $Z$ for inclusion of the unitary torus and $\sigma=(m/d)\circ Z$.

## A common coordinate

`TransverseNormalization` gives a single balanced isometric equivalence
$U$ over the unitary torus, invariant under ambient unitary twists. Fix a
base point $x$. Write $\rho(t)$ for its unitary twist by $tv$ and
$\tau$ for the complex twist with $\tau(it)=Z\rho(t)$. Each column of
$U(\rho(t))$ and its inverse is real analytic in $t$. There are opposite
meromorphic factors $r,s$ as in `IsOppositePair`, with
$$
(q^2 m/d)(\tau(z))=(r(z)s(z))^{-1}
$$
near every $it$. Their regularized quotient at $it$ equals the phase
$\sigma(\rho(t))/|\sigma(\rho(t))|$.

For an arbitrary imaginary twist $y$ of $x$ by $w$, put $a=\Im w(k)$.
Then $U(y)=U(\rho(a))$ and
$$
\operatorname{axisRatio}(r,s,ia)=\sigma(y)/|\sigma(y)|,\qquad
q(Zy)^2\sigma(y)=(r(ia)s(ia))^{-1}.
$$
The condition $q(Zy)\ne 0$ is equivalent to both factors being analytic
and nonzero at $ia$. On the respective domains of the two compact
continuations $J,J'$, the forward and inverse maps at $y$ are
$r(ia)^{-1}J(Zy)$ and $s(ia)^{-1}J'(Zy)$. The regularized quotient and
isometry formulas in terms of the transverse coordinate hold even at
zeros of $q$. Inverses in the product identity use Lean's totalized
inverse. The quotient uses meromorphic continuation.

This is a consequence of `MaximalAxisStatement`, `SquareUnitaryStatement`
and `RankOneFactorsStatement`. It relates the opposite-root quotient in
Arthur, *Canonical normalization of weighted characters and a transfer
conjecture* (1998), §2, to actual opposite intertwining operators. It
makes no assertion about compatibility of these choices across different
maximal Levi inclusions.
