# Splitting scalar normalizing families at the origin

J. Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§3, pp. 42–44, defines the coefficient by (3.8) and applies splitting to
(3.10) in the proof of Lemma 3.2. This module proves the passage from
the product of families to the two determinant sums and then to the
subtraction formula on p. 44.

## Parameters and limits

Use the real root-space model of `Langlands.GMFamily`, with
$a=\mathfrak a_M$ and $z=\mathfrak a_G$ given by `centralSpace R`.
The imaginary parameter is $i\langle x,\cdot\rangle$ for $x\in a$.
The factor $i$ is included in `theta`. `approach R a` takes $x$ to
zero while avoiding the walls of all nonzero restricted roots. The
density of the complement of these finitely many hyperplanes makes
this filter nontrivial, including in relative dimension zero.

`Family a` records the scalar functions indexed by chambers.
`HasLimits R a c p` requires the face sums `cQM` of $c$ to tend to
$p(L)$ for every face with Levi space $L$. In particular the limit
is independent of the face with that Levi. `coefficient` uses
`limUnder` for the full chamber sum. Its use as a limit requires
convergence, proved for a product in `HasLimits.split`.

## Proof

At a fixed parameter $\Lambda$ off the walls, multiply each prescribed
chamber value by $P(\Xi)/P(\Lambda)$, where $P$ multiplies evaluations
on all nonzero restricted roots. This polynomial interpolation agrees
with the prescribed values at $\Lambda$ and vanishes on every wall.
It gives smooth families to which `alternateSplitting_of_offWalls`
applies. All evaluations in the splitting formula use the same
parameter, so `splitting_at_parameter` holds for arbitrary chamber
functions there.

For each nonzero determinant a regular displacement gives regular
points of the two Levi spaces. The two face sums therefore have
the prescribed limits. For a zero determinant the summand is zero.
The finite sum tends to `convolution R a p q`, namely

$$\sum_{U,W} d_M^G(U,W)\,p(U)\,q(W).$$

By uniqueness of limits, equality of chamber products sufficiently
near zero off the walls implies equality of these sums. `recursion`
uses the outside factor first in (3.10), so $U$ plays the role of
$L_2$ on the left of Arthur's display and $W$ that of $L_1$.
On the other side the fixed-parabolic global factor comes first.
Complementarity forces $W=a$ if $U=z$ and the determinant is nonzero.
It also forces $U=z$ if $W=a$. The determinant at $(z,a)$ is one.
With $q(a)=1$ and the correction $q'$ equal to one at $a$ and zero
elsewhere, the identity gives

$$p(z)=p'(z)-\sum_{U\ne z}\sum_W d_M^G(U,W)\,p(U)\,q(W).$$

The product identity, the limits of the individual families and the
values of the correction are hypotheses of this deduction. Establishing
them for the normalizing factors requires additional arguments.
