# Counting growing modes along an Arthur projection ray

The goal is to count distinct complex rates at a single real threshold
$q$. This deduction combines `GrowingGreenPairing`, `MovingProfile` and
`ArthurProjectionRay` on the canonical automorphic Hilbert space.

For the projection range $S(a)$ write $T_a=1-P_{S(a)}$. Let
$f_j(u)$ be `radialCutoff` for a rate $t_j$ and boundary vector $b_j$,
and put $D_q f=qf-f''$. `HasGrowingRayPairing` asks for two equal-cutoff
formulas for the extensions $e_j$ and their images $z_j$.

$$
\begin{aligned}
\langle T_a e_j,T_a e_k\rangle &=
  \int_a^2 \langle f_j(u), f_k(u)\rangle\,du && (0\le a\le 2),\\
\langle T_0 z_j,T_0 e_k\rangle &=
  \int_0^2 \langle D_q f_j(u),f_k(u)\rangle\,du .
\end{aligned}
$$

`tailPairing` subtracts the conjugate reversed second formula and applies
`radialCutoff.green`. Nesting along the ray reduces mixed cutoffs to the
larger one, giving `movingProfile` from the first formula. The ray's
shifted orthogonality and the cubic strip estimate give negligible
boundary on the kernel of the map with columns $b_j$.

`truncation` also uses the weak frame equations, orthogonality of
$z_j-(q-t_j^2)e_j$ to $S(0)$, and invariance of $e_j$ at a finite level
inside the maximal compact. Commutation of projection with compact
translations keeps the level fixed after compression.

`IsArthurProjectionRay.growingBound` applies the compressed count with
these inputs, a spanning frame and a compact open finite level. For
$R\ge 1$, $q\le R^2$, distinct rates with positive real parts and
$|t_j|\le R$, and nonzero boundary vectors, the size of the finite
family is at most eight times the rank of the boundary map plus
$CR^m$. The constants are uniform in the family, $q$ and $R$. This is a
conditional estimate. Constructing the extensions and verifying the two
integral formulas require further information about constant terms.
