# Proof of the torus comparison

`torusComparison` proves `TorusComparisonStatement`, the torus step
in Arthur, *Unipotent Automorphic Representations: Global Motivation*,
§8, pp. 57–58, for (8.1)–(8.2) of Theorem 8.1 on pp. 54–55.

## The Weyl side

Write $T=G^0$. By maximality the torus of the given Weyl enumeration
equals $T$. Normality of $T$ makes every element of $Tg$ a normalizer,
and all such elements give one right coset. To rule out a nonzero
root, conjugate a coordinate function by a torus point. The function is
unchanged on $T$, hence its slope at the identity on a tangent vector is
unchanged. On a weight vector the conjugation formula in `MatrixTangent`
multiplies this slope by the character. Applying this to a nonzero
entry forces the character to be trivial on every point. Varying each
coordinate shows that the weight vanishes. Thus the positive system is
empty and the Weyl sign is $1$.

## The fixed points and the orbit

Put $M=w-1$ on the character lattice. If $z$ and $y$ are torus
coordinates, denote their corresponding group elements by $t_z,t_y$.
For any $s\in Tg$ the equation

$$
  a(t_y)=(Ma)(t_z)\qquad\text{for every character }a
$$

is equivalent to $t_zs=s t_z t_y$. Indeed, $s$ and the chosen Weyl
representative differ by an element of the commutative group $T$.
The defining equation for the Weyl action evaluates $wa$ on $t_z$
as $a(s^{-1}t_zs)$. Characters distinguish points by evaluation on
the standard basis. Taking $y=1$ identifies the kernel in `TorusLattice`
with $\operatorname{Cent}(s,T)$.

If $\det M=0$, a nonzero integral left null vector $v$ yields the
family $z_i=x^{v_i}$. The chart is continuous by regularity.
Connectedness of $\mathbf C^\times$ then puts every such point in
the connected centralizer. That group is commutative. If its centre
had finite order $N$, every $x^{Nv_i}$ would be $1$, contradicting
surjectivity of nonzero integral powers on $\mathbf C^\times$.
There are no elliptic elements and both sums vanish.

If $\det M\ne0$, `TorusLattice` gives a kernel of order $|\det M|$
and surjectivity on torus points. Applying the equation with $g$ and
$t_y=g^{-1}s$ gives $t_zgt_z^{-1}=s$. A positive power of $g$ lies in
$T$, so the same power of $s$ lies in the finite centralizer. Thus $s$
has finite order and is semisimple by the separability of $X^m-1$ in
characteristic zero. The connected centralizer is trivial. The set
$\{g\}$ represents the unique elliptic orbit, and uniqueness in
`EllReps` forces every allowed transversal to be a singleton. Its
contribution is $|\det M|^{-1}\sigma(1)$, giving the claimed comparison
with the single Weyl summand.
