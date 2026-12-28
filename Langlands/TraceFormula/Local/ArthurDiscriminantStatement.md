# The discriminant near a twisted semisimple point

Let $G$ be a connected reductive group over a nonarchimedean local field
$F$ of characteristic zero, and let $\theta$ be an automorphism of finite
geometric outer order. Take a rational twisted semisimple point $s\theta$
with `SemisimpleModel` $S$. Write $Z$ for the full centralizer represented
by $S$, $H=Z^\circ$, and $j:H\to G$ for the natural map.

`ArthurDiscriminantStatement` asserts that for all $x$ sufficiently close
to $1$ in $G(F)$ and centralizing $s\theta$, there is a $z\in H(F)$ with
$j(z)=x$ and
$$
  d_{G,\theta}(xs)=d_{H,1}(z)\,d_{G,\theta}(s).
$$
Here $d_{G,\theta}(p)$ denotes `sqrtDiscriminant θ p`. It takes the
nonnegative square root of the residue-normalized absolute value of the
determinant of $1-\operatorname{Ad}(p\theta)$ on the Lie algebra modulo its
fixed subspace, then embeds the result in $\mathbb C$. This definition
also gives a value at nonsemisimple points. The statement imposes no
regularity or semisimplicity condition on $z$.

Arthur, *The local behaviour of weighted orbital integrals* (1988),
§6, pp. 251–252, isolates the quotient of discriminant factors in
(6.3) and gives its limit at the identity. The displayed product is a
derived twisted version for a single nonarchimedean field. On the locus
where $d_{H,1}(z)$ is nonzero it makes the corresponding quotient locally
constant near the identity. The product also covers zeros of this factor.
The reason is that `fixedTangent` identifies the Lie algebra of $H$ with
the initial fixed space. On the quotient by this space the determinant
is nonzero at $1$ by semisimplicity, so its absolute value is locally
constant. The determinant on the fixed space accounts for the variation.
This concerns the discriminant factor alone in the limit calculation.
