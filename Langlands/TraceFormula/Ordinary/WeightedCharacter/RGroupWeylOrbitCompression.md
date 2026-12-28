# Uniform compression over a discrete-series orbit

`RGroup.WeylOrbitCompressionStatement` concerns a connected reductive group
over a nonarchimedean local field. Take a semistandard parabolic with Levi
$M$ containing the centralizer of the given maximal split torus and radical
$N$. Let $z$ be a central point of $M$ obtained by evaluating a presenting
cocharacter at a parameter whose powers tend to zero. Let $B$ range through
the unitary unramified orbit of one irreducible admissible representation
square integrable modulo the split center with the given Haar measure.
Write $E$ for the normalized induction of $B$.

On the fixed vectors for a compact open subgroup $K$ in Iwahori position
with contraction by $z$, take the operator
\[
  T=\delta_P(z)^{-1/2} e_K E(z),
\]
where $e_K$ denotes compact averaging. Suppose we have a nonzero map $f_v$
from the normalized Jacquet module of $E$ to an irreducible $M$-module
$Y_v$ for each class in the finite relative Weyl transporter quotient of
$M$ with itself. Assume $z$ acts on $Y_v$ by a unit scalar $u_v$ of
absolute value one. Compose $f_v$ with the Jacquet projection on $E^K$
to obtain $H_v$.

The proposed conclusions are as follows.

* $H_v T=u_v H_v$, and the image of $H_v$ equals $Y_v^{K\cap M}$.
* Whenever no equivalence $e:Y_v\to Y_w$ satisfies $f_w=e f_v$, the two
  maps jointly cover the product of the two fixed spaces. This includes
  the case of coincident scalars.
* When the scalars are pairwise distinct, every eigenvalue with a nonzero
  eigenvector in the joint kernel of the $H_v$ has absolute value at most
  $\rho$ for some $0\leq\rho<1$ independent of $B$, $K$ and the quotient
  maps.

This internal specialization of the Jacquet lifting and compression criteria
uses the weak Jacquet length bound for a common Levi and the uniform
central exponent bound for tempered inductions. It isolates the spectral
and lifting conditions used in the finite-dimensional argument for the
independence of intertwining operators. It leaves construction of the
quotient maps as a separate question.
