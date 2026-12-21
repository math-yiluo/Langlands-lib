# Weyl coefficients of the critical components

`Langlands.Stabilization.StandardModel.WeylWeightsStatement` states the
finite Weyl calculations used in the critical cases. It works in integral
character coordinates. The input actions are explicit. Identifying the Weyl
data of a given global parameter with these coordinates, and inserting the
coefficient of a twisted endoscopic datum, are separate steps.

## One component

For one component of a complex reductive group, choose a basis of the
character lattice of a maximal torus of its identity component. Let $P$
be the positive roots and let $W$ index the Weyl coset of that component.
Write $A_w$ for the action on characters. In James Arthur, *The Endoscopic
Classification of Representations* (2013), §4.1, p. 167, (4.1.5), the
sign is determined by the roots that change sign. `rootSign` and
`weylWeight` implement the rational expression

$$
\frac{1}{|W|}\sum_{\substack{w\in W\\ \det(A_w-I)\ne0}}
\frac{(-1)^{\#\{\alpha\in P:-A_w\alpha\in P\}}}{|\det(A_w-I)|}.
$$

The denominator $|W|$ includes the singular elements. Arthur uses the real
dual of the character space. Transpose preserves the determinant, and
replacing an integral lattice automorphism $A$ by $A^{-1}$ preserves
$|\det(A-I)|$ since $|\det A|=1$. The definitions accept arbitrary matrices
and root sets. The assertions specialize them to the following actions.

* `rankOneWeight a` uses one positive root with coordinate $a>0$ and the
  two actions $1,-1$. This covers the root coordinates $2$ and $1$ for
  the simply connected and adjoint forms of type $A_1$. Only the reflection
  is regular. It changes the sign of the root and has $|\det(A-I)|=2$,
  giving $-1/4$. See Arthur §4.5, pp. 207–209, (4.5.11)–(4.5.13) and the
  calculation on p. 209, and Chung Pang Mok, *Endoscopic classification of
  representations of quasi-split unitary groups* (arXiv:1206.0882v5),
  §5.7, pp. 134–135, (5.7.12)–(5.7.15).
* `torusWeight x` uses a torus of dimension $q$, so there are no roots
  and each Weyl coset has one element. Each doubled orthogonal block has
  connected torus $\mathrm{SO}(2,\mathbb C)$. In a hyperbolic basis its
  elements are $\operatorname{diag}(z,z^{-1})$, and an element of determinant
  $-1$ interchanges the two lines and acts by inversion. Thus the action is
  diagonal with entries the determinant signs $x_i$. The weight is $2^{-q}$
  when every sign is $-1$ and zero otherwise. This also gives $1$ in
  dimension zero. See Arthur §5.2, (5.2.4) and pp. 265–266.

## The unitary component group

For $q\le r$, `MokComponents.Case1 q r` is the sign group for
$\mathrm O(2,\mathbb C)^q\times\mathrm O(1,\mathbb C)^{r-q}$ modulo the
image of the scalar sign. Its projection `doubleSigns` to the first $q$
coordinates is well defined because the scalar has determinant one there.
The statement identifies the all-negative condition on this projection
with membership in `MokComponents.ell1 q r`, the image of the elliptic
sign vectors. The order of the quotient is $2^{r-t}$, with
$t=\texttt{tIndex}\ q\ r$ equal to zero for $r=q$ and one for $r>q$.
`unitaryWeight` divides the torus weight by the order of this quotient.
It is $1/2^{q+r-t}$ on the elliptic set and zero elsewhere, as used in
Mok §6.2, pp. 160–162, (6.2.1), (6.2.6)–(6.2.8). The arithmetic statement
includes $q=0$ and $r=1$ where applicable, without extending the range of
Mok's global comparison theorem.
