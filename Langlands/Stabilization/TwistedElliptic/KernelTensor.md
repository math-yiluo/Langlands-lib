# Cohomology and cochains at a finite Galois level

The first two equations for a total degree-zero cycle of a complex in degrees
$-2,-1,0$ involve a two-cocycle $d$ and a one-cochain $w$. This module
studies these equations in the tensor model for the class coefficients.
Let $G$ be finite, let $A$ carry a Tate class represented by $a$, and let
$f:X\to Y$ be an equivariant map of free integral representations, with
$Y$ finitely generated. Write $N$ for the norm and $c(x)$ for the cochain
`normZeroCochain` constructed from $a$ and $x$. The formula makes sense
for every $x$ and gives $\delta c(x)=a\otimes Nx$ by
`KottwitzFinite.differential`.

## Two parameters

Suppose $\delta w=(1\otimes f)d$. The structure `Form` records

$$
d=a\otimes s+\delta u,\qquad
w=c(x)+(1\otimes f)u+\delta v,\qquad Nx=f(s),
$$

where $s\in X^G$ and $x\in Y$. In `exists_form`, the degree-two
Tate–Nakayama calculation `TorusClass.tensor_surj` first produces $s$ and
$u$. The corrected one-cochain $w-(1\otimes f)u$ has differential
$a\otimes f(s)$. Applying `KottwitzFinite.section_surj` gives $x$ and $v$.

The lemma `compare` concerns two forms whose parameters $x,x'$ agree in
$Y_G$ modulo the image of $X$. Choose $t\in X$ such that $x-x'-f(t)$ is
zero in coinvariants. By `KottwitzFinite.principal_iff`, its norm vanishes
and its cochain is principal, say $\delta y$. Replace $s-s'$ by
$s-s'-Nt$, $u-u'$ by $u-u'+c(t)$, and $v-v'$ by $v-v'+y$. Naturality
of $c$ and the differential formula give a form for the difference with
zero $Y$ parameter. Its invariant parameter belongs to $\ker f$.

## A finiteness calculation

For a finitely generated integral representation $X$, `finite_minus_two`
identifies degree $-2$ Tate cohomology with $H_1(G,X)$. The first bar
chains are finitely generated over $\mathbb Z$, so the cycles and their
homology quotient are finitely generated. The order of $G$ annihilates
Tate cohomology, giving finiteness. When $X$ is also free, cup product by
the Tate class in degree $-2$ gives finiteness of $\widehat H^0(G,A\otimes X)$
by `freeTensorCup`. This last result, `finite_zero`, is used for the
rightmost torus.
