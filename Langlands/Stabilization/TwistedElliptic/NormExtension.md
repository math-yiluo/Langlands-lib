# Continuous extension from the image of a norm and its translates

This is an auxiliary topological argument for extending characters of fixed adelic classes. A `TorusClass.CompactFactor` on a commutative topological group $B$ specifies a compact subgroup $K$ containing every compact subgroup, a continuous homomorphic retraction $r$ onto $K$, and continuous homomorphisms giving division by every positive integer modulo $K$. The quotient by $K$ is required to be torsion-free. The structure passes to products by taking coordinates. Every continuous endomorphism preserves $K$ by compactness of the image.

`CompactFactor.extend` assumes that $B$ is Hausdorff and $\sigma$-compact. Let $H$ be a closed subgroup, and let $N$ be a continuous endomorphism of $B$ with image in $H$. Suppose that $N$ acts on $H$ as the $n$th power for $n>0$, and that countably many translates of its image cover $H$. Given an algebraic character $\chi:B\to\mathbf C^\times$ continuous after composition with $N$, the theorem gives a continuous character on $B$ agreeing with $\chi$ on $H$.

First, $\chi$ is continuous on $K\cap H$. Equip the countable indexing set of translates with the discrete topology. The relation $x=c_i N(y)$ is closed in the product of $K\cap H$ with the $\sigma$-compact space of pairs $(i,y)$. On this relation the value is the continuous function $\chi(c_i)\chi(N(y))$. The closed-lift argument of `MarkedContinuity` gives continuity at one point by the Baire property, and translation gives continuity everywhere. Compact character extension then gives a continuous $\theta$ on $K$ agreeing with $\chi$ on the intersection.

Let $q$ divide by $n$ modulo $K$, and put $d=N\circ q$. For $x\in H$ we have $x/d(x)\in H$ and
$$
(x/d(x))^n=N(x/q(x)^n)\in K.
$$
Torsion-freeness modulo $K$ gives $x/d(x)\in K$. Thus the continuous character $x\mapsto\chi(d(x))\theta(r(x/d(x)))$ agrees with $\chi$ on $H$. The argument needs no equivariance of the retraction or of division.
