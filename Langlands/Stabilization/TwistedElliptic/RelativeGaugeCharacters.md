# Derived covers and geometric characters of a z-extension

These are algebraic lemmas for the comparison of two gauge volumes.
Let $Z\xrightarrow{i}H\xrightarrow{p}A$ be a z-extension over a field
$F$, and let $q:H\to T$ be an actual cocenter in the sense of
`Geometry.Building.Kottwitz.Cocenter`. Write $g=q\circ i$.

## Derived group and finite kernel

`coversDerived` starts with a closed representative $C\to H$ of the
derived group and a proof that $C$ is simply connected. The kernel of $p$
is central because its range as a subgroup functor equals the range of
$i$. Choose a representative $D\to A$ by `derivedSubgroupRepresentability`.
Then `IsDerivedSubgroup.isCentralIsogeny_map` for $p$ gives a central
isogeny $C\to D$. The semisimplicity of $D$ follows from
`derivedSubgroupSemisimple`, and `simplyConnectedCentralCoverUniversalProperty`
provides the universal property required by `CoversDerived`.

`finiteKernel` takes $d:\ker q\to H$ as the representative of the
derived subgroup. By `derivedCentralIntersectionFiniteness` the central
intersection inside $\ker q$ has a finite representative $b:B\to\ker q$.
The inclusion $\ker g\to Z\to H$ lands in $\ker q$ on every test scheme
by the definition of the kernel. Its factor through $d$ lands in the
central intersection by centrality of $i$. The two applications of
`factorHom` give $f:\ker g\to B$ whose composite with $d\circ b$ is the
original closed immersion. Hence $f$ is a closed immersion, and finiteness
follows by composition with the structure morphism of $B$.

## Characters

`characterExact` treats any fppf quotient $p$ of connected reductive
groups with kernel represented as the range of $i$. On rational characters,
pullback by $p$ is injective by cancellation of the faithfully flat affine
map. Its image consists of the characters trivial after pullback by $i$.
Indeed $p\circ i$ is trivial. Conversely, triviality on $i$ implies
triviality on the inclusion of $\ker p$ by equality of ranges on its own
test scheme, so `FpqcHomDescent.hom` and `FpqcHomDescent.fac` give descent.

`cocenterBijective` applies `Cocenter.characterEquiv` over an algebraic
closure. The fppf quotient remains a quotient by the derived subgroup
by `derivedSubgroup_baseChange_eq_of_field`. Naturality of the Galois
action on characters then gives `cocenterCharacters`, the isomorphism of
geometric character modules with action. `sameCharactersTrans` composes
two such isomorphisms.

## The contribution of a torus

Suppose now that $F$ has characteristic zero and $U$ is a torus with a
Galois-equivariant isomorphism $u:X^*(U)\to X^*(A)$. Here $X^*$ denotes
geometric characters. In `torusDifference` the input to
`TorusAdditiveInvariantStatement` is the injection

$$ e=(q^*)^{-1}p^*u:X^*(U)\longrightarrow X^*(T). $$

Indeed $q^*e=p^*u$. By `characterExact` over the algebraic closure, the
image of $p^*$ is the kernel of $i^*$. Since $g^*=i^*q^*$ and $u$ is
surjective, the image of $e$ is precisely the kernel of $g^*$. To check
equivariance, apply the injective $q^*$ and use naturality for $q$ and $p$.
Together with `finiteKernel` this gives $w(T)=w(Z)+w(U)$ for any invariant
satisfying the stated additivity, **assuming** the torus input. No volume
or cohomological computation enters this argument.
