# Finite-place tests on pairs of rational components

The common torus convention of Arthur, *A stable trace formula I*, §1,
pp. 13–14 of the retained PDF, applies to each rational component.
For the two copies of *A stable trace formula III*, §6, p. 74 of the
retained PDF, we use independent component indices $i,j$ and the common
unitary character on the first factor and its inverse on the second.

Let the base field be a characteristic zero nonarchimedean local field
and the character $\zeta$ be continuous. `RationalTest.heckeFinitePair`
and `schwartzFinitePair` use `TestModel.pairs` with the componentwise
product topology. The Hecke model uses locally constant tests compactly
supported modulo the two central images. The Schwartz model uses the
full finite-place space for the product quotient weights of
`FiniteProduct`, given weights on the individual quotients. Both models
satisfy

$$
 F((i,z_i x),(j,w_j y))
 =(\zeta(z)\zeta(w)^{-1})^{-1} F((i,x),(j,y)),
$$

where $z_i,w_j$ are the images of points of the common torus. This is
the equivariance law for the product of the transported characters.

Restriction of a Hecke test to $(i,j)$ gives an actual
`Hecke.CentralCharacterTest`. In particular `heckeFinitePair_regular`
recovers local constancy and the support condition. The level theorem
for the product group gives a compact open subgroup inside any given
open subgroup under which the restriction is bi-invariant. Applying
`finiteProduct_dense` on each pair and `TestModel.pairs_dense` gives
the continuous injective inclusion with dense range.

`heckeFiniteTensorConj` and `schwartzFiniteTensorConj` combine the
restrictions to $i$ and $j$, using `heckeTensor` with `heckeConj` and
`finiteTensorConj` respectively. Both values at any tagged pair are
$f(i,x)\overline{g(j,y)}$. Thus applying the two single-factor
inclusions before forming the tensor agrees with applying any
value-preserving continuous linear inclusion to the Hecke tensor.
