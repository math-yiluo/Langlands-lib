# Haar scaling in filtered exponential coordinates

`ArchFiltered.map_action_and_commutator` is the real and complex version of
the change of variables in `Endoscopy.SimultaneousTransfer.FilteredJacobian`.
The proof adapts the filtration argument of `Endoscopy.Weighted.UnipotentBijectionProof`
and uses `abs_realAlgebraNorm` from
`Representation.NormalizedIntertwining.Archimedean.RectangularHaarScaling`.

Let $V$ be a finite-dimensional normed space over an `RCLike` field $F$,
with a filtration $W_0=V\supseteq\cdots\supseteq W_r=0$. A measurable map whose
increments along $W_i$ equal the increment of the argument modulo
$W_{i+1}$ preserves additive Haar measure. To see this, split off a
complement to $W_1$. The map translates the complement coordinate and
acts on each fiber by a map satisfying the same condition for the shorter
filtration. Induction, product integration and Haar uniqueness give the result.
For an invertible linear part $A$ preserving the filtration, each restriction
$A|_{W_i}$ is injective, hence surjective by finite dimensionality. Thus
$A^{-1}$ preserves the filtration. Composing on the left with $A^{-1}$ reduces
the map to the preceding case. The real change-of-variables theorem then contributes the
inverse absolute real determinant. Restriction of scalars expresses that
determinant as the field norm. Its absolute value is $|\det A|_F$ by the
real and complex cases of the algebra norm formula. In particular the complex
factor is the square of the modulus.

In the specified group coordinates, multiplication has additive increments
on the successive quotients. In particular, left translations preserve the
transported additive Haar measure, so it is Haar on the group. An automorphism
acting by $A$ scales Haar by the inverse absolute determinant under
pushforward. The commutator $u\mapsto\varphi^{-1}(u^{-1})u$ has linear
part $1-A^{-1}$ on the successive quotients. Indeed in product coordinates
$m(x,y)=E^{-1}(E(x)E(y))$ it acts by $x\mapsto m(-A^{-1}x,x)$. An increment
$w\in W_i$ contributes $-A^{-1}w+w$ modulo $W_{i+1}$. If $A$ has no nonzero
fixed vector, the same determinant calculation applies to this map.
