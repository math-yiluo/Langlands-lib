# Conjugation on the component group of a parameter

Arthur, *The Endoscopic Classification of Representations*, §1.4
pp. 31–32, considers lifts of a parameter up to conjugacy by the dual
group and up to automorphisms of the datum. The group on p. 32 is

$$\mathcal S_\psi=S_\psi/(S_\psi^0 Z(\widehat G)^\Gamma).$$

`ParameterImage.liftAction` describes the action on this quotient
induced by conjugation. We use the matrix realization of `ParameterImage`
and allow any group of parameters before the Arthur factor.

## Lifts and conjugation

`liftGroup` consists of matrices $x$ for which $(x,1)$ normalizes the
matrix L-group and $x$ commutes with the parameter matrices. This group
contains $S_\psi$. Conjugation by $x$ preserves the kernel of the L-group
projection to the Weil group and hence preserves $S_\psi$. Its restriction
is `liftConj`.

Conjugation is continuous and fixes the identity, so it preserves the
identity component. It also preserves the fixed centre. In fact, to
commute $xzx^{-1}$ past an L-group element one commutes $z$ past the
conjugate of that element by $x^{-1}$. Applying these inclusions to the
inverse gives equality of the transported kernel with the kernel of the
component projection (`liftConj_kernel`). The induced automorphism
sends $[g]$ to $[xgx^{-1}]$ by `liftAction_proj`. It fixes $s_\psi$
since the negative identity in the Arthur factor maps into the parameter
image (`liftAction_s`).

## Twisted representatives

For a twist $\theta$ normalizing the L-group, an element of the
centralizer in $\widehat G\theta$ belongs to `liftGroup`. This defines
`twistedAction` for each such element. By `liftAction_inner`, an element
of $S_\psi$ acts by the inner automorphism of its own class. Two twisted
representatives $x,y$ differ by $xy^{-1}\in S_\psi$. Thus their actions
are equal when $\mathcal S_\psi$ is abelian (`twistedAction_eq`).
If also $\theta^2\in\widehat G$, then $x^2\in S_\psi$ and the induced
automorphism squares to the identity (`twistedAction_sq`).

These are consequences of the coset description on p. 32 and in §4.2
p. 183. Commutativity is a hypothesis of the independence and square
results. Connectedness of the ordinary centralizer is unnecessary for
the construction.
