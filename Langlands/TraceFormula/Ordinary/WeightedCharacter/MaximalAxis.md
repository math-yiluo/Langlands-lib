# A transverse parameter for a maximal proper parabolic

Let $G$ be connected reductive over a nonarchimedean local field $F$.
Suppose the rational parabolic determined by the cocharacter $\chi$ is
maximal proper in the sense of
`DynamicOppositeMaximalLeviRegularity.IsMaximalProper`. Write $H$ for
its represented Levi, $f:H\to G$ for the inclusion and $D_H,D_G$ for
the additive forms of the actual discrete valuation images.

`MaximalAxisStatement` supplies $k\in D_H$ and an imaginary additive
parameter $v:D_H\to i\mathbb R$ satisfying `TransverseAxis`. This
predicate makes sense for a general morphism $f$ of affine group schemes
locally of finite type. It has the following content.

* The kernel of $D_H\to D_G$ is precisely $\mathbb Zk$. If $k\ne 0$,
  then $v(k)=i$. This allows the trivial kernel as well.
* For every unitary unramified base character $x$ of $H$, the line
  $\tau(z)$ of `complexTwist` through $x$ in direction $v$ has entire
  character evaluations. It restricts at $z=ia$ to the unitary character
  $\rho(a)$ of `unitaryTwist`, with $\rho(0)=x$.
* Every unitary unramified character of $H$ is $(f^*\xi)\rho(a)$ for
  some unitary unramified $\xi$ of $G$ and $a\in\mathbb R$. More
  precisely, for an imaginary parameter $w$ the twist of $x$ by $w$
  admits this expression with $a=\operatorname{Im} w(k)$.

The exponential convention for an imaginary parameter $w$ at valuation
$b$ is $\exp(-w(b)\log q_F)$, where $q_F$ is the residue cardinality.
The real coordinate before exponentiation need not be unique after
exponentiation.

## Origin

This is a consequence of `exists_kernel_coordinates` from
`DynamicOppositeMaximalLeviRegularity` and the imaginary exponential in
`RationalImaginaryParameterQuotient`. It supplies the line hypothesis
of `RankOneFactorsStatement` in the maximal proper case. It does not fix
a sign for the generator or identify it with a specified root or coroot.
