# Integral character extension for a torus resolution

Let $S$ be `toralPart` in `ResolutionKernel`, $I$ the resolved group, and
$C_I$ the simply connected cover of the derived subgroup of $I^\circ$.
`ProductCover` records an fpqc homomorphism $m:H\to I$ with two
homomorphisms $z:H\to S$ and $d:H\to C_I$ whose images multiply to $m$.
The purpose of this hypothesis is to do descent on a group where both
factors are defined. The construction allows $S$ and $I$ to be disconnected.

The resulting character sequence

$$
0\longrightarrow X_F^*(I)\longrightarrow X_F^*(S)
  \longrightarrow X_F^*(S_{\rm sc})
$$

is exact at the first two character groups. Here $S_{\rm sc}$ is the
chosen maximal torus of $C_I$, and the last arrow uses `derivedTorus`.

* `restrict_cover` uses `IsDerivedSubgroup.characterRestrict_eq_zero` to
  eliminate the second factor. Since $m$ is an epimorphism, it follows that
  restriction to $S$ is injective.
* Let $\chi$ kill $S_{\rm sc}$. If $m(x)=y$ lies in $S$, the image of
  $d(x)$ equals $z(x)^{-1}y$. By `toralPart_comap_derived`, $d(x)$ comes
  from $S_{\rm sc}$, so $\chi(z(x))=\chi(y)$. `eval_lift` proves this
  on arbitrary test schemes. In particular $\chi\circ z$ kills the scheme
  kernel of $m$. `descend` applies `FpqcHomDescent` to obtain a character
  of $I$ without taking any positive multiple of $\chi$.
* `mem_range_iff` verifies that this character restricts to $\chi$ by
  applying the same identity on the pullback of $m$ along $S\to I$. The
  projection to $S$ is again fpqc. The other implication follows from the
  square `derivedTorus_comp` and triviality on the derived group.

`ProductCover.characterEquiv` specializes this internal exact sequence to
the case $X_F^*(S_{\rm sc})=0$.
