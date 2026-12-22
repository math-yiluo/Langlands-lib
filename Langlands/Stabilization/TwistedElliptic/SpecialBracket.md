# Restriction to the original group and the special character sum

Labesse, *Stable twisted trace formula*, §§IV.1–2, V.2 and V.3, uses
the bracket of a character on the quasi-split side to specify a character
of \(G(\mathbb A_F)\). The identification uses inner invariance of
abelianized cohomology. `HasInnerAb` describes the resulting map directly
on representatives.

## Computing the bracket

Write \(\psi(g)=\pi(X)t\) in the quasi-split group and lift \(u_\sigma\)
modulo the centre to \(U_\sigma\) on its simply connected cover. The
descent equation is
\(\psi(g)u_\sigma=u_\sigma\sigma(\psi(g))\).
Comparison on the cover gives the equation
\[
 X\,\mathrm{Int}(t)U_\sigma
   = U_\sigma\,\sigma(X)\,w_\sigma,\qquad
 w_\sigma\in T_{\rm sc}(\overline{\mathbb A}_F).
\]
Conjugation is computed by `LiftedConjugation`, allowing local lifts of
\(t\) modulo the centre. The class is represented by \((1,w,t)\) in
the ambient torus complex. `InnerMatches` tests the bracket on these
classes against \(\omega(g)\).

`SpecialBracketStatement` asks that this calculation give the graph of a
continuous homomorphism and detect trivial bracket on the full ambient
image. It also asks that right translation \(x\mapsto x\psi(g)\) be
well defined and multiply the relative class by the image of the
computed ambient class. This is a cochain formulation of the change
of variables in §V.3, p. 526, using the factorization of §IV.2.

## Cancellation in Proposition V.3.1

`Fibre` is the subtype of global characters satisfying the matching
condition. `Volume.characterSum` sums the special orbital integrals over
this subtype. The following part of the argument on p. 527 is proved.

The subgroup \(K_0\) annihilates the full image of relative adelic
cohomology. Since the ambient map factors through that image,
`K₀_le_K₁` gives \(K_0\subseteq K_1\). Multiplication by
\(\chi\in K_0\) therefore preserves the matching condition, and
`permute` gives the permutation with inverse multiplication by
\(\chi^{-1}\).

If \(\chi([x])=z\) on the whole special space, `sum_twist` reindexes
by this permutation and uses `orbital_mul` to obtain \(zS=S\).
`sum_zero` cancels a putatively nonzero \(S\) when \(z\ne1\). These
identities hold for Lean's total sum and do not assert summability.
