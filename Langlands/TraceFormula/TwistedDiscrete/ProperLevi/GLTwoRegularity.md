# Regularity of the two exchanges for the diagonal Levi of GL₂

`GLTwoRegularityStatement` identifies the linear maps in `ProperLevi.Weight`
with the actual action on diagonal cocharacters. It applies over every
commutative base ring, in particular over ℚ. For the exchange matrix \(w\)
we use its inner automorphism. The pinned involution \(\theta\) is the signed
inverse transpose of `Endoscopy.Truncation.PinnedBlocksProof`. In Lean the
composite `θ ≪≫ w` applies the pinned involution first.

For \(v=(x,y)\in\mathbb Z^2\), put
\(\lambda_v(t)=\operatorname{diag}(t^x,t^y)\). The predicate `HasDiagonalDet`
requires a vector \(v'\) for each \(v\) with
\(e\circ\lambda_v=\lambda_{v'}\) as group scheme maps and
\(Lv=v'\) in real coordinates. It also requires that \(L-1\) preserve the
scalar line \(D=\mathbb R(1,1)\) and have the stated determinant on
\(\mathbb R^2/D\).

| Automorphism | \(Lv\) | \(\det(L-1\mid\mathbb R^2/D)\) |
| --- | --- | --- |
| \(\operatorname{Int}(w)\) | \((y,x)\) | \(-2\) |
| \(\theta\) | \((-y,-x)\) | \(0\) |
| \(\operatorname{Int}(w)\circ\theta\) | \((-x,-y)\) | \(-2\) |

These formulas come from conjugating a diagonal matrix by the two
permutation matrices, with inversion in the pinned case. The signs in the
pinning cancel on diagonal entries. The difference of the two coordinates
identifies the quotient with a line. Both exchanges negate the difference,
whereas the pinned involution alone preserves it.

## Relation to the regularity condition

This is a specialization of the normalizer condition in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, X.5.1,
pp. 1204–1205. The statement computes the determinant modulo
\(\mathfrak a_G=D\). To interpret regularity modulo
\(\mathfrak a_{\widetilde G}\), observe that in the ordinary case the
fixed scalar space is all of \(D\). In the pinned case the involution
negates \(D\), so its fixed scalar space is zero and the scalar factor in
the full determinant of \(L-1\) is \(-2\). Thus the nonvanishing test agrees
in both conventions. In particular the pinned **exchange** is regular,
while the pinned involution alone is singular. The determinant in the table
always refers to the quotient by \(D\).
