# Hermitian adjunction at regular irreducible unitary twists

Take two cocharacter parabolics $P$ and $Q$ of a connected reductive group
over a nonarchimedean local field with common Levi $M$. Let $K$ be compact
open and give Iwasawa decompositions for both. Fix a nonzero admissible
smooth representation $A$ of $M$ and an invariant positive Hermitian form
$b$ on it. Integrating $b$ over $K$ with Haar probability measure gives
the compact Hermitian forms, conjugate linear in the first variable.

`CommonAdjointStatement` takes a continued standard operator in each
direction for $A$. Let $z$ be a unitary unramified character in both regular
regions. If both normalized inductions of $A_z$ are irreducible, then
$$
  \langle w,J_{Q|P}(z)v\rangle_Q
  = \langle J_{P|Q}(z)w,v\rangle_P
$$
for all compact sections $v$ for $P$ and $w$ for $Q$.
The two unipotent radicals may have nontrivial intersection.

This derived assertion combines the invariant compact forms of
`ActualCommonLeviCompactNorm` with admissible Schur and the simultaneous
positive compact tests of `CommonTestStatement`. The two positive tests
fix the relative scalar of the adjunction. The statement is restricted to
irreducible inductions and makes no assertion about values at poles.
