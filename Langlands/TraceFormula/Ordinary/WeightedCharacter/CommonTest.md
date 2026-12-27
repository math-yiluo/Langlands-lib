# A common positive Hermitian test for the two standard intertwiners

Let $G$ be connected reductive over a nonarchimedean local field. Take
parabolics $P$ and $Q$ defined by cocharacters with the same centralizer
$M$, and a compact open $K$ giving Iwasawa decompositions for both. Give a
nonzero smooth complex representation $A$ of $M$ a positive invariant
Hermitian form. Use its integral over $K$ with probability Haar measure
in both compact induction pictures, conjugate linear in the first argument.

`CommonTestStatement` asserts that there are fixed compact sections $v$ for
$P$ and $w$ for $Q$ and a real $a>0$ such that
$$
  \langle w,J_{Q|P}(z)v\rangle_Q=a,\qquad
  \langle v,J_{P|Q}(z')w\rangle_P=a.
$$
Each equality holds for every `ContinuedPair` in that direction and every
point of its own regular region. Both operators use $A$. The parameters
are independent and the sections and $a$ are independent of the presentations.
The radicals may intersect.

This is a derived form of the compact pairing calculation in
`ActualCommonLeviContinuedTests`. The idea is to use a unit vector and its
Hermitian functional with the same small open subgroup on both sides.
`compactTestMass_swap` in `ActualCommonLeviTestIntegral` explains the
common value. The equality of the two nonzero coefficients fixes the scalar
when comparing a reverse intertwiner to the adjoint of the forward one.
