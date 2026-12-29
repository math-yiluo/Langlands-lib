# Conjugacy of the restricted pairs

Suppose $H\subseteq G$ is a connected reductive closed subgroup over an
algebraically closed field. Let $v,z$ be cocharacters of $H$ with maximal
torus centralizers in $G$. The lemma `WeylRestriction.align` produces an
$H$-point whose conjugation of $v$ gives the same parabolic in $H$ and the
same centralizer in $G$ as $z$.

By `WeylRestriction.preimage` the respective centralizers in $H$ are maximal
tori. The lemma `pair` puts them in Borel pairs with the dynamic parabolics.
Apply `borelPairConjugacy` in $H$. Functoriality of dynamic parabolics and
centralizers under isomorphisms gives the two equalities inside $H$.

For the ambient centralizer, `move_centralizer` transports its torus
representative by conjugation. The key observation in `recover` is that the
ambient centralizer of either cocharacter equals the centralizer in $G$ of
its whole centralizer torus in $H$. Indeed the latter torus maps into the
commutative ambient centralizer, while the cocharacter itself factors through
the smaller torus. Applying this observation to the conjugated cocharacter
and to $z$ gives the ambient equality.
