# Scalar action of a central subgroup

The central restriction in Arthur, *A stable trace formula I. General
expansions*, §3, pp. 39–40, (3.5)–(3.6), uses representations with a
specified central character. Here the central character of an irreducible
unitary class is constructed directly from its action on a closed
irreducible space. The argument applies to any central subgroup $Z$.

For $z\in Z$ the restricted action commutes with the group. The bounded
operator form of Schur's lemma
`L2Factorization.boundedIntertwiners_self_eq_smul` makes it a scalar.
Applying it to a unit vector shows the scalar has norm one. The same
vector detects the identity and multiplication laws, giving
`UnitaryModel.exists_character`. The scalar is the diagonal matrix
coefficient at this vector, hence is continuous by strong continuity.
It is one wherever the ambient action is trivial.

`UnitaryClass.centralCharacter` uses the representative of the class.
`centralCharacter_eq_iff` characterizes its equality with any given
character by the intrinsic `HasCharacter` property. In particular this
choice does not affect the character, since `HasCharacter` is preserved
by unitary equivalence and a scalar action has a unique character.
