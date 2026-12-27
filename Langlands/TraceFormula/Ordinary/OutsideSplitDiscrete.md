# From a discrete torus summand to a Hecke character

For the diagonal Levi of split \(\mathrm{SL}_2\), the coordinate
\(\operatorname{diag}(a,a^{-1})\mapsto a\) identifies its adelic group
with the ideles of the number field \(K\). This module derives the
character that supplies the outside parameters of a discrete summand
in the setting of Arthur, *A stable trace formula I. General expansions*,
§3. The normalization extends the action on the norm-one subgroup by the
canonical projection along the real split component.

`SplitDual.normOne_central` shows that the full norm-one subgroup is
central in itself by using the commutative idele group. Consequently
`UnitaryClass.centralCharacter` describes the action of every element
on the irreducible subspace. `SplitDual.ideleCharacter` composes this
circle-valued character with the norm-one projection in idele
coordinates and embeds the circle into the complex units. Continuity
follows from the topological product decomposition and continuity of
the central character. `scalar_action` computes the inflated action on
the subspace.

Assume now that the class belongs to the range of `classOf` for
`mainTerm` on the split torus. A principal idele is the coordinate
of a rational point, which is fixed by the norm-one projection.
`mainTerm.central_rational` gives trivial action there. Transferring
the central character to the occurring model and applying
`UnitaryModel.character_eq_one` proves `ideleCharacter_trivial`.
The character therefore descends to `SplitDual.discreteCharacter`
on idele classes. Its norm is one by construction, and
`discreteCharacter_action` identifies its adelic pullback with the
scalar action. The occurrence hypothesis is used for this descent.
