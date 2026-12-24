# Realization of the split torus Satake family

For a Hecke character \(\chi\) and a finite set \(V\) containing its finite
ramification, `awayCharacter` is an algebra character on the outside level
of the split one-dimensional torus. `realizes_iff` identifies its unique
family for `spectrum` with `family χ V h`, the classes of the uniformizer
values. This supplies the unramified label used by the outside coefficient
in the split rank-one case of Arthur, *A stable trace formula I*, §3,
(3.7)–(3.10).

The pullback `onAdeles` is continuous. Split-coordinate naturality sends
rational points to principal idèles, so the character is trivial there.
For unitary \(\chi\) its values have norm one. On an outside point the
infinite component is trivial. The idèle product formula
`multiplicative_product_atInfinity` therefore gives a product over the
union of the finite control set of the character and the nonunit places
of the point. Every place in \(V\) contributes one, and every place
outside both this union and \(V\) contributes one by unramifiedness.
This converts the finite product to the `finprod` over the complement
of \(V\). `eval_family` identifies every factor with a Satake eigenvalue.

The product is one on the outside level, so `lineCharacter` applies.
`hasAway` verifies the full level Hecke algebra action. Commutativity
follows from the idèle coordinate, and `lineCharacter_doubleCoset` then
gives the value on an arbitrary double coset. A single-place insertion
outside \(V\) belongs to the outside group and has trivial components
elsewhere. The product reduces to the one prescribed factor. These two
computations prove `AdelicLevels.Realizes`, and separation of the classes
by their local values gives uniqueness.

`awayCharacter_restrict` compares single-place values after enlarging
\(V\) to \(T\). `change_of_realizes` uses `Satake.change_of_localValue`
to give finite order and the splitting formula for any realized family at
\(T\) whose single-place values agree with those of the enlarged level
character. The results describe the character line and its Hecke labels.
They do not compute multiplicities in a discrete spectral decomposition.
