# Finite irreducible stratifications with the frontier condition

`Langlands.Topology.FrontierStratification X` records a finite partially ordered
set of labels and a map from `X` to this set. Each fibre is irreducible
(hence nonempty) and locally closed. For every label `i`, the closure of its
fibre consists precisely of points with label at most `i`. Thus the smaller
label is the more special one. The index type is in the universe of `X`,
which permits indexing by subsets of `X`.

## Statement

`HoldsOnGenericPieces P` asks that each irreducible closed subset `Z` admit
an open `U` meeting `Z` such that `P` holds on `Z ∩ V` for every open
`V ⊆ U` meeting `Z`. This includes the choice `V = U` and allows further
shrinking to separate different components.

`FrontierStratificationStatement` states the following two facts.

1. On a Noetherian space such a property holds on every stratum of some
   `FrontierStratification`.
2. For any such stratification, a union of strata is closed exactly when its
   labels form a lower set. For a monotone function on the labels with
   values in any partial order, the loci where its value is at most a given
   value are closed, and the equality loci are locally closed. On an
   irreducible space there is a greatest label with open dense fibre.

## Origin and scope

The source is Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), printed p. 94, (5.3.3) and its surrounding
paragraphs, p. 97, §§5.4.6–7, and p. 101, §5.6.5.
The retained edition is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

This is an abstraction of the topological step. In (5.3.3) the property
of interest is finiteness and radiciality over the piece with its reduced
scheme structure. The hypothesis of the first part isolates the supply of
generic pieces from the subsequent Noetherian induction. To obtain the
frontier condition, one can keep a finite family of closed sets to be
respected during induction. Shrink the open pieces on the components to
avoid the other components and any of those closed sets that do not
contain the component. On the remaining proper closed subset add the
component closures to the family. This makes each new stratum lie either
inside or outside every earlier closure.

The second part uses the finite union of the closures belonging to a lower
set. The order on inertia and monodromy is componentwise inclusion. For
an antitone numerical invariant one uses the order dual, giving closed
superlevel sets. The statement contains no geometric assertion that a
particular map admits generic pieces or that any given invariant is
monotone. It supplies no proof of the two topological facts.
