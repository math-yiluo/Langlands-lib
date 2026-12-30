# Dynamic vertices indexed by Euclidean chambers

Fix a connected reductive group over a field, a cocharacter $\chi$
and a split component $A$ of its centralizer. Write $i$ for the
resulting map from $A$ to the group. Give the real cocharacters of
$A$ coordinates in $a$ by $e$. Suppose `IsRootSet R` holds and the
nonzero projections of $R$ onto $a$ are `actualRootVectors i hj.1.1.1 e`.

`GalleryVerticesStatement` assigns a `GalleryVertex` to each chamber
in `parabolics R a`. Its cocharacter is the composite with $i$ of an
integral cocharacter realizing that chamber, and its centralizer equals
the centralizer of $\chi$. For targets $Q,S$ adjacent along $v$, the
assignment has two further properties.

* From every base chamber $P$, either the order $P,Q,S$ or the order
  $P,S,Q$ is distance additive for the associated vertices.
* There is a `DynamicRankOneWall` for $Q,S$ with outer cocharacter
  $i\circ\tau$. A relative root pairs to zero with $\tau$ precisely
  when its Riesz vector belongs to $\mathbb R v$.

The result combines the chamber sign and distance criteria with
rational wall models. Specifying the outer cocharacter relates the Levi
in the wall model to the same normal that indexes the Euclidean
adjacency. The assignment is total on finite sets, with no geometric
condition away from the chambers.
