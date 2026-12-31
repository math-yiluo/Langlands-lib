# Local data for changing the marked torus

For a single quasi-split chart $L$, `MarkedIndex.TorusData L` consists of
the first two clauses of `EndoscopicPairStatement` at $L$. Every admissible
torus has a model with the same subgroup functor, and every model satisfies
`EndoscopicTorus.Geometric`. The projection `torusData_of_pair` extracts
these clauses. They can also be supplied by `endoscopicTorusModel` and
`endoscopicTorusGeometric` over a number field. The construction of a
marking uses no special point or toral descent at such a point.

For an elliptic endoscopy $A$ and a prescribed embedding $i$,
`A.HasMarkedFrame i` and `A.HasMarkedIndex i` name the existential
conclusions of `MarkedFrameStatement` and `MarkedIndexStatement` at $A,i$.
The former gives a geometric frame with a rational identification of the
coinvariant torus and compatibility with the given embedding. The latter
includes a good index and a lift matching the values of the geometric
characters on fixed cocharacters. These local predicates let the marking
argument pass the witnesses from one step to the next for the same $i$.
