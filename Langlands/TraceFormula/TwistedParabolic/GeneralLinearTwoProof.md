# The two twisted standard parabolics of split GL₂

`Langlands.TraceFormula.TwistedParabolic.generalLinearTwo` proves
[GeneralLinearTwoStatement](GeneralLinearTwoStatement.md) over every field
$F$. It computes the table for every based action and identifies the
minimal parabolic on every test scheme over $F$.

The diagonal torus is maximal split by `isMaximalSplitTorus_diagonalTorus`.
The cocharacter `upperCocharacter F 2` has weights $(0,-1)$, which are
strictly decreasing, and is generic by `upperCocharacter_generic`.
The [simple root calculation](../../GroupScheme/Rational/GeneralLinearSimpleRootsProof.md)
`simpleRelativeRoots_diagonalTorus` identifies the simple system with the
range of the adjacent characters. The only adjacent index is $0$, so this
range is $\{e_0-e_1\}$. The [single-root lemma](SingleRootProof.md) now
gives the full-group endpoint, the assertions about based actions, the two
indices with their signs, and both strict cutoff formulas.

For the minimal parabolic, `standardParabolicEndpoints` gives the dynamic
parabolic of the composite of the cocharacter with the torus inclusion.
By `cocharacterOfWeights_comp_diagonalTorus` this composite is the diagonal
cocharacter with weights $w_a=-a$. The [dynamic matrix formula](../../GroupScheme/Dynamic/GeneralLinearOrbit.md)
`parabolic_diagonalCocharacter` and `mem_blockParabolic` require the entry
$(a,b)$ of the matrix under `GeneralLinear.pointsEquiv` to vanish whenever
$w_a<w_b$. For $a,b\in\{0,1\}$ the inequality holds exactly for
$(a,b)=(1,0)$. Thus the lower left entry vanishes if and only if the point
belongs to the minimal standard parabolic.
