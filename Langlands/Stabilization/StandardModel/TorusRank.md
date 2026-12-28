# Existence of maximal tori and full Weyl fibres

`MaximalTorus.exists_over` extends any torus in the identity component
of a complex matrix group to a based maximal torus. Two facts about the
rank of a chart give the argument.

* `bound` uses the weight projections of `CentralTorus`. The nonzero
  projections are linearly independent over $\mathbf C$, since left
  multiplication by one of them isolates its summand in any relation.
  Evaluation of their characters gives an injection from the parameter
  torus to a product of copies of $\mathbf C^\times$ indexed by these
  projections. Indeed their values determine the matrix, which determines
  the chart parameters. Counting torsion by `TorusIsogeny.torsion` bounds
  the rank by the number of nonzero projections, hence by the dimension
  of the matrix space.
* `rigidity` proves that a torus contained in one of no larger rank is
  equal to it. Counting torsion first gives equal ranks. The induced
  injection on points pulls characters back by a square integer matrix
  by `WeylCoordinates.pull` and uniqueness of characters. If that matrix
  were singular, `TorusLattice.singular` would give an integral
  one-parameter subgroup killed by every pulled back character. Choose
  its parameter to make one coordinate $-1$, contradicting injectivity.
  For a nonsingular matrix `TorusLattice.image_full` proves surjectivity.

Choose a containing torus with largest rank, then apply rigidity and
`TorusChamber.based`. Starting with the trivial torus gives `exists_based`.
For reductive groups `exists_weyl` now applies `MaximalTorus.of_based`
to supply a full Weyl fibre without a conjugacy assumption.
