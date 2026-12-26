# An integral construction of split coordinates

The comparison of the moving real spaces in Labesse (2004), V.1 p. 521, and Mœglin–Waldspurger (2016), vol. 2, VI.5.1 p. 693 and VI.6.2 p. 706, can be reduced to a pairing on the full character module of the dual centre. This is a linear algebra construction using the character conventions of `Coefficient.Global` and the actual rational-character dual of `Global.AdelicCharacterLog`.

Write $M$ for the character module of the dual centre in `C.G` and $X$ for the rational characters of the group scheme $G$. A `RationalPairing θ C` consists of an integral pairing $X\times M\to\mathbb Z$ whose map from $X$ to $M^*$ is injective with image exactly the Galois-invariant functionals. It requires the adjointness relation

$$\langle\chi\circ\theta,x\rangle=\langle\chi,C.\mathrm{pull}(x)\rangle.$$

These conditions express the input needed from the dual group. The construction here does not prove the existence of this pairing for a given pair of groups.

## Descent

Each functional factors through the Galois coinvariants by invariance. It kills torsion since the target is $\mathbb Z$. Write $S=M_\Gamma/\mathrm{torsion}$ for `C.G.splitLattice`. This gives a linear map $X\to S^*$. The composite with the map from $M$ to $S$ recovers the original functional, proving injectivity. Conversely every linear form on $S$ pulls back to a Galois-invariant form on $M$, and the map $M\to S$ is surjective. This proves surjectivity and gives the integral equivalence `lattice`. Pulling back along the same surjection and using `C.descends` proves `lattice_adjoint`.

## Real extension

The lattice $S$ is finite free, being the torsion-free quotient of a finitely generated abelian group. Evaluation into the double dual and the dual of `lattice` identify $S$ with $X^*$. The tensor–Hom equivalence for the finite free module $X$ now gives

$$\mathbb R\otimes_{\mathbb Z} S \longrightarrow \operatorname{Hom}_{\mathbb Z}(X,\mathbb R),
\qquad r\otimes s\longmapsto (\chi\mapsto \mathrm{lattice}(\chi)(s)\,r).$$

`evalReal` verifies real linearity on pure tensors and sums. `evaluate` specializes it to the split lattice. The descended adjointness identity proves equivariance, first on pure tensors and then by additivity. The inverse is the equivalence in `coordinates`. Subtracting the identity gives the sign convention required by `SplitCoordinates`, so `SplitCoordinates.jacobian_eq` applies without a separate real comparison hypothesis.
