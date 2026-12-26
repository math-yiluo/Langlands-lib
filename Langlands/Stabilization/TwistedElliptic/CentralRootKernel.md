# Geometric root kernels and the centre

`centralRootKernel` proves `CentralRootKernelStatement` from
`Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceSteps`. Let $i:S\to G$
be a maximal torus in a connected reductive group over a field $F$, and let
$y\in S(\overline F)$. Then $i(y)$ belongs to the functorial centre of $G$
if and only if $\alpha(y)=1$ for each pair $(\alpha,\alpha^\vee)$ in
`GeometricRoot.pairs hG i`. This is the geometric point form of the split
root-kernel criterion (Conrad, *Reductive group schemes*, Theorem 3.3.4).

## Passing to the algebraic closure

Put $k=\overline F$, $j=i_k$, and let $t$ be the $k$-point of $S_k$
corresponding to $y$ under `Lie.affineBaseChangeEquiv`. The lemma
`central_iff_overClosure` identifies the two tests for centrality of $i(y)$
and $j(t)$. Naturality of the point equivalence in the target gives the
identification of the points. The two directions of the centre comparison
are `PolynomialPoint.mem_center_of_affineBaseChangeEquiv` and
`PolynomialPoint.affineBaseChangeEquiv_mem_center`. These use base change of
the functorial centre, so this step retains the centre condition on all test
schemes.

The theorem `maximalTorusBaseChange` gives maximality of $j$, and
`toriAreSplit_of_isSepClosed` gives splitness of $S_k$. The group $G_k$ is
connected reductive by `IsConnectedReductive.baseChange_toAlgebraicClosure`.
Thus `splitRootKernelCenter` applies to $j(t)$. It gives an equivalent
condition that some $z\in S_k(k)$ maps to $j(t)$ and every member of
`roots j` evaluates to one at $z$. The closed immersion $j$ is a
monomorphism, so $z=t$.

## Characters and root data

The split criterion uses `characterLattice.pointCharacters`, with values
in the units of the global sections of $\operatorname{Spec} k$.
`GeometricRoot.value` uses `Lie.characterValue`, with values in $k^\times$.
The latter evaluation at $t$ applies the canonical global-sections
isomorphism to the former. `globalUnit_one_iff` applies the inverse ring
map to the underlying elements to reflect equality with one, and
`characterValue_one_iff` specializes this fact to the evaluation of a
character.

For the forward implication, any witness for membership in
`GeometricRoot.pairs hG i` includes a root datum $P$ for $j$. The equality
`Set.range P.root = roots j` in `IsRootDatumOf` puts the first coordinate
in the set tested by the split criterion. For the converse,
`rootDatumExistenceIndependent` supplies a finite root datum $P$ for $j$.
By the same equality each root is $P.\mathrm{root}(a)$ for some index $a$.
Pairing it with $P.\mathrm{coroot}(a)$ gives a member of
`GeometricRoot.pairs hG i`, so the assumed evaluation identities suffice
for the split criterion with witness $t$.
