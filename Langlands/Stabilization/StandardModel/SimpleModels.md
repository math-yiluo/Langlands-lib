# Matrix coordinates for the simple multiplicity factors

In the tensor decompositions of Arthur, *The Endoscopic Classification of
Representations*, §4.6, p. 215, Lemma 4.6.1, (4.6.2), and Mok, *Endoscopic
classification of representations of quasi-split unitary groups*, §5.8,
pp. 141–142, Lemma 5.8.1, (5.8.9), the centralizer acts by irreducible
representations $\lambda_\kappa$. `SimpleModelsStatement` expresses the
change of basis from the invariant subspaces used in `MultiplicityForms`
to matrices of such representations. It works for any group and any two
finite-dimensional complex matrix representations $A,B$.

* A nonzero simple subspace $S$ of the action $X\mapsto A_g X B_g^t$
admits a `Model`. This gives a positive integer $l$, a representation
$\rho$ in $\mathrm{GL}_l(\mathbb C)$ satisfying `SimpleFactor`, and an
intertwining linear equivalence $e:\mathbb C^l\to S$. If the group is
topological and $A,B$ are continuous, then $\rho$ is continuous.
* If a bilinear form $b$ on the ambient matrix space is invariant for
the two actions associated with $A,B$ and $C,D$, and pairs $S$ perfectly
with $T$, then any two corresponding models are `Partners`. Their
coordinate pairing $(x,y)\mapsto b(e x,e' y)$ is an invariant perfect
pairing. It identifies either representation with the dual of the other.
* If $S$ is the internal direct sum of a finite family of simple $U_k$,
choose a model $(l_k,\rho_k,e_k)$ for each. For any complex vector space
$N$, `Distributes` gives a linear equivalence

$$
\bigoplus_k (\mathbb C^{l_k}\otimes N)\longrightarrow S\otimes N
$$

sending a pure tensor $x\otimes y$ in the $k$th summand to
$e_k x\otimes y$, using the inclusion into $S$. Thus the same change of
basis works for all parameter and plane factors. The finite direct sum
is implemented as a dependent product, allowing an empty family.
