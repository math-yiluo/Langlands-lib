# Unitary implementation of an action on coefficient tensors

Let $A$ be a nonzero smooth admissible complex representation of a
topological group with compact open subgroups cofinal among open
subgroups. Fix an invariant positive Hermitian form $b$ on $A$. Write
$A^\vee$ for the smooth dual. The coefficient tensor $v\otimes\ell$
represents the operator $x\mapsto\ell(x)v$ and the matrix coefficient
$g\mapsto\ell(\pi(g)v)$. The canonical tensor form is the product of $b$
with its dual form on $A^\vee$.

`RGroup.WeylConjugationStatement` asserts that a linear automorphism of
$A\otimes A^\vee$ of the form $f\otimes g$ preserving the matrix
coefficient map and this tensor form is `coefficientTensorCongr U` for a
unitary self-intertwiner $U$. In particular it acts by $U$ on vectors and
pullback by $U^{-1}$ on smooth functionals. Unitarity here means
preservation of $b$ on the smooth representation.

The statement includes two further assertions. Any two self-intertwiners
that are equivalences and induce the same tensor automorphism differ by a
single nonzero scalar. For every unitary self-intertwining equivalence
$U$, the image of $v\otimes b(y,-)$ acts by
$x\mapsto b(Uy,x)Uv$.

This is an internal linear algebra criterion for passing from a Weyl
comparison on coefficient tensors to a projective operator on an induced
representation. It uses neither irreducibility of $A$ nor finite dimension
of its underlying vector space.
