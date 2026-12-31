# Geometric splitting and Galois action

`pairExpansionUnitarySplitting` proves `PairExpansionUnitarySplittingStatement`.
Let $K$ be the algebraic closure of $F$, let $j:E\to K$ be the given embedding,
and write $c$ for the nonidentity automorphism of the separable quadratic
extension $E/F$. The group scheme is the special unitary group of the
four-dimensional form $H$. Connected reductivity follows from
`HermitianMatrix.GroupModel.isConnectedReductive`.

## Splitting on test schemes

On a $K$-scheme $T$, put $R=\Gamma(T,\mathcal O_T)$. Use $j$ to give $R$ its
$E$-algebra structure. The quadratic algebra splitting
`QuasiSplitUnitary.tensorSplit` sends
\[
 e\otimes r \longmapsto (r j(e),\ r j(c(e)))
\]
with the scalars on the right viewed in $R$. The coefficient involution exchanges
the two factors. Hence `HermitianMatrix.splitEquiv` identifies the special
unitary matrices with $\mathrm{SL}_4(R)$ by projection to the first factor.
The formula on pure tensors proves naturality in $T$ by tensor induction.
After using the pullback comparison and `GroupModel.pointsEquiv`, the natural
family yields the group scheme isomorphism by `isoOfPointModels`.

For $T=\operatorname{Spec}K$, evaluation via `Scheme.ΓSpecIso` gives an
isomorphism on special linear groups, with inverse induced by the inverse
ring isomorphism. Composing with the comparison `geomEquiv` in the reverse
direction gives `geomSplit`. The homomorphism $\rho$ forgets the determinant
proof. It is injective, and its image consists of all determinant-one matrices
by bijectivity of `geomSplit`. The point formula follows from the defining
property of `isoOfPointModels`.

## Galois action

Write $p,q$ for the two projections followed by evaluation on $K$. On the test
scheme over $F$, the point associated to $\sigma t$ is the point associated to
$t$ precomposed with $\operatorname{Spec}\sigma$. This follows by comparing the
underlying scheme maps via the first pullback projection. Naturality of
`Scheme.ΓSpecIso` shows that evaluation of a section pulled back along this map
is $\sigma$ of its evaluation. The $E$ factor in the tensor product is unchanged.
Consequently, if $\sigma j=j$, applying $p$ to the new matrix gives
$\sigma(\rho(t))$ entrywise. If $\sigma j=jc$, it is $q$ that gives this
matrix. The proof `coeff_smul` verifies the two cases by a common tensor
induction, then `model_smul` uses naturality of the unitary point coordinates.

For a unitary matrix $x$, write $X=p(x)$, $Y=q(x)$ and let $J$ denote the
first projection of the Gram matrix. By `HermitianMatrix.splitSL_conj`,
$X=J^{-1}(Y^{-1})^{\mathsf T}J$. Thus for $JB=1$ one has
$XB Y^{\mathsf T}=B$. The formula for $e\otimes 1$ gives $J=j(H.\mathrm{gram})$,
so $B=j(H.\mathrm{gram}^{-1})$ works. Applying this identity to the matrix of
$\sigma t$ in the second case proves the required Galois relation.
