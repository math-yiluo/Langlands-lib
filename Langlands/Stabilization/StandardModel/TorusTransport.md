# Conjugacy in each prescribed component

`conjugacy` proves `SigmaUnionReduction.TorusConjugacy`. Given maximal
tori $T,U$ in the identity component of a reductive matrix group $G$
and $g\in G$, apply `Family.common` to the families from `TorusFamily`
for $(T,g)$ and $(U,1)$. Specialization yields
$$
g(ata^{-1})g^{-1}=bub^{-1}
$$
with $a,b\in G^\circ$, $t\in T$, $u\in U$, and each torus element
having the same centralizer as its entire torus.

Put $x=b^{-1}ga$. Then $xtx^{-1}=u$, so $xTx^{-1}$ centralizes $U$.
The chart is continuous on the connected parameter torus, hence this
conjugate lies in the identity component of the centralizer in $G$.
By `MaximalTorus.centralizer` it lies in $U$. The same inclusion holds
for any torus in the identity component commuting with $t$, as expressed
by `into_of_commutes`. Applying the argument to
$x^{-1}$ gives equality. Finally $x=(b^{-1}gag^{-1})g$ lies in the
prescribed component.

`reduce` inserts conjugacy into `SigmaMatrixReduction.reduce`. It
retains the separate hypotheses on connected finite-centre elliptic
transversals, the toral comparison, central quotient realizations and
the disconnected comparison.
