# The unweighted root matrix on induced functions

Let $G=\mathrm{SL}_2(F)$ for a nontrivially normed, locally compact ultrametric field, with integral subgroup $K$, diagonal group $T$ and lower shear $n(v)$. For a continuous unitary character $\chi$ of $T$, `principalSections` is the complex submodule of continuous functions satisfying

$$
 \phi(t n(v)g)=|d|_F\chi(t)\phi(g),\qquad t=\operatorname{diag}(a,d).
$$

This is the continuous function model of normalized induction in the right translation convention. The scalar uses the normalized absolute value since conjugation by $t$ acts on the lower root by $d/a=d^2$. Right translation preserves the condition. The decomposition `exists_lowerIwasawa` shows that the restriction to $K$ determines a section. Indeed, one translates $g^{-1}$ on the right by a diagonal element to give height zero and uses `mem_heightSlice_iff_shear` to translate further into $K$.

Use Haar measure $dg$ on $G$, Haar measure $dt$ giving the diagonal units mass one and additive Haar measure $dv$ giving the closed unit ball mass one. `measurePreserving_lowerIwasawa` shows that

$$
 (y,t,v)\longmapsto t n(v)y^{-1}
$$

sends $(dg|_K)\times dt\times dv$ to $dg$. In fact `map_lowerCoordinates` gives the measure on the height-zero slice from $y n(-v)$. Multiplying by $t^{-1}$ gives group measure by `map_mul_slice` and `measure_heightSlice_fiber`. Inversion in the group gives the asserted map. Negation on $F$ and inversion on both groups preserve the respective Haar measures.

For a central Cartan-weight Schwartz test $f$, `principalAction` integrates the right translations against $f$. For $x\in K$, `Uniformizer.principalAction_eq` gives

$$
 \int_G f(g)\phi(x^{-1}g)\,dg
   =\int_K \mathrm{rootKernel}(dt,1,f,\chi,x,y)\phi(y^{-1})\,dy.
$$

Substituting $g=x t n(v)y^{-1}$ produces `rootEntry` of weight one times $\phi(y^{-1})$. The uniform bound in `SLTwoRootEntry` times $|\phi(y^{-1})|$ is integrable by compactness of $K$. This gives absolute convergence and permits Fubini. `integrable_principalAction` extends convergence to every evaluation point by the decomposition and covariance.

If a compact open $U$ fixes $f$ on both sides and fixes $\phi$ on the right, `Uniformizer.mulVec_rootMatrix` computes this integral at the representatives $x_i$ of `CompactLevel.Index` by multiplying the unweighted `rootMatrix` by the vector with entries $\phi(x_j^{-1})$. The proof applies `CompactLevel.mulVec_matrix` using constancy on $Uy$ for each factor. The identity concerns the action on these evaluation vectors. A trace comparison with the space of induced functions also requires control of the image of the full matrix.
