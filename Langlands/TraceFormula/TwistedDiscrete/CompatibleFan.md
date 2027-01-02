# The relative compatible-family identity

`CompatibleFanStatement` states the analytic finite-dimensional form of the relative identity used in Müller and Wakatsuki, §8. The input is an ordinary arrangement as in [ProjectedWalls](ProjectedWalls.md), a map $q:H\to V=A/(S+(t-1)A)$ given by `project`, and an endomorphism-valued germ for every ordinary chamber. The degree is $m=\dim V$. Real bases $d$ and $b$ identify complex-valued real-linear forms on $H$ and $V$ with tuples of complex numbers. Thus holomorphy in the coordinates is complex holomorphy on the complexified dual. The basis $b$ also fixes a unit of volume.

`Induced` says that the $qv_a$ span $V$ and describes the chambers of the induced arrangement. For every $c$, the strict inequalities $x(w_{ci})>0$ cut out exactly the regular sign pattern of $r(c)$ on the nonzero $qv_a$. Every regular $x$ occurs in exactly one such cone. This allows more than one possible ordinary representative when some projected normals vanish. The statement works for every choice of representatives meeting these conditions. It assumes that the induced cones are simplicial and chooses inward normals $w_c$ to their facets. The ordinary cones need not be simplicial.

`Compatible` asks that $F_Q(0)=1$, that $F_Q$ be analytic at zero and that for adjacent $Q,R$, positive then negative at $a$, one have the germ identity
$$F_Q(\Lambda)=B_{a,Q,R}(\Lambda(v_a))F_R(\Lambda),$$
with $B_{a,Q,R}$ analytic at zero. In particular this ratio has value $1$ at zero. In the Taylor expansion its linear coefficient is $B'_{a,Q,R}(0)$ in the indicated coordinate. Only adjacent values of $B$ enter the hypotheses or the conclusion for a selected collection.

For every displacement in `GeneralPosition` and its simultaneous selector $X_{\beta i}=(Q_{\beta i},R_{\beta i})$ satisfying `Selects`, the assertion is
$$\lim_{\lambda\to0}\sum_c
 \frac{|\det_b(w_c)|}{\prod_i\lambda(w_{ci})} F_{r(c)}(\lambda\circ q)
 =\sum_{\beta}\frac{\operatorname{vol}_b(\beta)}{m!}
 \prod_{i=1}^m B'_{\beta_i,Q_{\beta i},R_{\beta i}}(0).$$
Here $\lambda$ runs through forms with every displayed denominator nonzero. The conclusion includes nontriviality of that filter. `chamberSum` is the left-hand expression before the limit and `derivativeSum` the right-hand side. The product is ordered from left to right in increasing slot order, with multiplication given by composition. The tuple labels are ordinary normals, and only their images are used to test independence and compute the volume. In degree zero there is one induced chamber and one empty tuple. Zero itself is allowed in the filter, and the asserted value is the identity. The displacement and selector existence statement is `ProjectedWallSelectorStatement`.

## Mathematical source and scope

* Finis and Lapid, [§§3–4 and §7, especially pp. 217–219, Theorem 7.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p06-p.pdf#page=21), `finis-lapid-2011-combinatorial-setup`, SHA-256 `0c2f19ff6f9c471cadcfb9840d5561a3c53b217b9612fd766bbcc47c583f249f`. Take $U=\ker q$ and their translation to be $-\mu$. Relative transversality is independence of the projected normals. The determinant quotient in the chamber sum is the simplicial formula. Their formal series identity motivates the stated analytic limit. Passing from series to the limit includes cancellation of the apparent poles.
* Müller and Wakatsuki, `muller-wakatsuki-2607-18870-v3`, SHA-256 `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`, pp. 12–13, Theorem 8.1 and its proof. The identification of the induced fan in that application uses Proposition 5.3. The hypotheses here leave the identification of the fan and the construction of analytic intertwining germs on the finite blocks separate.
