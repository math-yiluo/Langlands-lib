# Values of a geometric invariant on special prenorms

`SpecialInvariantValuesStatement` is an intermediate result for the compact-support bound in `SpecialFinitenessStatement`. That bound is used in summation over pairs in Labesse, *Stable twisted trace formula, elliptic terms* (2004), Theorem V.3.2.

Let $F$ be a number field, $K=\overline F$ and $D$ a twisted inner form with connected reductive group $G$ and split-regular twist $\theta$. Let $\Omega\subset G(\mathbb A_F)$ be compact. Consider the geometric special points $r$ of the quasi-split chart for which some stable model, torus resolution and enlargement exhibit $r$ as a prenorm locally everywhere of $d$, with $zd\in\Omega$ for some $z$ in the positive twisted centre. This uses the transporter condition `Enlargement.LocallyEverywhere` of IV.2. Neither ellipticity nor a rational preimage is required.

Each regular function $s$ on the quasi-split group over $K$ invariant under twisted conjugation on points over every commutative $K$-algebra takes only finitely many values on these $r$. The functions themselves may have coefficients in $K$. The invariance condition allows evaluation over extensions of $K\otimes_F\mathbb A_F$ that split the transporter.

This formulation isolates the arithmetic step in geometric orbit finiteness. The product formula for fixed characters bounds the positive central correction. A regular function on the corrected compact set can then be studied through finitely many scalar coordinates, using discreteness of the principal adeles. When finitely many such functions separate geometric classes, finiteness of each image bounds the number of classes.
