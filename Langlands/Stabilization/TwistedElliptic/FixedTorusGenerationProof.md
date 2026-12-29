# Generation of the fixed torus modulo the center

`fixedTorusGeneration` proves `FixedTorusGenerationStatement` by duality on the root lattice. This is the geometric generation needed to align the torus resolutions in the restriction argument of Labesse, *Stable twisted trace formula, elliptic terms*, §IV.3, p. 518.

Take a geometric point $x$ of the fixed subgroup. By the defining equality of subgroup functors, its image is the image of a torus point $t$ and is fixed by the ambient twist. Compatibility with the inverse twist and injectivity of the torus inclusion show that the inverse twist fixes $t$ as well.

Let $Q$ be the integral root lattice of this torus. Restriction along the map from the fixed torus $U_{\rm sc}$ in the simply connected cover gives
$$
f:Q\longrightarrow X^*(U_{\rm sc}).
$$
In `eval_kernel`, a character in the kernel pairs to zero with every orbit sum of coroots by `Geom.pairing_Nc`. The lemma `root_difference` expresses it as $z-\theta z$. The twisted character evaluates at $t$ as $z$ evaluated at the inverse twist of $t$. Thus evaluation at $t$ kills the kernel of $f$.

The helper `extend` descends evaluation to the image of $f$ using the quotient by its kernel. The units of the algebraic closure are divisible, so Baer's extension property extends this homomorphism to the entire character lattice of $U_{\rm sc}$. The torus is split over the algebraic closure. In `realize`, `EquivariantCharacterValueDescent.exists_characterValue_eq` produces a point with these character values, and the base change equivalence reads it as a geometric point $y$ of $U_{\rm sc}$.

By functoriality of evaluation, the image of $y$ in the original torus agrees with $t$ on every root. Each root therefore evaluates to one on their quotient. The criterion `centralRootKernel` puts the image of this quotient in the scheme center, as required.
