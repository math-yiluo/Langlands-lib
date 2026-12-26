# Moving split spaces and the elliptic coefficient

Labesse, *Stable twisted trace formula* (2004), V.1 and V.4, pp. 521 and 528–529, uses the Jacobian on the quotient of the logarithmic split centre by its fixed space. Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2 (2016), VI.5.1 and VI.6.2, pp. 693 and 706, use the absolute determinant $j$ on the moving space. The matrix conventions are those of `Langlands.Stabilization.Coefficient.Global`.

## Coordinates

`SplitCoordinates θ C` specifies the linear identification $e$ between the real dual of the rational characters of $G$ and the scalar extension to $\mathbb R$ of the torsion-free coinvariants of the character group of the dual centre. Its compatibility condition is

$$e((\theta-1)x)=-(1-C.\theta)_{\mathbb R}e(x).$$

Here $C$ is a `Coefficient.GlobalData` for an actual matrix endoscopic datum $U$. The domain operator uses pullback of rational characters followed by real duality. The target operator uses the action descended from the twist on the dual centre. The coordinate identification is an input.

`map_ker` proves that $e$ carries one kernel onto the other, using injectivity and surjectivity. `SplitCoordinates.quotient` is the induced linear equivalence of the two quotients. Its intertwining identity follows by lifting an arbitrary coset to a vector. Conjugation preserves the determinant and multiplication by $-1$ changes it by $(-1)^{\dim}$. Thus the two absolute determinants coincide. `jacobian_eq` applies `Coefficient.arthurDeterminant` to compare the real and rational determinants and obtains $J(L)=j$. Positivity follows from the same result. The split lattice is finitely generated, so the real quotient is finite-dimensional. Its nonzero determinant then gives `SplitRegular θ`.

## Reduction to indices

Use the outer order $o$, the connected Tamagawa numbers $a_G,a_H$, the degree-one cokernel order $d$ and the Haar ratio $c$ of `EllipticEndoscopy.Measures`. In particular $c$ measures the target split Haar measure against the pushforward of the source. Write $q$ for `componentOrder (centralQuotient U)` and $p$ for `componentOrder (overlap U)`. Kottwitz–Shelstad, *Foundations of Twisted Endoscopy* (1999), Lemma 6.4.B p. 97 and §7.4 pp. 114–115, give the central formula used by `ksCoefficient`.

`Invariants` identifies $a_G,a_H,o$ with their matrix counterparts. Given these identifications, the reductive model and diagonal Cartan hypotheses, and positivity of $d,c$, `ks_iff` proves

$$\frac{J(L)a_G}{d\,o\,c\,a_H}=\frac{a_G p}{q\,o\,a_H}
\quad\Longleftrightarrow\quad J(L)q=dcp.$$

The left equality is $a(E)=\iota_{\rm KS}$. The proof uses the actual covolume positivity and `Coefficient.automorphismIndices` to justify cancellation. `IndexEquality` names the right equality.

With split coordinates, `Coefficient.mwArthurCoefficient` gives $\iota_{\rm KS}=J(L)i_{\rm MW}$. Hence `mw_iff` proves that $a(E)/J(L)=i_{\rm MW}$ is equivalent to the same index identity. Under this identity, `raw_eq_iff` shows that $a(E)=i_{\rm MW}$ holds exactly when $J(L)=1$, by positivity of the MW coefficient. These implications leave the construction of coordinates and the geometric verification of `Invariants` and `IndexEquality` for corresponding data separate.
