# Sign comparisons on the two fibres of a component

`FibreSignsStatement` inserts the two adjoint sign calculations into the ordinary regroupings of Arthur, *The endoscopic classification of representations* (2013), §§4.3–4.4, pp. 187–190 and 191–198, in particular Lemmas 4.3.1 and 4.4.1. Their proofs in §4.6 use (4.6.7) and (4.6.12)–(4.6.15), pp. 218, 221–224, and restriction to the endoscopic dual Lie algebra, pp. 225–227. The corresponding references in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, are §§5.5–5.6, pp. 117–120 and 123–129, and the proofs of Lemmas 5.5.1 and 5.6.1 in §5.8, pp. 144, 147–149, especially (5.8.17) and (5.8.26)–(5.8.29).

Fix component forms $X$ with adjoint basis and local root numbers, and one system of Weyl fibres and elliptic representatives. Both comparisons use the sign of `X.terms` on the quotient by the connected component and the fixed centre.

## Regular Weyl elements

`Levi` requires a lift of the specified Weyl representative to the parameter centralizer. On each selected multiplicity space it requires the splitting into weight zero and pairs of opposite weights of `SpectralSign.Family`. The Levi sign is the product of the weight-zero determinants. The normalizing scalar has the inversion expansion for the given relative roots, including the sign of the connected centralizer roots. Given `SpectralSignStatement`, the determinant formula for the diagram and identification of operator values, `Regular` gives `WeylRegrouping.Matches` with ordinary factor one. The sign and value inputs are required only at regular elements.

## Elliptic representatives

For an orbit class corresponding to a representative $r$ in component $x$, `Datum` asks for a centralizer lift $t$ of $r$. The standard datum must be represented up to the dual centre by the product of the distinguished element with $t$. Its sign is evaluated at its own distinguished component for the parameter with restricted codomain. The two systems of root numbers use the same prescription on local representation classes with conjugate local maps. The prescription is abstract and includes no formula for an individual general linear pair.

Assume algebraicity of the dual group, semisimplicity of its centre, and the parameter, datum, local compatibility and adjoint sign results listed in `Elliptic`. With the orbit equivalence, the connected quotient comparison and identification of values on these representatives, the conclusion supplies `EndoscopicRegrouping.Matches` and an extension of the values to the variables before translation. The original component of the orbit is $s_\psi x$. The sign of the restricted parameter is the ambient sign at $s_\psi(s_\psi x)$.

These are implications from the specified geometric, root and value data. Neither the inversion expansion of the normalizing factors nor the existence of parameter lifts and their adjoint bases is asserted here.
