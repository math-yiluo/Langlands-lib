# The translated elliptic datum and its sign

Arthur constructs the endoscopic subgroup from a semisimple centralizer element in *The Endoscopic Classification of Representations*, §1.4, pp. 36–37, around (1.4.11). In §4.6, pp. 225–227, the proof of Lemma 4.4.1 restricts the codomain of the parameter and compares adjoint signs. See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.8, pp. 148–149, proof of Lemma 5.6.1. `EllipticDatumStatement` derives the pointwise input to `FibreSigns.Datum` for the translated representatives in this calculation.

Take `ComponentForms` for a matrix parameter $\psi$ at a finite place of a number field. Write $B$ for its barred centralizer presentation, $G$ for the resulting group, $d$ for the distinguished element of the unbarred centralizer and $s_\psi$ for its class. Assume an algebraic dual group with semisimple centre, preconnected parameter matrix image over the identity, and a continuous homomorphic section of the parameter image. For $t$ in the centralizer with elliptic image in $G$, the relevant subgroup is the product of the connected dual centralizer of $dt$ with the parameter image. `EllipticDatum.Bases` assumes that the parameter restricted to each such embedded standard datum with element $dt$ admits an adjoint basis. Only the existence of bases is required here. The ambient root numbers must use a given prescription on local representation classes along the supplied local maps.

Under the indicated parameter, tensor, spectrum and sign statements, every such $dt$ acts semisimply. For every elliptic $s\in G$ in the component corresponding to $x\in\mathcal S_\psi$, there is a lift $t$ of $s$ and a datum represented by $dt$ with a restricted parameter, adjoint basis and local root numbers giving

$$
\varepsilon_{\psi'}(s_{\psi'})=\varepsilon_\psi(x).
$$

Here the signs are the characters selected by `AdjointSignStatement`. The same local prescription works on both sides. The conclusion packages these witnesses as `FibreSigns.Datum` at $s$ with the ambient sign at $x$. It does not identify a global quasi-split group or assert any identity of test distributions.
