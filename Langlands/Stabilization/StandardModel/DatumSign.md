# Adjoint sign restriction for an embedded standard endoscopic datum

Arthur, *The endoscopic classification of representations* (2013), §4.6, pp. 225–227, especially p. 226 in the proof of Lemma 4.4.1, compares adjoint representations after restricting the codomain of a parameter. See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.8, pp. 148–149, proof of Lemma 5.6.1. `DatumSignStatement` applies this comparison in the embedded matrix model for standard endoscopy.

Let $D$ be a standard endoscopic datum of the matrix L-group $L$. Suppose the image of $\psi$ on $P\times\mathrm{SL}_2(\mathbb C)$, including its projection to the Weil group, lies in the subgroup of $D$. Write $\psi'$ for `DatumSign.lift`, the parameter with this restricted codomain. Then there is a representative $s$ in the dual centralizer of $\psi$ with $D.s=zs$ for some $z\in Z(\widehat G)$ (`DatumSign.Represents`).

If the ambient dual group is algebraic, take any such representative and any two adjoint bases for $\psi$ and $\psi'$. An equivariant identification `FixedSign.Embedding` of the endoscopic tangent span with the fixed subspace for $s$ exists. Assume further that $s$ is semisimple in the original matrix representation and that the two sets of root-number data over the same number field agree at each place on equivalent parameter factors. Given `FixedSignStatement` and its tensor, spectrum, fixed-basis, endoscopic and adjoint sign inputs, one obtains the multiplicity comparison `EndoscopicSign.Restriction` and

$$
\varepsilon_{\psi'}^{G'}(s_{\psi'}) = \varepsilon_\psi^G(s_\psi x_s),
$$

with $x_s$ the component image of $s$. The existence assertion for $s$ alone makes no assertion of semisimplicity after the central correction. Both adjoint bases and both sets of local data are inputs to the comparison.
