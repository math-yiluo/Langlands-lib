# The endoscopic sign for an embedded global dual model

Arthur, *The endoscopic classification of representations* (2013), §4.6, pp. 225–227, proves Lemma 4.4.1 by restricting the codomain of a common parameter to the endoscopic subgroup. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.8, pp. 148–149, uses this argument for Lemma 5.6.1. `GlobalDatumSignStatement` gives the comparison in the embedded model.

Let $G$ be connected reductive over a number field $F$, with Galois dual model `Elliptic.DualModel` on $M$. Pull $M$ back along a homomorphism from a topological group $W$ to the absolute Galois group. Given a standard datum $D$ for this pullback and a parameter $\psi$ factoring through its subgroup, let $\psi'$ be the same homomorphism with restricted codomain. Take adjoint bases for both. Supply the ambient root-number data and a common local prescription on classes of representations as in `LocalSign.Values`, with the local maps for the two parameters conjugate place by place. The ambient data must realize the prescription on their parameter factors.

The conclusion gives a unique component $x$ from adjustment of the datum as in `DatumSign.HasClass` and existence of endoscopic root-number data realizing the prescription. For **every** such realization,

$$
\varepsilon_{\psi'}^{G'}(s_{\psi'})=\varepsilon_\psi^G(s_\psi x).
$$

The same identity holds with $x$ replaced by the projection of any element of $S_\psi$ representing $D.s$ up to the dual centre. The signs are the characters specified by `AdjointSignStatement`. The other inputs are the datum class and tangent comparison, local restriction, fixed-space, tensor type and multiplicity, spectrum, eigenbasis and endoscopic determinant statements.

The theorem takes the embedded datum and factorization as given. It neither classifies endoscopic data nor establishes the analytic interpretation of the supplied local values. The transfer of finite support and the compatibility of the two sets of values are conclusions of the underlying comparison.
