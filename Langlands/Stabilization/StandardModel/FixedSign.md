# The endoscopic sign from the fixed Lie algebra

Arthur, *The endoscopic classification of representations* (2013), §4.6, pp. 225–227, proves Lemma 4.4.1 using the restriction of the adjoint representation to the Lie algebra fixed by $s$. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.8, pp. 148–149, applies the argument to Lemma 5.6.1. `FixedSignStatement` expresses this step for parameters written on the common source $P\times\mathrm{SL}_2(\mathbb C)$, as in the restriction of the codomain on Arthur p. 226.

Take adjoint bases `A` and `A'` for the ambient and endoscopic parameters, together with their local root-number data `R` and `R'` over the same number field. The assumptions are as follows.

* The representative $s$ in the ambient centralizer acts semisimply in the original matrix representation.
* `FixedSign.Embedding` gives a linear map of the matrix spaces whose restriction to the endoscopic tangent span is injective, has image the part of the ambient tangent span fixed by $s$, and intertwines the two parameter actions there.
* `FixedSign.Compatible` requires equality at every place of the local values on equivalent parameter factors across the two bases.

The result constructs `EndoscopicSign.Restriction R R' s` in the sense of proving its nonemptiness. In particular it derives the equality of the selected multiplicity counts without assuming common summand indices or equality of the two choices of tensor bases. It then gives

$$
\varepsilon_{\psi'}^{G'}(s_{\psi'}) = \varepsilon_{\psi}^{G}(s_\psi x_s),
$$

where $x_s$ denotes the image of $s$ in the component group. The inputs are the tensor type and multiplicity comparisons, the spectrum and fixed-basis results, and the determinant and adjoint sign statements `EndoscopicSignStatement` and `AdjointSignStatement`. The geometric identification of the tangent spaces for a particular embedding and the arithmetic compatibility of the local values remain hypotheses.
