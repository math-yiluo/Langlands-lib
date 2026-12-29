# Descent at the opposite site of several double blocks

In the proof of the critical identity, a second simple group can still support the parameter. Arthur, *The endoscopic classification of representations* (2013), §5.2, p. 266, invokes §4.5 for this group when all blocks are doubled and there are at least two. See the proper Levi step for (4.5.1) on p. 206. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §6.2, p. 161, invokes Proposition 5.3.4 in the same situation. See (5.3.6) and the argument with the general linear factors on p. 113.

`SiteLeviStatement` isolates the comparison after descent in that case. It takes `SiteParity.Second` for a principal site and another site, and assumes at least two distinct indices. In particular, each block occurs twice and contributes one inducing factor, with no residual block. `signsAt` tests good parity against the receiving sign and sets the special determinant condition according to the series. The matrix parameter comes with `Determinants` for these signs and `ComponentForms` at a distinguished finite place. The conclusion gives a trivial component group, equality of each specified single-copy character with its discrete trace, and the equality of linear forms

\[
 X.\mathrm{op}(x)=X.\mathrm{endo}(s_\psi x)
\]

on all symmetric tests. The two general inputs are `HeckeMultiplicityStatement` for ordinary discrete traces and `FinitePlaceProductStatement` for extending products of local and away forms.

## Descent hypotheses

For every index, `single` uses its one simple entry as a self-dual linear parameter. `Factor` requires a Hecke stage over a number field with group isomorphic to the general linear group of the indicated rank. The lower parameter map fixes the joint spectral label for `single`. At this label, with identity transfer, a specified isotypic part exhausts the fibre and has multiplicity one. The lower linear form is the trace of the trace-class discrete operator and is stable for this stage. These lower spectral and stability properties are inputs.

`Descends` concerns a product of a local and an away test at the identity component. It requires an expansion of the operator value into products of lower single-copy characters and an expansion of the endoscopic value into products of the lower discrete traces. `Matching` requires equality of the two sums of products of stable orbital values at every tuple of regular arguments. The numbers of terms can differ. This is an explicit hypothesis on the two descents. The statement neither constructs the constant terms and transfers nor deduces the general linear classification. In particular, only the orbital values are compared in `Matching`. The asserted equality on the original group is a consequence of the hypotheses.
