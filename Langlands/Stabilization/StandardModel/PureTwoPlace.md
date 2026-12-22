# Separating a selected archimedean place in both pure products

In Arthur, *The Endoscopic Classification of Representations*, see the
place separation in §4.2, p. 174, (4.2.4)–(4.2.5), the selected place in
§5.4, pp. 285, 290–292, and the pure tests in §6.4, pp. 331–335. In
Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, arXiv v5, see §§5.2, 6.4 and 7.4, pp. 106–108, 178,
183–184 and 203–208. The following algebraic refinement of
`PureComponentFormsStatement` lets the same two global forms serve in
both place separation and simultaneous testing.

## Construction

Fix the parameter image, its finite abelian component group, barred
centralizer, adjoint basis and root numbers. Keep the hypotheses of
`PureComponentFormsStatement`, in particular the splitting at the
distinguished finite place $p$, the inputs of the simultaneous family
$D$, the local identifications $U$, admissibility and the realization
of the local operator and transfer forms $R$. Choose $j$ among the
archimedean indices of $D$ and put $q=U.\mathrm{loc}(\mathrm{inl}(\mathrm{inr}(j)))$.
The place enumeration ensures $q\ne p$.

`PureTwoPlaceStatement` takes `PureComponentFormsStatement` and its
supporting statements as hypotheses. It gives the pointwise evaluation
of the global test and constructs `ComponentForms` $X$ with the given
geometric data and `Identities`. For every component it also constructs
a pair `Joint` of linear forms on all functions on the subgroup with
trivial coordinates at both $p$ and $q$. For each side, combine its joint
form with the given functionals at $p$ and $q$ in `TwoPlaceForms`.
`Separated` says that the factors of $X$ at $p$ are the restrictions at
$p$ and the contractions at $q$ followed by the joint form. Thus, given
a splitting at $q$, `TwoPlaceProductStatement` can be applied to the
same forms with the places interchanged.

`Products` specifies each complementary value on the prescribed tests
as the product over the entire window, including the matched extra
places. `PureTerms` then gives the two ordered factorizations at each
summation index with a common source. This construction is available
before a comparison of the global sums. It uses the input local
realizations and assumes neither equality of the two sides at the
selected place nor the global summed identity. It does not derive the
local packet data or provide splittings.
