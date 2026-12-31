# The principal term as a stable multiplicity prediction

`Langlands.Stabilization.StandardModel.SitePredictionStatement` derives a sum over principal occurrences from the form of the prediction in Arthur, *The Endoscopic Classification of Representations*, §4.1, pp. 169–170, (4.1.11)–(4.1.12). See also the expansions at proper data in §4.4, p. 191, (4.4.1)–(4.4.3) and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.6, p. 123, (5.6.3)–(5.6.6).

Fix the component forms $X$ of an ambient parameter $\psi$ and a subgroup $H$ of the group $O$ indexing the lifts. In the application $H$ is the outer stabilizer. Write $B$ for the barred centralizer. The linear form `SitePrediction.form` is

$$[O:H]\,|\mathcal S_\psi|^{-1}\tau(B^\circ)\varepsilon_\psi(s_\psi)X.\mathrm{endo}(1).$$

The identity label is the argument of the **translated** form. The sign uses the component of the distinguished element.

Assume the parameter image, orbit component and principal class results. Take a `SiteEmbedded.Realization` and a family of constants $\tau$ satisfying `SigmaSupport` and `SigmaQuotient`. The product of the reciprocal centre and outer orders at any principal index equals one. For a finite set of lifts in bijection with $O/H$ the prediction evaluated on any symmetric test $f$ equals the sum of `LevelSums.expected` over the principal pairs. Here a pair comprises a lift, a full elliptic class, and a coset modulo the outer stabilizer at that class. The test values and signs come from this same realization. This evaluates the prediction used when adding back the principal datum and makes no assertion of a stable multiplicity theorem for the ambient distribution.
