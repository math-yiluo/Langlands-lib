# Ordinary regrouping from lower induction and symmetric transfer

`SiteComparisonStatement` derives the `regroup` clause of `CriticalTrace.atExpansion` from lower input at a selected simple site. This is the ordinary comparison of the expansions in Arthur, *The endoscopic classification of representations* (2013), §§4.2–4.4, pp. 180–198, especially (4.2.11), (4.3.1)–(4.3.2) and (4.4.1)–(4.4.8). See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §§5.4–5.6, pp. 115–129, especially (5.4.9), (5.5.1)–(5.5.11) and (5.6.4)–(5.6.26). The formulation uses the selected operators and proper systems of a single Hecke diagram.

Fix a spectral expansion, its simple-site spectra, a global linear parameter, and the forms $L$ at a site $j$. Write $H$ for the outer stabilizer of the site parameter $\psi$ in $O$. Require that the prediction $M$ at this site be the explicit `SitePrediction.form`

$$
 M_j=[O:H]\,|\mathcal S_\psi|^{-1}\sigma(\overline S_\psi^\circ)
       \varepsilon_\psi(s_\psi)L.\mathrm{endo}(1).
$$

This fixes the term inserted at the principal datum. The formula does not identify it with the actual ambient stable trace.

## Inputs at the site

The dual group has a reductive matrix model and satisfies `CenterSemisimple`. The image over the identity is preconnected, the parameter has a continuous splitting, and adjoint bases are available on the translated elliptic subgroups. A single local prescription gives the root numbers of the ambient adjoint factors. Use fibres with the operator and endoscopic hypotheses of `FibreDescent`, and a `SiteRegroup.Normalizer` including the horizontal diagram, signs, factors and a parametrization of lifts by $O/H$.

* For each symmetric test and cofinally many levels, each realization at the level has `SiteInduction.Lower` with `Realizes`. This supplies packets with the lower multiplicity, extension and normalization data and a decomposition of the selected proper operators over the relevant joint labels.
* For each embedded realization with `Factors`, assume lower lists as in `SiteTransfer.Lower` for the same lifts. This includes the bijections with the pairs assigned to proper data. Assume the proper stable multiplicity formula at each Hecke class above the ambient label, transfer of each lower character on matching symmetric tests, cyclic pieces for the centre actions and the datum comparisons of `SiteWeight.Matched`.

## Conclusion

Under the general results in the Lean implication, there exist descending fibres. For every symmetric test, cofinally many levels give `RegularAt` for every realization at that level and `EllipticAt` for every family of level tests matching it at all proper data. The elliptic sum uses the principal prediction and the active proper data. Both expansions use $[O:H]$, the ambient component sign and ordinary factor one. Only the individual proper systems enter the two lower multiplicity inputs. This result does not give the twisted comparison or infer the same-degree packet identities.
