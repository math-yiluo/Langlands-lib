# Other sites of a critical expansion

`SiteAwayStatement` supplies the `other` tests of `CriticalTrace.onSupport` in the three branches of `CriticalRow.Branches`. This is an application of the simple-site criterion to the critical comparison in Arthur, *The endoscopic classification of representations* (2013), §5.2, pp. 266 and 268, for (5.2.9) away from the chosen group or pair, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §6.2, pp. 161–162, for (6.2.4) and the situation of (6.2.9).

Fix the spectral expansion, proper endoscopic data, simple sites, linear parameter and predicted distributions. The principal site has the given target and determinant character. Use the assembly, critical pattern, rank and label conditions of `SiteDetectionStatement`, with `SiteDetection.Sources` at each other site. The inputs include that statement and its parity, source, block and induction hypotheses. The comparison uses `SiteLeviStatement`, the discrete multiplicity expansion, and the finite place product statement. The product statement, adjoint sign and sigma inputs in the tests are the same throughout.

The conclusions apply as follows.

* In the regular case with at least two indices, at each detected site distinct from the principal one, given the second-site conditions, supply a matrix parameter and its component forms with the receiving determinant description, proper descent to matching products of general linear tests over the given field, and the regrouping required by the expansion. Then `other` holds off the principal site. The shifted intertwining identity is deduced.
* For a companion distinct from the principal site with the same character, `other` holds off the pair. This applies with either member as principal when the corresponding hypotheses hold.
* Outside the regular case and the singleton symplectic double, `other` holds off the principal site.

The last two conclusions require no additional descent hypotheses. Each `other` test is an implication from detection, meaning a selected inducing term, a nonzero symmetric proper term, or a nonzero prediction. The actual comparison of the remainders from these tests is a separate step as in `OtherSitesStatement`. Regroupings at the chosen sites are outside the scope of this result.
