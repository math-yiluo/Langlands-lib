# Detection on the full set of simple sites

`SiteDetectionStatement` concerns the other simple data in the critical comparison of Arthur, *The endoscopic classification of representations* (2013), §5.2, pp. 266 and 268, at (5.2.9), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §6.2, pp. 161–162, at (6.2.4) and (6.2.9). It applies `SiteParityStatement` and `SiteSourcesStatement` simultaneously at the sites of a fixed spectral expansion, with the block assembly and lower induction results `HeckeBlocksStatement` and `HeckeInductionStatement` as inputs.

Use the simple spectra and proper transfers of this expansion. Fix the linear parameter, the predicted distributions and a principal site $e$. `SiteDetection.Detected` is the disjunction in `OtherSitesStatement`. At least one of the following must occur for detection.

* At some admissible level a label in the prescribed joint fibre has a nonempty selection for a proper inducing pair.
* On a proper datum there is a symmetric test with nonzero transferred component at the prescribed finite label.
* The predicted distribution at the site is nonzero.

Use an assembled sum with critical multiplicity pattern equal to the underlying linear parameter, and prescribe its determinant and target at $e$. Assume lower degree support, separation and injectivity of finite labels. At each site distinct from $e$, `SiteDetection.Sources` requires the inducing rule at all admissible levels and the tensor expansion with the character and parity rules for each of the indicated symmetric tests. It also requires a parameter with the matching finite label passing the site tests whenever the prediction contributes.

The first conclusion gives `SiteParity.Second` for every detected $j\ne e$. In particular there is at most one such site and all the multiplicities must then be two. The second conclusion is useful when a companion $b\ne e$ of the same character is given. At every site outside $\{e,b\}$ all three possibilities are excluded. This does not require detecting $b$ itself. For the case with several doubles, comparison at the possible second site still needs a separate argument.
