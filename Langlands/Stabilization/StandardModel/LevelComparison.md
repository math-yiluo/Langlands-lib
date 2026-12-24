# Component expansions at a fixed Hecke level

`LevelComparisonStatement` connects the individual sums in `LevelSums` with the two component expansions. Its ordinary conclusion is meant for the case where all regular contributions are proper on the spectral side. Its twisted conclusion gives the expansion used in `TwistedBalance`.

The calculation follows Arthur, *The endoscopic classification of representations* (2013), §§4.3–4.4, pp. 185–198, especially (4.3.5)–(4.3.8) and the translation in the endoscopic expansion, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §§5.5–5.6, pp. 117–129. For the critical cases see Arthur, pp. 263–265, including the properness observation on p. 263 and (5.2.5)–(5.2.6), and Mok, pp. 160–162, especially (6.2.3).

## Input for each test

Both sets of terms use a lift count $l$, a factor $\kappa$ and the same sign on the component index $I$.

* `RegularAt` supplies a rational class for each regular term, the Weyl orders, determinants and expansion of the proper traces from `LevelSums.ProperAt`. It also supplies the normalizer diagram, determinant splitting, sign identity and identification of the regular values from `WeylRegrouping.Matches`.
* `EllipticAt` supplies the individual stable expansions and coefficients in `LevelSums.StableAt`, the orbit data, quotient maps and matching in `EndoscopicRegrouping.Matches`. The value $b(mx,zs)$ must be the given endoscopic value at $x,s$ for every chosen representative $s$. Here $m$ is the distinguished component and $z$ the image of the distinguished element in the barred realization.

These are hypotheses on the separate terms. In particular the assertion presupposes the appropriate sign identities, lower spectral and stable expansions, and identifications of the geometry. The level data can depend on the test. No construction of packet parameters or intertwining operators is asserted here.

## The ordinary level

Take a parameter image $\psi$, component forms $X$, and representatives and test values $T$ in `FibreComparison.Fibres`. For a subgroup $H_0$ of an outer group, set $l=[O:H_0]$, $\kappa=1$, and $I=\psi.\mathrm{Components}$. In the application $H_0$ is the outer stabilizer of a lift. The common coefficient is `classicalConstant H₀ ψ.Components`, namely $c=l/|I|$. The component sign is the sign of `X.terms hs ha`.

`Ordinary` identifies the proper Hecke remainder at $f_U$ with $c$ times the signed sum of `spectral` on the Weyl fibres, using the operator values at $f$. For active data $U'$ suppose the identity datum $e_0$ has coefficient one and value $s$. Use the prediction $m$ there in the individual stable expansions. Then

$$
 \sum_{e\in U'}\iota_e\,\mathrm{value}(e)-s+m
$$

is $c$ times the signed sum of `endoscopic` with the translated test values. The ordinary statement leaves the choice of level, matching of tests, identification of $s$ with the ambient stable contribution and descent of the fibre values to the application. It does not restore an ambient spectral prediction in rank zero.

## The twisted level

Here the index is a singleton, $l=1$ and $\kappa=2$. `TwistedValues` includes the Weyl and elliptic representatives, a common sign $\delta$ and the descent to a common test value on the regular and elliptic terms. Each source test must have a level representative where `HeckeLevi.Comparison` holds and the main trace sum vanishes. The endoscopic input concerns the finite support of each matching family and `TwistedBalance.predicted`, which uses the prediction at every simple datum. For the translation, $z$ is the image in the barred extension of the distinguished centralizer element.

`Twisted` produces `TwistedBalance.Expansion` for the given parameter and compatible families, with scale $\delta/2$ and the specified common value. The vanishing of the main trace and the agreement of the two descended values remain inputs.
