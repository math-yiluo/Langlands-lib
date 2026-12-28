# Proper terms at the remaining simple data

`OtherSitesStatement` gives a sufficient criterion for the equality tested by `CriticalTrace.atExpansion.other` at a simple datum outside the selected set. It applies separately to each such datum. The selected set can consist of one datum or of a datum and its companion. The comparison is the step in Arthur, *The endoscopic classification of representations* (2013), §5.2, pp. 265–266, concerning (5.2.9) at a different datum, and in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §6.2, p. 161, concerning (6.2.4). The proof uses the ordinary expansions of Arthur §§4.3–4.4, pp. 185–198, and Mok §§5.5–5.6, pp. 117–129.

Fix the expansion, its simple sites with ordinary spectra, a linear parameter $\varphi$, and a predicted form $M_j$ at each simple site. Use the same $t=\Phi.t(\varphi)$ and $c=\Phi.c(\varphi)$ for both expansions. For each symmetric test $f$ at site $j$, the conclusion provides a level $V$, a representative $f_V$ of $f$ and a matching family $g$ on the proper system. At this level,

$$
\operatorname{remainder}_{t,c}(f_V)=
\sum_{e\in\operatorname{active}(V)}\iota_e\,\operatorname{component}_{c}(g_e)+M_j(f).
$$

Here the left side uses the fibre of the joint labels over $(t,c)$ under transfer. The right side reads classes through the composite of the two transfers. The prediction occurs once with coefficient one.

## What needs a parameter model

The predicate `detected` is a disjunction of three support conditions.

* At some level, a joint label in the specified fibre has a nonempty proper inducing selection for a regular class.
* A symmetric test on a proper datum has nonzero transferred component.
* The predicted form at the site is nonzero.

Only if one of these holds does the criterion require a parameter image in the L-group of this datum, component forms $L$, and the two regroupings with descent from `CriticalTrace.atExpansion.regroup`. These use the outer stabilizer of that image, the same principal prediction, and arbitrarily large levels for each test. The additional requirement is

$$
L_{\rm op}(x)=L_{\rm endo}(s_\psi x)\qquad\text{if }i_\psi(x)\ne0.
$$

The criterion uses `HeckeLevelsStatement`, `LevelComparison.Ordinary`, `FibreComparison.Single` and `SigmaApplicationStatement`. The disjunction is an internal way of isolating the support argument. To apply it by the absence of a parameter one must exclude all three kinds of support at that site. When a parameter does occur, Arthur p. 266 and Mok p. 161 appeal to intertwining for the opposite datum of torus dimension $q\ge 2$. The criterion leaves both the support analysis and construction of these regroupings and intertwining identities explicit. It does not assume a local classification at the degree of the critical pair or give the critical identity at the selected sites.
