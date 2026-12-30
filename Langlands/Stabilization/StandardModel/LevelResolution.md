# Individual spectral and stable terms at a Hecke level

`LevelResolutionStatement` derives the two inputs to `LevelSums` from termwise expansions. The formulas being collected are those of Arthur, *The endoscopic classification of representations* (2013), §4.3, pp. 185–187, (4.3.1)–(4.3.2), and §4.4, pp. 191–194, (4.4.1)–(4.4.6). See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §§5.4–5.5, pp. 116–118, (5.4.9)–(5.5.11), and §5.6, pp. 123–126, (5.6.4)–(5.6.16). Resolving each term by the labels of `HeckeJoint` and `HeckeSpectrum` is a way of implementing these sums in the Hecke model.

## Proper classes

Fix a level, one test, and a subset $T$ of the joint spectral labels. `Induced` assigns each regular triple $p$ of a lift, a Levi parameter in its orbit and a regular Weyl element $w$ to a proper rational class. It identifies the rational Weyl order and absolute determinant for that class. For each horizontal index $m$ assume a convergent expansion of the individual value $a(w,m)$ over $T$. At each label, the selected proper trace of a class must equal the finite sum of these terms for the triples assigned to it, with weights $|M|^{-1} r_0(w) \varepsilon(w,m)$. Then `Proper` gives `LevelSums.ProperAt`, including convergence of each selected trace. There is no ambient term in this assertion.

## Stable classes

Fix a proper Hecke system, class distributions $C_e$, a map $q_e$ of each target's Hecke classes to a common set, and a class $c$ in that set. `Transferred` assigns each occurrence of a parameter over a lift to either a proper datum `some e` or the principal datum `none`. The ordinary datum coefficient is $1/(|Z||\mathrm{Out}|)$ and the principal coefficient must be one. The principal prediction is given separately by its finite sum of expected terms. For the other occurrences, each $a_y$ has a convergent expansion over the target's Hecke classes. At each class $b$, the lower stable distribution, set to zero unless $q_e(b)=c$, is the sum of those terms weighted by the component order inverse, the connected constant and the sign.

`Stable` gives `LevelSums.StableAt` with $\kappa=1$ on the active proper data together with `none` at every admissible level with matching tests at **all** proper data. It assumes stability of $C_e$ and admissibility of the system. The separate class expansions and coefficient identifications are hypotheses. No smaller-degree multiplicity formula, stable classification or local intertwining relation is proved or applied directly here.
