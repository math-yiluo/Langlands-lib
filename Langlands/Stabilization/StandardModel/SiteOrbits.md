# Endoscopic orbit data at an ordinary site

`SiteOrbitsStatement` combines the orbit calculation, the translated datum and descent of the endoscopic forms. Its sources are Arthur, *The Endoscopic Classification of Representations*, §4.4, pp. 194–197, (4.4.5)–(4.4.8) and Lemmas 4.4.1–4.4.2, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.6, pp. 126–128, (5.6.17)–(5.6.26). We use the change of variable of Mok (5.6.26). In particular the component passed to the sign differs from the argument of the endoscopic form by the distinguished class.

Take component forms $X$ over a number field at a fixed finite place, a finite place product statement and an adjoint sign statement. Use the parameter, adjoint decomposition and sign inputs of `EllipticDatumStatement`, including the algebraic dual group with semisimple centre, preconnected kernel image, section, bases on the specified embedded subgroups, and common local prescription for the ambient root numbers. Suppose the fibres $T$ satisfy `FibreComparison.Descends`. Fix full elliptic representatives $s_y$ in the barred centralizer $G$ and an `OrbitDatum` for each of them. All elliptic classes are included, so one may handle the principal term separately in the sum over pairs.

Let $x_y$ be the class of $s_y$ in $\mathcal S_\psi$, as given by `SiteOrbits.label`. The conclusion supplies a `SiteOrbits.Matching` with the indices of `OrbitDatum` and a bijection from pairs $(y,c)$, where $c$ is a coset modulo the full centralizer image, to the component lists $(x,t)$ of $G^0$-classes. For each match we have $x=x_y$ and a conjugating element of coset $c$ carrying $s_y$ to $t$. The connected quotient condition holds at the centralizer in $G^0$ of the translate of $t$ by the distinguished element. The translated datum has sign $\varepsilon_\psi(x_y)$ in `FibreSigns.Datum`, and on every symmetric test $f$ we have

$$
T.\mathrm{endo}(x,t,f) = X.\mathrm{endo}(s_\psi x_y)(f).
$$

For a finite indexing type of full representatives and a finite set of lifts identified with the prescribed outer cosets, `SiteOrbits.toOrbits` gives `SiteRegroup.Orbits`. It keeps those lifts, the supplied orbit groups and the displayed signs and linear forms. This statement assumes the underlying centralizer diagrams and descent. It leaves the identification of individual Hecke classes with the stable terms and the separate principal prediction to the expansion.
