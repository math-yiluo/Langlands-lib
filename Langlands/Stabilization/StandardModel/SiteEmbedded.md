# Ordinary site factors on the embedded endoscopic parameters

`Langlands.Stabilization.StandardModel.SiteEmbeddedStatement` is a derived form of the coefficient and sign comparison in Arthur, *The Endoscopic Classification of Representations*, §4.4, pp. 193–197, (4.4.5)–(4.4.8) and Lemmas 4.4.1–4.4.2, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.6, pp. 125–128, (5.6.10)–(5.6.26).

Take component forms $X$ at an ordinary site, with a reductive matrix model, semisimple centre, preconnected parameter image over the identity, a splitting of the parameter image, adjoint bases on the translated elliptic subgroups and the given common prescription for local root numbers. Assume the descent of the fibre forms and the class, orbit, parameter and adjoint sign results listed in the statement.

`SiteEmbedded.Realization` gives a family of lifts $t_y$ of full elliptic representatives, their embedded data $D_y$ defined by $s_\psi t_y$, and a `SiteOrbits.Matching` for the resulting diagrams. Write $\phi_y$ for the parameter with target restricted to the extension of $D_y$. For this same parameter `Signed` gives an adjoint basis, root numbers from the original local prescription, a fixed-space restriction of the negative factors, and

$$\varepsilon_{\phi_y}(s_{\phi_y})=\varepsilon_\psi([t_y]).$$

`Realization.Factors` identifies the reciprocal centre and outer order product with the reciprocal product of the barred centre and automorphism indices of $D_y$. The order of the outer subgroup is the order of the outer stabilizer of $\phi_y$. For any family $b$ and any function $\tau$ of type `Sigma`, the term `LevelSums.expected` is

$$|\mathcal S_{\phi_y}|^{-1}\tau((\overline S_{\phi_y})^\circ)\varepsilon_{\phi_y}(s_{\phi_y})b_y.$$

`Realization.toOrbits` supplies the orbit part of `SiteRegroup` for any given enumeration of ambient lifts by outer cosets. This calculation leaves the identification with the individual stable Hecke classes, including the principal contribution, to a further step.
