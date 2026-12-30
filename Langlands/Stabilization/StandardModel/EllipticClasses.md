# Splitting full elliptic classes in the barred group

Arthur, *The endoscopic classification of representations* (2013), §4.4, pp. 194–195, replaces conjugacy under the whole barred centralizer by conjugacy under its identity component, with the factor (4.4.7). See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.6, p. 126, (5.6.17)–(5.6.18). `EllipticClassesStatement` implements the underlying change of indices on the entire elliptic set, so the principal class can be kept alongside the proper data.

Let $G$ be the group of a `Barred` realization and identify $I$ with $\pi_0(G)$ by $e$. In each component $x$, let $R_x$ be a finite transversal for the $G^0$-conjugacy classes of elliptic elements in that component. `FullReps` instead takes one element of $G$ from each elliptic conjugacy class under $G$. The statement gives the existence of a finite such system.

For $s\in G$ let $V_s$ be the image of $C_G(s)$ in $I$, denoted by `stab e s`. The statement gives

$$|\pi_0(C_{G^0}(s))|\,|V_s|=|\pi_0(C_G(s))|.$$

Here $C_{G^0}(s)$ is the centralizer in the identity component and can itself be disconnected. For **any** system $(s_y)_{y\in Y}$ satisfying `FullReps`, there is a bijection

$$\coprod_{y\in Y} I/V_{s_y}\ \simeq\ \coprod_{x\in I} R_x.$$

The image of $(y,c)$ has representative $a s_y a^{-1}$ for a conjugator $a\in G$ whose component lies in the left coset $c$. This specifies the comparison of representatives used in `EndoscopicRegrouping.Classes`. Identification of the full orbits with datum and parameter pairs is a separate step.
