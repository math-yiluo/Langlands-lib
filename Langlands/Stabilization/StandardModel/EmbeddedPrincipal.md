# The principal class of a translated family

`Langlands.Stabilization.StandardModel.EmbeddedPrincipalStatement` derives the principal contribution in the orbit calculation of Arthur, *The Endoscopic Classification of Representations*, §4.4, pp. 191–196, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.6, pp. 123–127. The calculation here allows the full family of elliptic classes, including the principal term whenever it exists. This separates it from the proper endoscopic sum.

Assume `ParameterImageStatement` and `OrbitComponentsStatement`. In an `EmbeddedClasses.Family` for a parameter $\psi$, let $B$ be its barred centralizer and $t_y$ the chosen lift of an elliptic class. The datum at $y$ is defined with element $s_\psi t_y$. Write a bar for projection to $B$. Then

$$D_y.\mathrm{group}={}^LG \quad\Longleftrightarrow\quad \bar t_y=\bar s_\psi.$$

This is `Principal`. At most one index is principal, and there is one exactly when the centre of $B^\circ$ is finite.

`Values` gives the component label $[t_y]=[s_\psi]$ at that index. The kernel of the second projection and the outer group each have order one. The component order of the resulting group $Q_y$ equals $|\mathcal S_\psi|$, and $\sigma(Q_y^\circ)=\sigma(B^\circ)$ for every $\sigma$ satisfying `SigmaQuotient`.
