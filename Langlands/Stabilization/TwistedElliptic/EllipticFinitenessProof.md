# Finiteness of rational elliptic classes meeting compact sets

`Langlands.Stabilization.TwistedElliptic.ellipticFiniteness` proves [`EllipticFinitenessStatement`](RationalExpansionInputs.md). This is the geometric finiteness input for the expansion in J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math. Jussieu 3 (2004), §V.1, pp. 520–524. The proof uses rational reduction theory and twisted Jordan decomposition independently of the expansion.

Let $G$ be connected reductive over a number field $F$ and $\theta$ an automorphism. The intermediate theorem `CompactClasses.finite_semisimple` gives a finite set $S\subset G(F)$ such that every quasi-semisimple $p$ for which

$$z x^{-1}p\theta(x)\in\Omega,\qquad z\in A_G,\quad x\in G(\mathbb A_F),$$

is $r^{-1}s\theta(r)$ for some $s\in S$ and $r\in G(F)$. Here $\Omega$ is compact and $A_G$ is the entire positive split centre. The proof needs neither split regularity nor quasi-semisimplicity at the origin. It uses only the quasi-semisimplicity condition on an elliptic point.

## Choosing a rational origin

`semisimple_of_quasi` converts the stable images of a geometric Borel and torus to commuting squares. Their inclusions and the transported inclusions represent the same subgroup functors, so each source acquires an automorphism.

Choose a maximal split torus and a generic cocharacter defining a minimal parabolic $P$. `based_origin` first conjugates $\theta(P)$ onto $P$ by a rational point $x_0$. Next it conjugates the transported torus onto the original torus by a point $y_0\in P(F)$. With $c=y_0x_0$ the corrected automorphism $\theta'=\operatorname{Int}(c)\circ\theta$ preserves $P$ and the torus centralizer, which is the minimal Levi.

The point $p'=pc^{-1}$ has the same adjoint automorphism for $\theta'$ as $p$ has for $\theta$. Thus `move_semisimple` preserves twisted semisimplicity. The two definitions of the adelic image of a rational point both evaluate to its constant point. Consequently `move_endpoint` gives

$$x^{-1}p'\theta'(x)=x^{-1}p\theta(x)c^{-1}.$$

Apply [`finite_based`](CompactBasedClasses.md) with compact set $\Omega c^{-1}$. Its finite set of representatives translates back by multiplication by $c$ on the right, since $p'=r^{-1}s'\theta'(r)$ implies $p=r^{-1}(s'c)\theta(r)$.

## Restricting to the chosen representatives

Every allowed fixed central multiplier belongs to $A_G$. For each $s\in S$ the subset of $\Gamma$ of rational twisted conjugates of $s$ has at most one element. In fact, if the conjugating points are $a,b\in G(F)$, conjugation by $a^{-1}b$ carries the first representative to the second. Uniqueness in `IsGamma` identifies them. The set in the statement lies in the finite union of these subsets.
