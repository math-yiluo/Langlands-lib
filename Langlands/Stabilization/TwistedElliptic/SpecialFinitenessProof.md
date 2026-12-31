# Compact-support finiteness for stable special classes

The theorem `specialFinitenessStatement` proves `SpecialFinitenessStatement` by combining the geometric bound with finite stable refinement. It supplies the compact-support input for summation over pairs in Labesse, *Stable twisted trace formula, elliptic terms* (2004), Theorem V.3.2.

Given a compact set $\Omega$ in the original adelic chart, `SpecialSupport.compact_representatives` gives a compact set $C$ containing every $\delta$ with a locally everywhere special prenorm and $z\delta\in\Omega$ for some positive twisted central $z$. The correction uses split regularity and the product formula on fixed characters. The geometric point used in this argument may be defined only over the algebraic closure.

The lemma `SpecialSupport.geometric_finite` uses invariant separation to select a finite set $T$ of representatives of the relevant geometric twisted orbits meeting $\Omega$ modulo the positive twisted centre. For each $p\in T$, apply `specialOrbitRefinement` with $C$ to get a finite set $Q_p$ of stable representatives. Take the finite union
$$
Q=\bigcup_{p\in T}Q_p.
$$
For any point $r$ in the statement, its adelic witness $\delta$ belongs to $C$. Geometric conjugacy of $r$ to some $p\in T$ and the original transporter at $\delta$ give the two hypotheses for stable refinement. This yields the required stable conjugacy of $r$ to an element of $Q_p\subseteq Q$.

The proof uses neither ellipticity of the model nor quasi-semisimplicity of the rational origin. Quasi-semisimplicity of the special point itself follows from its L-pair. The argument includes special points without a rational preimage.
