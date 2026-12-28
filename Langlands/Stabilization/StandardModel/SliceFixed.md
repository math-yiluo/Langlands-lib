# Fixed points on the translated torus

This module removes the relevance filter from the formula of `SliceSum`
for the comparison in Arthur, *Unipotent Automorphic Representations:
Global Motivation*, §8. Let $H=G^0$, $s\in G$ be torsion, $T$ a maximal
torus in $H_s^0$, and $N$ the normalizer of $sT$ in $H$. The theorem
`SliceNormalizer.fixed_sum` expresses `WeylExchange.sum G 1 R` for a
transversal of relevant classes in $Hs$ as

$$
\frac1{|N/T|}\sum_{\substack{w\in N/T\\\det(w-1)\ne0}}
\frac1{|\det(w-1)|}\sum_{y\in T^w}\epsilon_{P_{t_w y}}(w),
$$

where $t_w\in sT$ is a chosen fixed point and $P_x$ is the positive system
chosen for $H_x^0$ in `SliceSum`. Singular terms have weight zero.

For a representative $b$ of a regular $w$, write $bsb^{-1}=sv$. The
surjectivity in `WeylDisplacement.full` gives $z\in T$ with $b(vz)=zb$.
Then $svz$ is fixed. Division by any fixed point $t_w$ identifies the full
fixed set in $sT$ with $T^w$, whose order is $|\det(w-1)|$.

`finite_centralizer` uses the finiteness of $N/T$ and $T^w$ to show that
$N_b$ is finite. At a fixed point $t$, any central element of $G_t$ lying
in $H$ centralizes both $T$ and $b$ and fixes $t$, hence belongs to $N_b$.
Two central elements in one component of $G$ have a ratio of this kind.
Since $G$ has finitely many components the center of $G_t$ is finite.
Thus all fixed points in the regular summands occur in the finite set used
by `SliceSum`. The change of variable $y\mapsto t_w y$ gives `column` and
then the asserted formula.
