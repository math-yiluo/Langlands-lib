# Smooth compressed translations of normalized inductions

`RGroup.WeylSmoothCompressionStatement` uses a locally compact nonarchimedean
group $G$, a semidirect decomposition $P=MN$ with $P,N$ closed and continuous
projection onto $M$, and a compact open $K$ with $G=PK$. Let $A$ be a smooth
complex representation of $M$. Fix a compact open subgroup $H\le K$ and a
linear identification $j$ of a finite-dimensional complex normed space $X$
with the $H$-fixed vectors in the normalized induction of $A$.

Let $t$ vary in a real normed space. Take a family $\chi_t$ of unramified
characters for a fixed system of continuous norm characters on $M$. Assume
$t\mapsto\chi_t(m)$ is smooth at every $m$. Write $D_t$ for the normalized
induction of $A\otimes\chi_t$. Then there are linear equivalences
$e_t:X\to D_t^H$ with two properties.

* For each $x$, the compact restriction of $e_t x$ agrees with that of $j x$
  in the common compact picture of $A$.
* For each $g\in G$, the endomorphism of $X$ obtained by transporting
  $v\mapsto e_H D_t(g)v$ through $e_t$ is smooth in $t$ in operator norm.
  Here $e_H$ denotes normalized averaging on $H$.

This is the smoothness input for the finite-dimensional Weyl dimension
criterion. The formulation comes from writing the averaging operator on
translated fixed vectors as a finite sum and using the compact extension
formula for each term. It allows several twist parameters simultaneously.
