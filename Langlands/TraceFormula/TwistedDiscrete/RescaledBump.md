# Smooth tests in shrinking chart balls

Let $L:E\to F$ be a continuous real linear map to a finite-dimensional normed space, $x_0\in E$, and $b$ a smooth bump on $F$ centered at zero with inner and outer radii $r$ and $s$. Suppose a compact set $K$ contains all $x$ with $\|L(x-x_0)\|\le s$. For $R\ge 1$, `scaledBumpTest` is the smooth complex test supported in $K$ given by
$$
f_R(x)=b(RL(x-x_0)).
$$
Its values are real and nonnegative. It equals one where $R\|L(x-x_0)\|\le r$ and vanishes where $R\|L(x-x_0)\|\ge s$.

`scaledBumpTest_bound` gives, for each natural number $m$, a bound $B R^m$ on all derivatives through order $m$, uniformly over $E$ and $R\ge1$. Compact support of the original bump bounds its derivatives by a common constant $C$. Translation commutes with differentiation. Composing the derivative of order $k$ with $RL$ in every argument costs at most $(R\|L\|)^k$, so $B=C(1+\|L\|)^m$ suffices.

This construction supplies the test seminorm estimate in `HasTraceDiagonals.polynomialBound` when the tests are taken in coordinates near the group identity. The calculation is a direct consequence of the chain rule for linear maps and Mathlib's `ContDiffBump` bounds. It leaves the Haar mass and representation estimates to the application.
