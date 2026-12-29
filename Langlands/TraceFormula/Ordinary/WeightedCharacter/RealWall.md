# Dependence on one wall coordinate after normalization

Let $E$ be a real normed space and $z:E\to X$ a parameter map. Suppose
that a pair of operator families $J,J'$ has `RealNormalization` over
$E$ with multiplier $c$, isometries $N$ and weight $a$. The source
space of $J$ is required to be nontrivial. Let $\ell:E\to\mathbb R$
be a continuous linear form and $D$ a dense open subset of $E$ on which
$J(z(x))$ is defined.

`RealWallStatement` assumes that $J(z(x))=J(z(y))$ for $x,y\in D$ with
$\ell(x)=\ell(y)$. It concludes that
$$
c(x)=c(y),\qquad N(x)=N(y),\qquad a(x)=a(y)
$$
for **all** $x,y\in E$ with $\ell(x)=\ell(y)$. This includes fibers
that miss $D$ entirely.

This criterion comes from comparing a normalization with its translates
parallel to a wall. The ambiguity of a real normalizing multiplier is a
sign, and each translation in the kernel is the square of another such
translation. The criterion applies to the one-coordinate identities of
adjacent intertwining operators without requiring regularity on each
individual fiber.
