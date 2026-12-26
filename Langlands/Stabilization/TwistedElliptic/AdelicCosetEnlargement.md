# Connected central enlargements for the stable centralizer

`AdelicEnlargementStatement` is the existence part of the second conjunct of
[`AdelicCosetStatement`](AdelicCosets.md). Let $G$ be connected reductive over
a number field $F$, $\theta$ an automorphism of $G$ and $p\in G(F)$ with
$p\theta$ quasi-semisimple (`IsQuasiSemisimple θ p`), and let $I$ be the stable
centralizer, with inclusion `stableι hG θ p`.

For every torus resolution `R : TorusResolution (stableι hG θ p)` there is a
connected central enlargement `AdelicPair R` (see [`AdelicCosets`](AdelicCosets.md)):
a connected reductive group $H\supset G$ generated fppf locally by $G$ and a
central torus $Z$ with $Z\cap G=Z(G)\cap I$, a connected reductive closed
subgroup $A\subset H$ containing $Z$ with $A\cap G=I$, and a maximal torus
$T_H$ of $H$ extending the torus of `R` whose quotient by the torus
$T_H\cap A$ is the torus $V$ of `R`, compatibly with `R`.
This is the construction of Labesse (2004), IV.2, p. 513, which replaces $G$ by
a group in which the stable centralizer becomes connected.

## Sources

* J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
  Jussieu 3 (2004), 473–530, IV.2, p. 513.
