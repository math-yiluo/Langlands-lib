# Finitely many coarse classes before averaging

Let $G$ be connected reductive over a number field $F$ and choose
a maximal split torus and generic cocharacter. Suppose the automorphism
$\theta$ preserves the resulting minimal pair and acts on the torus,
simple roots and standard subgroups as in `BasedAction` with `Transports`.
Use `JordanStatement`, `Adelic.ClassStabilityStatement` and
`Adelic.SiegelSupportStatement` as hypotheses.

`Adelic.ClassFinitenessStatement` asks for a finite set of rational
coarse classes for every compact $\Omega\subset G(\mathbb A_F)$. It
must contain the class of $d\delta_0$ whenever
$$
z\,x^{-1}d\,\theta(nx)\in\Omega
$$
for $d\in P(F)$, $n\in N_P(\mathbb A_F)$, $x\in G(\mathbb A_F)$ and
$z\in\mathfrak A_G$. The same set works for every standard $P$
indexed by a union of orbits of simple roots.

This condition tests support directly in the left chart. If the
original test is supported in $\Omega$, it rules out terms outside
the finite set even before the central integral, radical integral
or cutoff is applied. It allows arbitrary unipotent parts of $d\delta_0$
and places no norm-one condition on $x$.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 6810–6855 on finiteness for quasi-semisimple elements of a
twisted Levi, 9567–9586 on coarse classes and 9864–9883 on finite
support in Theorem 9.1.2. The statement isolates the version needed
for all rational terms of the parabolic diagonal with the full
positive split central average of lines 9217–9220.
