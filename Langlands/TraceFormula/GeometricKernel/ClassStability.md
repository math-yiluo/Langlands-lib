# Coarse classes along a parabolic radical

`Adelic.ClassStabilityStatement` assumes `JordanStatement`. Let $G$ be
connected reductive over a number field $F$. Choose a maximal split
torus and a generic cocharacter. Suppose $\theta$ preserves the minimal
parabolic and its Levi and acts on the torus and standard subgroups as
in `BasedAction` and `BasedAction.Transports`.

Let $P=MN$ be the standard parabolic associated to any union of orbits
of simple roots, and write $p\delta_0\in\widetilde P(F)$ in left
coordinates. For any rational coarse class $\mathfrak o$ the assertion is
$$
p\theta(r)\in\mathfrak o\quad\Longleftrightarrow\quad
p\in\mathfrak o\qquad(r\in N(F)).
$$
Here the points are embedded by the principal maps, and the class records
the rational conjugacy class of the quasi-semisimple part. In particular
the assertion concerns the full parabolic, including points with a
nontrivial unipotent part.

This is the membership condition in `ParabolicDescentStatement` for
the class restriction. Changing a representative $n$ of the left
quotient $N(F)\backslash N(\mathbb A)$ to $rn$ replaces
$(p\delta_0)n$ by $(p\theta(r)\delta_0)n$. The rational sum must still
run over the same class. Twisted conjugation invariance alone does not
give this change of variable.

## Source

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 4445–4474 on the base point and Jordan decomposition, and
9567–9586 on class restriction in the radical quotient integral.
The statement isolates the algebraic invariance used in this formula.
