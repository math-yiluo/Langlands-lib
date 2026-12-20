# Descent and continuity of a parabolic kernel

`ParabolicDescentStatement` isolates the descent used in the kernel of
Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`.
See the character condition at lines 8468–8469, §8.2, lines 9443–9456,
and the class expansion in §9.1, lines 9567–9586.

## Hypotheses

Let $G$ be an affine connected reductive group locally of finite type over
a number field $F$ in `Type`. Write $A=G(\mathbb A_F)$, $\Gamma$ for its
rational image and $Z$ for the positive split centre. A closed immersion
of a smooth connected affine unipotent group $U$ into $G$ gives the
adelic subgroup $N$ and rational lattice $\Lambda$. The measure $dq$ on
$\Lambda\backslash N$ is `normalizedRationalQuotientHaarMeasure` for the
range of the immersion.

Suppose $\Lambda\subseteq P\subseteq\Gamma$ and $P$ normalizes both $N$
and $\Lambda$. Let $\theta$ be a topological group automorphism of $A$
mapping $P$ into $P$ and $Z$ into $Z$. The continuous unitary character
$\omega$ is trivial on $\Gamma$ and $Z$. The function $f^1$ is a continuous
complex test invariant under $Z$ and compactly supported modulo $Z$.
A subset $s\subseteq A$ selects terms of the rational sum. Assume that
for $p\in P$ and $r\in\Lambda$, membership of $p$ in $s$ is equivalent to
membership of $p\theta(r)$.

## Conclusions and their origin

The series

$$
S(x,y,\Lambda n)=\sum_{p\in P\cap s}\omega(y)f^1(x^{-1}p\theta(ny))
$$

is summable and gives the value of `quotientSum` for every representative
$n$. It is jointly continuous in $x,y,\Lambda n$ and integrable in the last
variable for each $x,y$. Its integral $K(x,y)$ is jointly continuous and
unchanged by independent left translations of $x,y$ by elements of $Z$.
For $t,u\in P$ it satisfies $K(tx,uy)=K(x,y)$ whenever

$$
 t^{-1}p\theta(u)\in s\quad\Longleftrightarrow\quad p\in s
 \qquad (p\in P).
$$

For the full kernel this allows any pair. For a diagonal term one only
needs $t=u$. Applying this criterion to a particular class requires
establishing the two membership conditions for that class.

The representative change $n\mapsto rn$ induces the permutation
$p\mapsto p\theta(r)$ of $P$. Local finiteness of the ambient rational
sum from `Endoscopy.Truncation.KernelFinitenessProof.finite_support` applies
also with the restriction to $P\cap s$. The open quotient map and compactness
of the unipotent quotient explain the continuity and integrability assertions.
The last identity comes from reindexing by $p\mapsto t^{-1}p\theta(u)$ and
changing $n$ to $u^{-1}nu$, which preserves the normalized quotient measure
because $u$ normalizes the lattice. This module states the criterion.
