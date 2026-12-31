# Relative changes at crossings of the same wall

Let $R$ be a root set and $a$ a Levi space. On the real dual of $a$, let $Z$ be a continuous open surjection to a compact topological group such that every translation induces a right translation. `GalleryScalars` describes real-valued, real analytic multipliers $c_S$ with dense nonzero locus in every chamber $S$. Their squares factor through $Z$. For adjacent $S,T$ along $v$, assume
$$
c_S(p)c_T(q)=c_S(q)c_T(p)\qquad(p(v)=q(v)).
$$
This form of the wall identity also makes sense at zeros.

`GalleryScalarStatement` concerns two adjacent steps $S\to T$ and $U\to V$ that both lose a root $r\in R$. At any parameter $x$ where all multipliers are nonzero, the germs at $x$ of
$$
y\longmapsto\frac{c_S(y)/c_S(x)}{c_T(y)/c_T(x)}
\quad\text{and}\quad
y\longmapsto\frac{c_U(y)/c_U(x)}{c_V(y)/c_V(x)}
$$
agree. Thus the relative change can be indexed by an oriented wall. The possible constant factors in unbased quotients are immaterial here.

This is a multiplicative consequence of `GalleryDifferenceStatement` for logarithms of absolute values. It applies to the kind of wall identity for real multipliers in `GalleryFamilyStatement` and supplies a step toward factoring a relative normalizing scalar over restricted roots.
