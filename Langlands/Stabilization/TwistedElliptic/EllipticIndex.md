# Ellipticity and the cohomological index

Let \(p\theta\) be a quasi-semisimple rational point and \(I\) its stable
centralizer. `IsElliptic` uses the split-centre description in Labesse,
*Stable twisted trace formula*, V.1, p. 523. It requires a maximal central
split torus of \(I\) whose image is the largest split subtorus of
\(Z_L=Z_G^\theta\). The latter condition in `IsTwistedSplitComponent`
compares subgroup functors. In particular it concerns split tori over the
ground field, even when \(Z_L\) has several geometric components.

## The degree-one map

Fix a resolution `R` in the notation of IV.1. The two abelianizations
have toral models \([S_{\rm sc}\to S]\) and \([T_{\rm sc}\to T]\).
To take adelic classes we first replace the possibly disconnected \(S\)
by the complex \([T\to V]\), using the fppf exact sequence
\(1\to S\to T\to V\to 1\). For the stable group the first differential
is then the composite \(S_{\rm sc}\xrightarrow{f}T_{\rm sc}
\xrightarrow{r} T\).

`shiftedInclusion` uses the resulting diagram
\[
\begin{array}{ccccc}
 S_{\rm sc}&\xrightarrow{r f}&T&\xrightarrow{v}&V\\
 \downarrow f&&\downarrow 1_T&&\downarrow\\
 T_{\rm sc}&\xrightarrow{r}&T&\longrightarrow&1.
\end{array}
\]
Each term is taken on geometric adeles modulo the diagonal geometric
points. Put the columns in degrees \(-2,-1,0\). This reindexes the
usual degrees \(-1,0,1\) so the continuous total degree zero construction
of `TotalZero` computes degree one of the original complexes. Thus
`DegreeOneCokernel` is the group
\[
 \operatorname{coker}\bigl[
 H^1_{\rm ab}(\mathbb A_F/F,I)\longrightarrow
 H^1_{\rm ab}(\mathbb A_F/F,G)\bigr]
\]
from IV.1, p. 511. Its cardinal `R.d` is \(d(I,G)\).

`EllipticIndexStatement` states finiteness of this group and the assertion
of Lemma IV.1.3 that its order is common to all elliptic rational points
of a given twisted space, including comparison across resolutions. This
common value is the \(d(L)\) in the coefficient of V.2.1. The file does
not prove the statement.
