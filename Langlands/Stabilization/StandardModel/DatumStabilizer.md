# The stabilizer of an embedded standard parameter

`Langlands.Stabilization.StandardModel.DatumStabilizerStatement` is a matrix formulation of the stabilizer calculation in Arthur, *The Endoscopic Classification of Representations*, §4.4, pp. 193–195, especially (4.4.5), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.6, pp. 125–126, (5.6.11)–(5.6.14) and (5.6.18).

Let $S$ be the centralizer of the parameter $\psi$ in the ambient dual group. Let $p:S\to B$ present the quotient by the fixed dual centre, and let $t\in S$. The standard endoscopic datum $D$ contains the parameter in its extension and has element $dt$, where $d=\psi(1,-1)$ is the distinguished element. Assume a reductive matrix model and surjectivity of the parameter projection to the Weil group.

For $x\in S$ the images $p(x)$ and $p(t)$ commute exactly when $x$ is an automorphism of $D$. In particular the stabilizing lifts, meaning the datum automorphisms centralizing the embedded parameter, project onto the full centralizer $K=C_B(p(t))$. The projection `cover` agrees on matrices with $p$ after inclusion `ambient` of the lifts into $S$.

The map to $\operatorname{Out}(D)$ on these lifts factors through $K$. Its descended map `outer` has image `outerStabilizer` of the embedded parameter and kernel $J=p(S\cap\widehat H)$, where $\widehat H$ denotes the dual group of $D$. Here `image B H` means the image of $H\cap S$ under $p$, viewed in the ambient matrix group of $B$. `DatumStabilizer.Projection` records the two maps, commutative diagram, surjectivity, image and kernel, including $J\le K$. The theorem concerns the groups before taking orders and needs no ellipticity or finiteness assumption on the outer group.
