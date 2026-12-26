# Closedness of the adelic stabilizer in the inner model of an enlargement

This module states, as a result of its own, the closedness assertion in the
second part of `SpecialTransportStatement` (module
`Langlands.Stabilization.TwistedElliptic.SpecialTransport`).

## Setting

`Enlargement M R` is the connected enlargement \(I_1^*\subset G_1^*\) of
Labesse, *Stable twisted trace formula*, §IV.2. Its fields used here are the
connected reductive group `P.H` (\(G_1^*\)) and the closed subgroup
`P.i : P.I ⟶ P.H` (\(I_1^*\to G_1^*\)). For a twisted inner form
`D : TwistedInnerForm θ L`, an inner model `Y : P.Inner D` (module
`SpecialTransport`) is a connected reductive group `Y.B` (\(G_1\)) over \(F\)
together with an isomorphism `Y.e` (\(\psi_1\)) from `Y.B` to `P.H` over the
algebraic closure \(\overline F\).

Write \(\overline{\mathbb A}=\overline F\otimes_F\mathbb A_F\) (`GeomAdeles F`)
for the geometric adeles. The map `Y.wide` sends a point of \(G_1\) over
\(\overline{\mathbb A}\) to a point of \(G_1^*\) by \(\psi_1\). For a point
\(x\in G_1^*(\overline{\mathbb A})\) (`x : WidePoints P.H`), the subgroup
`Y.stabilizer x` of \(G_1(\mathbb A_F)\) is
\[
  I_{x,1}(\mathbb A_F)=\{\,g\in G_1(\mathbb A_F) :
    x\,\psi_1(g)\,x^{-1}\in I_1^*(\overline{\mathbb A})\,\},
\]
where \(g\) is viewed in \(G_1(\overline{\mathbb A})\) through
\(\mathbb A_F\to\overline{\mathbb A}\) (`extend`), and
\(I_1^*(\overline{\mathbb A})\) is the image of `wideMap P.i`. The adelic
points `AdelicGroupPoints F Y.B` carry the topology induced by evaluating
global regular functions (module `Langlands.Global.AdelicGroupPointTopology`).
This is the stabilizer of the adelic endpoint in Labesse §V.3, p. 526.

## Statement

`InnerStabilizerClosedStatement` asserts that for every number field \(F\),
every twisted inner form `D` of a quasi-split chart `L` over \(F\), every
stable model `M` with torus resolution `R`, every connected enlargement
`P : Enlargement M R`, every inner model `Y : P.Inner D` and every point
`x : WidePoints P.H`, the subgroup `Y.stabilizer x` is a closed subset of
`AdelicGroupPoints F Y.B`.

Unlike `SpecialTransportStatement`, the statement assumes neither that the
group of `D` is connected reductive, nor that `q` is a special point, nor that
`x` is admissible: closedness holds for every point \(x\).

## Mathematical justification

Choose a basis \((e_i)\) of \(\overline F\) over \(F\). For each global
function \(f\) in the ideal of \(I_1^*\) in the coordinate ring of
\(G_1^*\), the value of \(f\) at \(x\,\psi_1(g)\,x^{-1}\) is an element of
\(\overline F\otimes_F\mathbb A_F\); its coordinates in the basis \((e_i)\)
are finite sums of products of fixed adeles with values of global functions
of \(G_1\) at \(g\), so they depend continuously on \(g\). The point
\(x\,\psi_1(g)\,x^{-1}\) lies in \(I_1^*(\overline{\mathbb A})\) exactly
when every such \(f\) vanishes there, that is, when all these coordinates
vanish. Hence \(I_{x,1}(\mathbb A_F)\) is an intersection of zero sets of
continuous maps into the Hausdorff ring \(\mathbb A_F\), and is closed.
