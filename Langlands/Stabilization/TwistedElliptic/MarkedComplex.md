# The boundary on the dual torus complex

This is a derived calculation for the comparison of marked pairs in
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §§2.1, 7.1–7.2,
and Labesse, *Stable twisted trace formula: elliptic terms*, §IV.3.
It expresses the simultaneous equations of `MarkedBoundary` in terms
of the tori of the resolution.

Write \(r:T_{\rm sc}\to T\), \(v:T\to V\) and \(i:V\hookrightarrow T\)
for the resolution map, the quotient by \(T^\theta\) and the inclusion
of the image of \(1-\theta\). Thus \(iv=1-\theta\). The norm
\(N:T\to T_\theta\) is the quotient by \(i\).
`TorusDual.Points` takes the complex characters of the **geometric
cocharacter lattice**. `push` is postcomposition on these lattices,
`pull` its complex dual and `action` the contragredient Galois action.
Postcomposition commutes with the lattice action, giving `pull_action`.

For a closed embedding the lattice map is injective, so complex
character extension proves `pull_surjective`. For the norm the kernel
of the lattice map consists exactly of the cocharacters factoring
through \(i\). This follows by lifting through the scheme kernel
after base change. Hence a complex character trivial there descends
to the quotient lattice and extends along the injection of this
quotient into the cocharacter lattice of \(T_\theta\). This proves
`norm_iff`, namely \({\rm im}(N^*)=\ker(i^*)\).

`sc_iff` identifies the kernel of `toScDual` with that of \(r^*\)
by composing cocharacters in both directions with `scIsoC`.
`pull_difference` evaluates \(iv=1-\theta\) on cocharacters and then
on complex characters. It gives \(v^*i^*z=z/(\theta^*z)\).
Putting \(y=i^*z\) therefore turns `IsBoundary` into

\[
 r^*d\,(vr)^*y=1,\qquad
 y\, i^*u(w)=p(w)y\quad\text{for all }w,
\]

where \(p(w)y\) denotes the Galois action. Surjectivity of \(i^*\)
gives the converse with one lift \(z\) for both equations.
This is `MatrixPairing.isBoundary_iff`.

At a fixed alignment with the target ambient marking, `restrict_unique`
uses `weilDifference_unique` and the dual norm formula for the marking
to show that \(i^*u(w)\) is independent of the lift choices.
`restrict_cocycle` applies this result to the product representative
from `weilDifference_mul`. It proves the algebraic cocycle law.
Continuity and detection by adelic characters are separate questions.
