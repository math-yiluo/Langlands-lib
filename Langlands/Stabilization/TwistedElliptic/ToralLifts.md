# The inner action at local projections

`ToralData` collects the torus inclusion, the homomorphism into the ambient group, and the cochains with their lifting, kernel, cocycle and compatibility hypotheses. Write $s$ for the ambient cochain and $z$ for the torus two-cocycle. Every geometric adelic projection lifts through the given cover by `exists_lift_of_surjective`. Thus for each projected value of $s$ one can select a torus lift depending only on that value. Write $u(g,h)$ for its image in the simply connected group, $B(g,h)$ for conjugation by this image, and $V(g,h,l)$ for the projected image of $z(h,l)$, with the first index denoting the projection.

`lift_conj` gives independence of the conjugation from the chosen lift. This identifies evaluation of a lifted conjugation with $B$ and gives equivariance under the local Galois group. The action fixes the torus pointwise, so the cocycle identity gives `V_coc`.

For any lift $y$ at projection $g$ of $s(h)$, the discrepancy
$$
u(1,g)y\big(V(1,g,h)u(1,gh)\big)^{-1}
$$
is central. Indeed, compatibility identifies the projected products modulo the centralizer of the given subgroup. Each correction in that centralizer commutes with the image of every lift, which allows the corrections to be collected into one element of the centralizer. The kernel hypothesis then gives centrality. Taking $y=u(g,h)$ gives the composition law `B_comp` by conjugating an arbitrary point.
