# Neutralization at a finite place

Restrict the global cochains along the local decomposition map and evaluate at the identity projection. Let $u_\sigma$ be the selected toral lift in the group and $z_{\sigma,\tau}$ the image of the projected two-cocycle. The error
$$
c_{\sigma,\tau}=u_\sigma\,\sigma(u_\tau)\,(z_{\sigma,\tau}u_{\sigma\tau})^{-1}
$$
is central by `ToralData.central` applied to the conjugate lift. It is a two-cocycle since it comes from the ratio of a coboundary and a two-cocycle in the commutative torus. Local constancy follows from the selection depending only on the projected value, continuity of the decomposition homomorphism and local constancy of the Galois orbit maps.

Use `central_primitive` to obtain $n_\sigma\sigma(n_\tau)=n_{\sigma\tau}c_{\sigma,\tau}$. In the resulting product for $a_\sigma=n_\sigma u_\sigma^{-1}$, commute the central error past the inverse lifts. Cancellation gives the required neutralization identity for the action twisted by $u_\sigma$. Finally `extend_local` and the compatibility identities of `ToralLifts` extend this solution to all conjugate projections with equivariance and local constancy.
