# Central two-cocycles over a nonarchimedean completion

`central_primitive` takes a locally constant two-cocycle $c$ with values in the functorial center of a simply connected semisimple group $C$. Over a finite completion it produces a locally constant cochain in the group with
$$
n_\sigma\,\sigma(n_\tau)=n_{\sigma\tau}\,c_{\sigma,\tau}.
$$

The proof uses the ingredients of `Endoscopy.LocalDuality.EllipticTorusProof` for a connected reductive group. Starting with a choice of maximal torus and simply connected covering data, use the root datum of the inverse image torus to obtain an elliptic Weyl twist. Lift the twist to a normalizer cocycle and realize it. The comparison of cocharacter lattices transports invariant vectors to fixed vectors for the twist, which vanish. These inputs use connected reductivity and the simply connected cover, so this construction also applies without a quasi-split hypothesis.

In the simply connected case identify the derived group with the group itself by semisimple perfectness, then the cover by simple connectedness, as in `NumberFieldAnisotropicMaximalTorusProof`. Injectivity of cocharacter base change and the vanishing of invariants show that the resulting maximal torus has no nonzero rational cocharacter. Hence it is anisotropic.

The point comparison for base change is equivariant and takes central points back to central points by `center_baseChange`. Since a maximal torus equals its centralizer, the cocycle takes values in this anisotropic torus. Injectivity of the torus inclusion preserves local constancy and reflects the cocycle identity. Apply `AnisotropicTorusH2.isTwoCoboundary_of_nonarchimedean` and map the cochain back to the original group. `local_smul_lc` also transfers local constancy of the Galois orbit map through the point comparison.
