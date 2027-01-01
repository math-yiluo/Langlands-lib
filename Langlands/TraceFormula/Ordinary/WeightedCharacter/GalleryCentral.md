# Central characters under imaginary twists

Consider the normalized inductions of `GalleryAction` for a connected reductive group over a nonarchimedean local field of residue cardinality $q$. Let $Z$ be any subgroup of the center of $G(F)$. The common Levi contains $Z$. For $z\in Z$, let $k_z$ be the image of the corresponding Levi point in the discrete valuation image of the parameter group. Define
$$
\omega_z(t)=-\log(q)\,\operatorname{galleryCoordinate}(k_z)(t).
$$
This real linear form is `centralFrequency`. The intersection of its kernels over $z$ is `centralDirections`.

`GalleryCentralStatement` identifies this subspace with the directions $t$ for which the unitary twisting character has constant restriction to $Z$ along the whole line $s t$, $s\in\mathbb R$. The whole-line condition accounts for the periods of the exponential. Suppose the inducing representation twisted by the base character acts on $Z$ by a unitary character $\zeta$, as expressed by `CentralAtBase`. At every vertex the completed induced action satisfies
$$
\rho_t(z)y=\exp(i\omega_z(t))\zeta(z)y.
$$
In particular the original scalar $\zeta(z)$ applies throughout `centralDirections`.

This is the central-character restriction for the unitary parameters of Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2, in the coordinates of `GalleryParameters`. It follows from the exponential valuation formula and normalized covariance, since the half modulus is trivial on central elements.
