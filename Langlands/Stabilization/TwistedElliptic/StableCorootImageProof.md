# Stable coroots in the fixed cover torus

`stableCorootImage` proves the image assertion used in the first factorization of Labesse, *Stable twisted trace formula: elliptic terms*, Lemma II.4.4, p. 495, with the norm conventions of Lemma II.4.1. The argument determines the possible images from a single conjugacy for each coroot. It does not need to classify which root orbits occur in the stable centralizer.

Write $H=I_q^\circ$ for the connected stable centralizer. By `Alignment.exists_stable_torus` choose a maximal torus $S$ of $H$ with maps $w:U_{\rm sc}\to S$ and $e:S\to T$. Their composite is the prescribed map to the ambient torus. The map from $S_{\rm sc}$ to $S$ induced by the derived cover of $H$ is $w\circ g$.

`StableCoroot.image` passes these squares to the algebraic closure. The derived cover remains a simply connected derived cover, and the two maximal tori in the cover and in $H$ remain maximal. Choose a realized root datum witnessing the given geometric pair, with coroot $c$. By `cover_reflection`, the image of $c$ in $S$ is a coroot with an actual normalizing point realizing its reflection. Put $v=g_*c$ and $y=e_*w_*v$.

By `ambient_reflection`, a root $a$ of the ambient datum restricts to the root for this reflection. In particular $\langle a,y\rangle=2$. Every cocharacter $z$ lifted from $S$ is conjugate in the ambient group to $z-\langle a,z\rangle y$. Take the norm coroot of the orbit of $a$ on $U_{\rm sc}$ and push it to $S$ by $w$. Its image $z$ under $e$ is exactly the coroot orbit sum. This is the one conjugacy needed by `Geom.coroot_of_conjugate`.

The length calculation there gives $v$ equal to the norm coroot or to twice that coroot. In the latter case twice the restricted root is again a restricted root, as required by `Short`. The geometric calculation uses the alignment and the given factorization through $U_{\rm sc}$. It requires no additional use of ellipticity.
