# Recognizing a coroot by a length calculation

This is the lattice argument for the coroot formula in Labesse, *Stable twisted trace formula: elliptic terms*, Lemma II.4.4, p. 495. Work in the root datum of `RootOrbit.Twist`. Let $a$ be a root, $z$ the sum of the coroots in its orbit, $s=\langle a,z\rangle$, and $B$ the canonical form on cocharacters given by summing products of root evaluations.

`orthogonal_Nc` proves that $B(w,z)=0$ whenever the twist fixes $w$ and $\langle a,w\rangle=0$. Invariance gives the same vanishing for each translate of $a$. The identity relating the pairing to the canonical form on the dual datum gives orthogonality to each translated coroot. Summing proves the assertion.

In `coroot_of_length`, let $y$ be an invariant member of the coroot lattice with $\langle a,y\rangle=2$. Put $r=z-sy$ and assume $B(r,r)=B(z,z)$. The invariant vector $r+z$ is killed by $a$, so $B(r+z,z)=0$. Expanding with symmetry gives $B(r+z,r+z)=0$. Positive definiteness on the coroot span gives $r+z=0$, hence $sy=2z$.

The orbit calculation `S_one_or_two` gives $s=1$ or $s=2$. The first case gives $y=2z$. In the second case, evaluation against every character cancels the factor two in the integers, and the perfect pairing gives $y=z$.
