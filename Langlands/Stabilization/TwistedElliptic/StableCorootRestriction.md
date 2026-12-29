# Extending a root and transporting its reflection

Let $H$ be a subgroup of $G$ and let the split tori $S$ in $H$ and $T$ in $G$ be related by $e:S\to T$ with commuting inclusion square. The argument here explains how to use a reflection in $H$ for the coroot comparison in `StableCorootImageProof`.

`lift_root` uses the injective map on Lie algebras to see that a root $\alpha$ of $H$ for $S$ gives a nonzero $S$-weight space in the Lie algebra of $G$. As $\alpha$ is nonzero, `weightSpace_comp_eq_iSup_roots` expresses this space as the sum of the $T$-root spaces whose roots restrict to $\alpha$. The indexing set must be nonempty. This supplies a root $\beta$ of $G$ restricting to $\alpha$.

Suppose a normalizer of $S$ in $H$ realizes the reflection for $\alpha$ and a cocharacter $y$ with $\langle\alpha,y\rangle=2$. For each cocharacter $x$ of $S$, `reflect` conjugates $x$ by that point, computes the reflected cocharacter from the torus endomorphism $1-y\circ\alpha$, and composes the conjugacy with the inclusion into $G$.

`ambient_reflection` writes $\beta$ as a root of the supplied ambient datum. The pairing of $\beta$ with $e_*x$ equals that of $\alpha$ with $x$. Thus $\beta$ pairs to two with $e_*y$, and $e_*x$ is conjugate to $e_*x-\langle\beta,e_*x\rangle e_*y$ in $G$ for every $x$. Only cocharacters coming from $S$ enter this assertion.
