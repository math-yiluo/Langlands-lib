# A normalized commutator lift

Let $p\colon C\to G$ be the composite of a simply connected cover with the inclusion of the derived subgroup. Apply `IsSimplyConnectedDerivedCover.exists_comp_eq_commutator` to the two projections from $G\times G$. This gives a ground-field morphism $m_0$ lifting the commutator. Set

$$m(x,y)=m_0(x,y)m_0(x,1)^{-1}.$$

The correction factor maps to the identity under $p$. The normalized morphism thus satisfies $p(m(x,y))=xyx^{-1}y^{-1}$ and $m(x,1)=1$ on every test. These are the two properties of `CommutatorLift`. Since $m$ is defined over the ground field, it commutes with Galois action on both inputs, as shown in `action_wide` for a diagonal first input.

For fixed geometric $x$, `CommutatorLift.rep` shows that $y\mapsto m(x,y)$ on geometric points and $y\mapsto m(\operatorname{diag} x,y)$ on geometric adeles are represented by a single morphism. The proof constructs the constant map through `baseChangePointsEquiv` and computes its value on both tests. For a general binary morphism the same comparison and its naturality give compatibility of evaluation with forming pairs and applying the morphism.

Two consequences of the cover description are also used. `finite_cover` transports kernel finiteness through `IsSimplyConnectedDerivedCover.kernelIso` and then through scalar extension. `compare_cover` first identifies the two groups representing the derived subgroup and then applies `IsSimplyConnectedCover.isoOver` to identify their covers over $G$.
