# Lifting the torus component of a finite cycle

The degree-zero component of a cycle in [SpecialObstructionInputs](SpecialObstructionInputs.md)
is a geometric adelic point of the quotient $V$. Write $S_1$ and $T_1$ for
the two tori of the enlargement. The kernel of $T_1\to V$ is represented by
$S_1$, by the fppf quotient condition and closedness of $S_1\to T_1$.
After base change to $\overline F$ the tori split, the quotient remains
surjective and the kernel is smooth and connected. The cocharacter lifting
theorem for this kernel and `IsSplitTorus.exists_section_of_surjective_cocharacter`
give a section over $\overline F$.

`lift_finite_torus` applies the section to the given point. Naturality of
the affine base change equivalence makes this operation commute with
restriction to each $\overline F\otimes_F F_v$. Hence a point trivial at
infinity has a lift $a$ trivial there. No Galois equivariance of the section
is needed.

For a cycle $(e,u,v)$ let $\rho$ denote the composite from $T_{\rm sc}$
to $T_1$. The last cycle equation implies that
$\rho(u_\sigma)a\sigma(a)^{-1}$ maps to the identity in $V$.
`finite_torus_correction` lifts this expression to a cochain $r$ of $S_1$.
Injectivity of $S_1\to T_1$ on points gives local constancy of $r$ from
local constancy of $u$ and of the orbit map of $a$. The same monomorphism
on each infinite test scheme gives $r_\sigma|_v=1$.
