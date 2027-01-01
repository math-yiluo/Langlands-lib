# Periodized sections in the kernel of rank-one truncation

`IsMinimalTailSection` describes a function on the adelic group that is
left invariant under the rational minimal parabolic and under its adelic
unipotent radical, and vanishes wherever the minimal chamber cutoff is
zero. The result identifies a class of terms that can occur in a cutoff
equation without affecting the projected equation.

Suppose the minimal cutoff translates are disjoint in the sense of
`HasDisjointMinimalCutoff`. At a point where the cutoff is nonzero the
identity coset contributes the section itself, by invariance under the
rational parabolic. Disjointness forces every other summand to vanish.
This proves `periodization_eq` using the chosen representatives. The
cutoff is one on this region, which is stable under the unipotent radical.
The normalized unipotent average of the periodization there therefore
returns the section. Outside the region both the cutoff kernel and the
section vanish. This gives `cutoffKernel_eq` everywhere.

For a singleton set of simple relative roots, `sub_truncation_eq_tsum`
identifies the complement of truncation on a rational-invariant function
with the periodized minimal cutoff kernel. Substituting the preceding
identity yields `truncation_eq_zero` for the rational-invariant
periodization. Finally `mem_orthogonal` assumes a locally bounded
invariant periodization and an ambient Hilbert vector that it represents
on the norm-one quotient. Compatibility of the canonical projection with
truncation and injectivity of the norm-one pullback put this vector in the
orthogonal complement of the projection range.
