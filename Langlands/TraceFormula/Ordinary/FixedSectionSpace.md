# Hilbert space of outside fixed sections

Arthur, *A stable trace formula I*, §3, p. 39, integrates local weighted
characters over full twists. On pp. 48–49 a relative twist integral enters
the expansion. The following construction isolates the effect of integration
in the ambient height direction for a selected global inducing space.

Restrict its representation to the actual outside level. `fixedSpace` is
the submodule of invariant vectors. It is closed as the intersection of the
equalizers of the individual isometries with the identity, so it is itself
a Hilbert space. Write $i$ for the inclusion, $T(f)$ for the level action
on the global section space, and $R$ for any bounded weight on that space.
`fixedOp` uses `WeightedOperators.corner` to form

$$
  f\longmapsto c\,i^* T(f)i,\qquad R_{\mathrm{fix}}=i^*Ri.
$$

The trace ideal property gives trace class. The inclusion defines
`fixedModel` and both $T(f)$ and its adjoint have image in its range.
Thus the compression factorization applies, and cyclicity gives
`fixedOp_trace`, the equality of the weighted trace with
$c\,\mathrm{tr}(R T(f))$. Taking $c$ to be the cutoff at the ambient
twist gives an integrable trace whose integral is $\mathrm{tr}(R T(f))$,
since Fourier inversion gives the cutoff mass one.

Under closedness of the adelic height domain and the measure compatibility
`LevelMeasures`, `fixedOp_action` also expresses the action as $c$ times
the integrated local action constructed in `IntegratedSections`. These
identities concern the selected section representation. Identifying its
compressed weight with a particular local intertwining weight requires a
separate comparison.
