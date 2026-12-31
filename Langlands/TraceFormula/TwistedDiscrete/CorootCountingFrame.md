# One frame for the two counting arguments

`IsCorootCountingFrame` specifies an adapted frame together with existence
of a basis satisfying `CorootHeightEquation` for every compatible standard
family and face. `exists_corootCountingFrame` obtains such a frame from
`CorootRadialStatement`. The point of fixing the frame is that both the
eigenspaces and their spectral cutoffs depend on it.

`maximalHeightEquation_of_coroot` specializes the coroot equation to a
single relative simple root. The coordinate space has dimension one, so
the chosen basis has one vector and its unique coordinate $a$ is nonzero.
Choose the positive speed $|a|$. At a line parameter $t$, the second
derivative at zero in the original basis direction is that of the
positively parametrized line at $t$. Translation changes the base point,
and reflection contributes two minus signs. Lean applies the derivative
identities for $t+x$ and $t-x$. The other parts of the height equation are
obtained by restriction to the positively oriented line, including the
radial family property in each containing submodule.

`IsCorootCountingFrame.sector_count` consequently proves the maximal
sector estimate **on this frame** under the smoothness, boundary,
cuspidal section, maximal cutoff integrability and maximal Levi trace
hypotheses. It uses the high integrals and their radial bounds, then
`IsMaximalFaceCompact.polynomial_modes` and the eigenrow estimate. This
is a specialization of the argument of `MaximalFaceSector` that preserves
the frame needed for lower faces.
