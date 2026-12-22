# Stability of coarse classes along the rational unipotent radical: proof

Module `Langlands.TraceFormula.GeometricKernel.ClassStabilityProof`. It proves
`Adelic.classStability : Adelic.ClassStabilityStatement`, the statement of
[ClassStability](ClassStability.md): assuming `JordanStatement`, for a standard
twisted parabolic of a connected reductive group over a number field, a coarse
class contains the principal image $p$ of a rational point of the parabolic if
and only if it contains $p\,\theta(r)$ for every rational point $r$ of the
radical.

## Proof

The proof is the composite of two results.

1. `Adelic.classStability_of_radicalSemisimpleConjugacy`, in
   [ClassStabilityReduction](ClassStabilityReduction.md), derives
   `Adelic.ClassStabilityStatement` from `RadicalSemisimpleConjugacyStatement` of
   [RadicalSemisimple](RadicalSemisimple.md). That statement says that for
   $d\in P(F)$ and $n\in N(F)$ the quasi-semisimple part of $dn$ is
   $r^{-1}s\,\theta(r)$ for some $r\in N(F)$, where $s$ is the quasi-semisimple
   part of $d$.
2. `radicalSemisimpleConjugacy`, in
   [RadicalSemisimpleProof](RadicalSemisimpleProof.md), proves
   `RadicalSemisimpleConjugacyStatement`.

Applying the first to the second gives `Adelic.classStability`.
