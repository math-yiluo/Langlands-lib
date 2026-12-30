# Connected centralizers of semisimple normalizers

Let $G$ be a connected reductive complex matrix group and let $s$ be a semisimple matrix with $sGs^{-1} \subseteq G$. The theorem `SemisimpleFixed.reductive` proves that $C_G(s)^\circ$ is reductive. This extends the argument in `StandardModel.CentralizerReductive.normalizing` to the semisimple elements used to translate endoscopic data. In this application there is no bound on the order of $s$.

`difference` is the endomorphism $D=\operatorname{Ad}(s)-1$ of the matrix tangent space of $G$. Its kernel and image are complementary (`decomposition`). Indeed, if $Z=D(X)$ commutes with $s$, then so does $Zs=[s,X]$. The commutator operator $[s,-]$ on all matrices is semisimple, so its kernel and image intersect trivially. Thus $Zs=0$ and $Z=0$. Rank-nullity gives the decomposition.

A tangent vector $X$ of the connected centralizer is fixed by conjugation. Hence $\operatorname{tr}(X D(Y))=0$ by cyclicity of trace. The kernel of $D$ is tangent to the connected centralizer by `CentralizerReductive.tangent`. Consequently if $X$ is trace-orthogonal to this centralizer's tangent space, it is trace-orthogonal to the full tangent space of $G$ (`pairing`).

For an algebraic normal unipotent subgroup of the connected centralizer, `UnipotentTangent.orthogonal` gives precisely this orthogonality. Its tangent vectors are nilpotent and therefore vanish by `TraceRadical.trivial` for the ambient reductive group. `UnipotentTangent.eq_bot` then gives triviality of the subgroup.
