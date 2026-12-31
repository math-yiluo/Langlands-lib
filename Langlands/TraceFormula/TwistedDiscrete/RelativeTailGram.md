# The Gram matrix of the truncation tail

Fix standard parabolic data, a compact subgroup satisfying `IsMaximalFaceCompact`, and bijective restriction to the minimal split torus as in `exists_relativeTailGram`. Assume `RelativeTailSplitStatement`. There are a real threshold and positive weights \(w_S\) such that for every truncation parameter \(T\) above this threshold in each simple root, every canonical truncation projection \(P_E\) at \(T\), and every family of represented eigenrows \(e_j\) with smooth representatives \(f_j\),
\[
 \langle e_j,e_k-P_E e_k\rangle
 =\sum_{S\subsetneq\Delta} w_S\,
 \langle u_{S,j},u_{S,k}\rangle_{L^2(\Omega_{S,T},dc\,;\,L^2(Y_S))}.
\]
Here \(Y_S\) is the product of the norm-one Levi and the compact subgroup with `leviCompactMeasure`. `relativeTailMeasure` is Lebesgue measure in coroot coordinates restricted to the open chamber \(\Omega_{S,T}\) of `RelativeSplitChamber`. `HasRelativeTailGram` retains the continuous sections on the whole height space, their chamber square integrability, and the displayed identity for their equivalence classes. The section for a row is shared across all its pairings. The index type may be infinite and the individual rows may use different levels and frames.

## Derivation

For each proper subset \(S\) and each row, the diagonal part of the split formula gives almost everywhere integrability in the Levi and compact variables. `RepresentsEigenrow.relative_sections` from `RelativeTailHilbert` produces the continuous normalized section with decreasing exponential modes. Its pointwise pairing with another such section absorbs the modular density. `relativeSplitCutoff_eq` then identifies `relativeTailOuter` with the indicator of the chamber times the section pairing.

On the diagonal the norm of that pairing is the square of the section norm. The outer integrability in the split formula therefore gives `MemLp` with exponent two on the chamber. For a pair of rows, integrating the indicator restricts the measure, and the almost everywhere identities for the two `toLp` representatives give the Hilbert inner product. Substitution term by term in the finite split formula proves the assertion. Every proper face is retained, with no vanishing hypothesis on lower constant terms.
