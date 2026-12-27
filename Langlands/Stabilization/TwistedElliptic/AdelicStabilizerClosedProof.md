# Closedness of the stabilizers in the connected model

`adelicStabilizerClosed` proves
[`AdelicStabilizerClosedStatement`](AdelicStabilizerClosed.md). The
argument uses the universal adelic point and the two criteria for
closedness and membership from
[`InnerStabilizerClosedProof`](InnerStabilizerClosedProof.md).

## A closed condition for an arbitrary geometric point

Let \(F\) be a number field, \(\mathbb A\) its adele ring and
\(K=\bar F\). Let \(i:A\to H\) be a closed immersion of affine group
schemes over \(F\), and put \(X=H(\mathbb A)\). For any
\(x\in H(K\otimes_F\mathbb A)\), `AdelicStabilizer.isClosed_conj_mem_range`
proves that
\[
  \{g\in X\mid x\,\mathrm{extend}(g)\,x^{-1}
                  \in i(A(K\otimes_F\mathbb A))\}
\]
is closed. The argument works without any invariance assumption on the
coset of \(x\).

Write \(T=C(X,\mathbb A)\) for the algebra of continuous functions.
The point \(u=\texttt{universalPoint}\ H\in H(T)\) evaluates at each
\(g\in X\) to \(g\), by `universalPoint_specialize`. The constant
function map \(c:\mathbb A\to T\) takes \(x\) to a point \(x'\) over
\(K\otimes_F T\) via \(\mathrm{id}_K\otimes c\). In that group form
\[
 Z=x'\,u_{K\otimes_F T}\,(x')^{-1}.
\]
For each \(g\) use the algebra homomorphism
\(\sigma_g=\mathrm{id}_K\otimes\mathrm{ev}_g\). Its composite with
\(\mathrm{id}_K\otimes c\) is the identity, so it takes \(x'\) to \(x\).
Its composite with the inclusion of \(T\) evaluates at \(g\) and then
includes \(\mathbb A\) into \(K\otimes_F\mathbb A\). Thus \(Z\) evaluates
to \(x\,\mathrm{extend}(g)\,x^{-1}\).

By `mem_range_affinePointsTarget_iff`, membership in the image of \(i\)
amounts to the vanishing of all regular functions \(a\) in the kernel
of \(i^*:F[H]\to F[A]\). By `affinePointEvaluation_map`, each vanishing
condition is \(\sigma_g(a(Z))=0\). For each fixed tensor \(a(Z)\) this
defines a closed set by `isClosed_setOf_tensorMap_eq_zero`. Indeed,
expanding the tensor in an \(F\)-basis of \(K\) gives continuous
\(\mathbb A\)-valued coefficient functions on \(X\), and zero is closed
in the Hausdorff adele ring. Intersecting these closed sets over all
the equations gives the asserted closedness. This uses no topology on
the geometric adeles.

## Application to an adelic pair

For an adelic pair \(P\), reductivity gives affineness of \(P.H\) and
\(P.A\), and `P.closedA` gives the closed immersion \(P.a\).
`AdelicPair.isClosed_stab` applies the preceding result to the underlying
geometric point of each representative. The set in the display is then
the subgroup `P.stab x` viewed as a set, as required.
