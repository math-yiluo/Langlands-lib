# Restriction of the bounded commutant

`RGroup.smoothBasis` proves `RGroup.SmoothBasisStatement` in
[`RGroupSmoothBasis`](RGroupSmoothBasis.md), in its three universe
parameters. Throughout, \(j:V\to H\) is the canonical map `b.toHilbert`
into `b.HilbertCompletion`. It is injective (`toHilbert_injective`), has
dense range (`denseRange_toHilbert`), pulls the inner product of \(H\)
back to `b.inner` (`inner_toHilbert`) and satisfies
\(\bar\rho(g)\,j(v)=j(\rho(g)v)\) for the completed action \(\bar\rho\)
(`completedRepresentation_toHilbert`).

## Operators determined on smooth vectors

The private lemma `ext_completed` states that two continuous linear
endomorphisms of \(H\) agreeing on every \(j(v)\) are equal. Their
equalizer is closed and contains the dense range of \(j\).

## Fixed spaces

`fixed_map` proves \(j(V^K)=H^K\) for every open subgroup \(K\). Equivariance
of \(j\) gives the inclusion \(j(V^K)\subseteq H^K\). Conversely, a vector
\(x\in H^K\) has an open stabilizer. Apply
`Langlands.admissibleSmoothVectorRecovery` to \(H\) with the completed
action, using the continuity of each `completedOperator g`, the map \(j\) as
an intertwiner, its dense range and the inner-product identity. It gives
\(v\in V\) with \(j(v)=x\). For \(k\in K\), \(j(\rho(k)v)=\bar\rho(k)x=x=j(v)\),
so injectivity of \(j\) gives \(v\in V^K\).

Admissibility makes \(V^K\) finite dimensional, so its image \(H^K\) is
finite dimensional by `Module.Finite.map`. These are the two assertions about
fixed spaces in the statement.

## Restricting a commuting operator

`restrict_commuting` takes a continuous operator \(A\) on \(H\) commuting
with \(\bar\rho\). Smoothness, part of admissibility, gives each \(v\in V\)
an open subgroup \(K\) fixing it. Then \(A j(v)\) is fixed by \(K\), so it lies
in \(H^K=j(V^K)\) and hence in the range of \(j\). Restrict the codomain of
\(Aj\) to this range and compose with the inverse of the linear equivalence
`LinearEquiv.ofInjective` between \(V\) and the range of \(j\). The result
is an endomorphism \(a\) of \(V\) with \(Aj=ja\). For \(g\in G\),
\[
  j(a\rho(g)v)=A\bar\rho(g)j(v)=\bar\rho(g)Aj(v)=j(\rho(g)av),
\]
and injectivity of \(j\) shows that \(a\) commutes with \(\rho\).

## Extending the action of \(E\)

`complete_action` uses the hypotheses `commutes` and `invariant` of
`SmoothBasis`. Each \(R(r)\) is then a form-preserving self-intertwiner
of \(\rho\), and `InvariantPositiveForm.completedContinuousLinearMap`
extends it to a continuous operator \(T(r)\) on \(H\). By
`completedIsometry_toHilbert`, \(T(r)j=jR(r)\). The identities \(T(1)=1\)
and \(T(rs)=T(r)T(s)\) hold on the range of \(j\), hence everywhere by
`ext_completed`, so \(T\) is a monoid homomorphism. `norm_completedIsometry`
shows that each \(T(r)\) preserves norms, and
`completedIsometry_completedRepresentation` shows that it commutes with
\(\bar\rho\).

## Comparing spans

`span_iff` takes a subset \(S\subseteq E\), an endomorphism \(a\) of \(V\)
and an operator \(A\) on \(H\) with \(Aj=ja\). It proves that \(A\) lies in
the span of \(T(S)\) if and only if \(a\) lies in the span of \(R(S)\).
Embed both operator spaces into the linear maps \(V\to H\) by the linear
maps \(a\mapsto ja\) and \(A\mapsto Aj\). The first is injective since
\(j\) is, the second by `ext_completed`. Since \(T(r)j=jR(r)\), the two
spans have the same image, and \(A\) and \(a\) have the same image. The
equivalence follows from the two injectivities.

## Assembling `IntertwiningBasis`

The homomorphism \(T\) of `complete_action` satisfies the evaluation and
norm assertions. Its `IntertwiningBasis` fields come from `SmoothBasis` as
follows.

- `central` is the hypothesis `central`.
- `inverse`: for \(z\in Z\), \(T(z)j(v)=j(\chi(z)^{-1}v)=\chi(z)^{-1}j(v)\)
  by the hypothesis `inverse`, and `ext_completed` gives
  \(T(z)=\chi(z)^{-1}\cdot 1\).
- `commutes` is the intertwining property of `complete_action`.
- `span`: for \(A\) commuting with \(\bar\rho\), `restrict_commuting` gives
  \(a\) commuting with \(\rho\) with \(Aj=ja\). The hypothesis `span` puts
  \(a\) in the span of all \(R(r)\), and `span_iff` with \(S=E\) puts \(A\)
  in the span of all \(T(r)\).
- `independent`: `span_iff` with \(S=E\setminus Z\) and \(a=1\), \(A=1\)
  shows that the identity of \(H\) is in the span of \(T(E\setminus Z)\)
  only if the identity of \(V\) is in the span of \(R(E\setminus Z)\). The
  hypothesis `independent` excludes the latter.

## Provenance

This is an internal derivation from the Library modules
`Langlands.Representation.Unitary.Completion`,
`Langlands.Representation.Unitary.CompletionIntertwiner` and
`Langlands.Representation.Unitary.SmoothVectorRecoveryProof`, with
Mathlib's dense-range extensionality and linear algebra. It follows no
particular published proof.
