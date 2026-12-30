# The stable image of a special projection

`SpecialProjectionComparisonStatement` gives the algebraic comparison needed
when projecting between enlargements above points identified by a geometric
conjugator \(y\). The statement is internal to the comparison of transported
measures in `SpecialProjectionKernelStatement`.

Over a number field, fix a twisted inner form \(D\), a pair of points \(q,r\)
in its quasi-split chart and a witness of `D.Identifies q r y`. Allow arbitrary
stable models, torus resolutions and enlargements \(P,Q\) at these points.
For every inner projection \(f\) from the model \(Y\) of \(P\) to the model
\(Z\) of \(Q\), the statement asserts the existence of a comparison.
`Enlargement.InnerProjection.Comparison f y` specifies a
connected reductive subgroup \(j:J\hookrightarrow H_Q\) and an fppf quotient
\(\pi:I_P\to J\) through which the ambient homomorphism on \(I_P\) factors.
Thus \(J\) represents the image as an fppf sheaf. Over the algebraic closure,
conjugation by \(j_Q(y^{-1})\) carries this subgroup to \(I_Q\), with an
inner Galois discrepancy valued in \(I_Q\) on geometric points. For each
Galois element one conjugator must work for every geometric point of \(J\).

The comparison also includes one rational torus \(K\) with closed central
embeddings \(k:K\to Y.B\) and \(l:K\to I_P\) presenting the kernels of
\(f\) and \(\pi\), respectively, as in `CentralSequence`. The geometric
isomorphism \(e_Y\) carries \(k\) to the composite of \(l\) with the inclusion
of \(I_P\) in \(H_P\). This statement concerns algebraic groups and does not
assert any equality of measures.

The construction combines two rational maps in `SpecialProjectionReduction`.
The image of the restriction of `f.base.hom` to \(I_P\) supplies the group
in which to compare stabilizers. The field `f.jointKernel` identifies the
torus in the kernel of `f.hom` with the one in the kernel of `f.base.hom`
over the algebraic closure. Its factorization through \(I_P\) gives the
second embedding needed for the two central sequences of
`EnlargementIndependenceReduction`.
