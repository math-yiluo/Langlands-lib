# Partial periods in the ambient matrix torus

For an endoscopic torus, `Periods` specializes `PeriodSpace.Space`
to the geometric cocharacter map \(v_*:X_*(T)\to X_*(V)\).
`MatrixPairing.matrixExp` composes its exponential with the given
embedding of the dual torus. The embedding is faithful, so this
composition preserves the exponential kernel.

## Injectivity on logarithms

For the inclusion \(i:V\to T\), the composition \(i_*v_*\) is
\(1-\theta\). For each \(x\in X_*(V)\), define \(y_0=x\) and
\(y_{k+1}=y_k-v_*i_*y_k\). Then \(i_*y_k=\theta^ki_*x\) and the
classes of the \(y_k\) in the cokernel of \(v_*\) are all equal.
For any period \(n\) of the twist, `image_twist_sum_zero` and
injectivity of \(i_*\) imply \(\sum_{k<n} y_k=0\).
Thus \(nx\) lies in the image of \(v_*\). Taking a positive period
proves injectivity of pullback on complex logarithms, as required
for `PeriodSpace.move_injective`.

## Centrality

`matrixExp_central` identifies membership in the ambient dual centre
with triviality of the torus point on cocharacters from \(T_{\rm sc}\).
In one direction, `MatrixRealization.embed_eval` expresses the central
matrix as a character pulled back through the fundamental group
projection. Faithfulness of the torus embedding identifies this with
the original torus point. Conversely, triviality on that image lets
the character descend through the projection by exactness of
`ambientPresentation`. The inverse of the evaluation isomorphism gives
a central element with the required exponential.
