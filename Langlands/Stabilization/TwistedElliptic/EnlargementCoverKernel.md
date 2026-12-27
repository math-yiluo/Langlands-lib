# Reflection of centralizers on the two simply connected covers

`enlargementCoverKernel` proves `EnlargementCoverKernelStatement` from
`TransporterInputs`. The three assertions concern the conjugations arising
in the connected enlargement of Labesse, *Stable twisted trace formula,
elliptic terms*, §IV.2. The following group scheme argument derives them
from centrality of the kernels and perfectness of semisimple groups.

## Commutation after projection

Let \(a:C\to H\) be a homomorphism with \(C\) semisimple, let
\(\pi:H\to D\) be a central isogeny and let \(j:D\to J\) be a monomorphism.
Suppose the image of \(x\in H(U)\) in \(J(U)\) commutes with the image
of \(C\) after pullback to every test over \(U\).
`Enlargement.commute_lift_of_semisimple` proves that \(x\) commutes with
the image of \(a\) on every such test.

To check the desired equality on a test \(V\), use its affine open cover.
On each affine \(W\) in this cover, cancel \(j\). Over \(W\), the pullback
of \(x\) gives a section \(x'\) of \(H_W\). Compare the homomorphisms
\[
 a_W,\qquad \operatorname{Int}(x')\circ a_W:C_W\longrightarrow H_W .
\]
They agree after composition with \(\pi_W\), as is checked by evaluating
on variable test schemes over \(W\) using `baseChangePointsEquiv`.
By `IsSemisimple.centralKernel_cancel_baseChange` the two homomorphisms
coincide. This cancellation uses perfectness after affine base change,
and the kernel is separated because it is finite. Evaluating on sections
over \(W\) proves commutation there. The proof works also for nonreduced
tests.

## Applications to the enlargement

The image of \(C_I\) belongs to the enlarged stable subgroup by
`Enlargement.stableCover_mem`. The stable covering map factors through
the central isogeny onto the derived group of the identity component
and then through monomorphisms by `Enlargement.stableCover_factor`.
Taking \(a\) to be the identity of \(C_I\) proves the first assertion.
Taking the identity of \(C_G\) and the ambient isogeny gives the second.
Finally, take \(a\) to be the lift \(C_I\to C_G\) with the same ambient
isogeny. The composite into the enlargement is precisely the stable
covering map, which gives the third assertion.
