# Existence of a marking for every rational elliptic point

`correctedMarking` proves `CorrectedMarkingStatement`. Start with the
resolution given by `ellipticResolution`. It has anisotropic `Ssc`, a
geometrically preserved Borel pair, a description of the full fixed subgroup
on its torus and the anisotropy criterion on tori above that subgroup.
`CorrectedMarkingTransport` constructs a transporter $x$ into an endoscopic
torus $T$ for this same resolution, including the point and its cochain.
`CorrectedMarkingDescent` identifies the two tori and their covering tori over
the base field. Inverting both identifications gives maps $f$ and $g$ in the
direction from $T$ to the original resolution $R$. The projection square is
preserved on inversion.

For the quotient comparison, `torus_twist` shows that $f$ intertwines the
twist on the endoscopic torus with the twisted adjoint action at the original
rational point. After base change and ambient transport this follows from the
intertwining for the inner twist. The extra conjugation acts trivially because
the translated point belongs to the torus. Equality can be checked on geometric
points by smoothness of the source torus and affineness of the target.

`fixed_subgroup` tests the two kernels on every scheme over the number field.
Both kernels impose precisely the fixed point equation for the twist on $T$,
by cancellation of the two closed embeddings. This comparison includes the
components of the fixed subgroup. `quotient_iso` applies uniqueness of the
fppf quotient over the base field to obtain the quotient square.

For ellipticity, compose the inclusion of the fixed covering torus of $T$ with
$g$. Its image under the projection lies in the fixed subgroup of $R$ by
`EndoscopicTorus.fixedCover_le`, the common kernel and the projection square.
The anisotropy criterion for $R$ applies to that closed embedding.

Finally, `marking_of_transport` uses the transported preserved pair to put the
cochain in the subgroup defining an ordinary `LPair`. The descent identity
comes from the rationality of the original point. Its translated point has a
representative $t$ in $T$, and the same toral cochain supplies toral descent,
so the conorm of $t$ is rational. Evaluation of the ambient square on geometric
points gives the formula with the original $x$. The construction uses no
choice of character and applies also to singular elliptic points.
