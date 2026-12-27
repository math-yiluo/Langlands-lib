# Independence of the adelic class from the central enlargement

For a fixed torus resolution, `hasAb_iff_cosetClass` identifies the relation
`TorusResolution.HasAb` with `P.CosetClass` for any specified enlargement
$P$, assuming `GeomAdelicTorsorStatement`. Thus one can apply the uniqueness
result for a fixed enlargement in `ChangeRepresentative` whenever its
hypotheses hold. The comparison itself follows from the defining equations
in `AdelicAbelianization` using `AlignedPoints` and `AlignedSubgroups`.

## Transport of factors

Let $x$ in $H_P$ and $y$ in $H_Q$ be aligned geometric adelic points. Given
factors of $x$, write $X$ for the ambient cover point, $k_\sigma$ for the
stable cover component of the discrepancy and $t$ for the ambient torus
component. Write $\pi_Q$ and $\rho_Q$ for the ambient and stable cover maps
into $H_Q$. The definition `Factors.transfer` keeps $X$ and $k$ and chooses
the two torus components in $Q$ with images

$$
 \pi_Q(X)^{-1}y,\qquad
 \rho_Q(k_\sigma)^{-1}\bigl(y\,\sigma(y)^{-1}\bigr).
$$

Indeed, the cover maps are aligned because both factor through the same
maps to $G$. Multiplication, inversion and Galois pullback preserve alignment.
The first displayed point is therefore aligned with the image of $t$, so
it lies in the enlarged torus of $Q$. The second is aligned with the old
toral discrepancy, so it lies in both the enlarged stabilizer and the
enlarged torus of $Q$. Their intersection is the image of $S_Q$. The chosen
preimage in $S_Q$ varies locally constantly because $k$ and the Galois orbit
of $y$ do, and the map from $S_Q$ is injective on points.

## Equality of classes

`transfer_toral` and the two lifted conjugation results of `AlignedSubgroups`
allow the original witnesses in both defect equations to be reused. The
cochains $d,w$ stay unchanged. `Aligned.quotient` identifies the last
components, so `transfer_triple` gives equality already before taking classes.
The cycle and class witnesses then give `transfer_represents`.

For an arbitrary presentation of a coset in $P$, `exists_aligned` supplies
an aligned representative in $Q$ using the torsor hypothesis. It presents
the same coset. Applying the transport just proved gives
`CosetClass.changeEnlargement`. Finally `HasAb` quantifies over the choice
of enlargement, yielding the asserted equivalence.
