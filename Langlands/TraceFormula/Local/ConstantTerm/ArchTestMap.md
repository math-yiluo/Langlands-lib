# The real and complex test map

`ArchLevi.testMap` constructs the continuous linear operator on compact
smooth tests and proves the normalized orbital identity for each chart
realizing the [algebraic coordinates](Archimedean.md) with
[compatible source data](ArchDescent.md).

## Identity orbit charts

The twisted adjoint maps on the ambient and Levi groups and the Levi
inclusion are continuous homomorphisms. [Flow.smooth_hom](SmoothHom.md)
makes them smooth for the given real Lie group structures. The character
is continuous as a map into $\mathbb C^\times$ since both the value and
the inverse value are continuous, the latter by precomposition with
inversion. Apply `realContinuity` of [RealContinuityProof](RealContinuityProof.md)
at the two identity elements. The left charts are the identity maps by
the right unit law. Thus the resulting linear map $S$ is continuous for
`testTopology` on the two spaces and evaluates to the prescribed
[normalized constant term](Basic.md) in rational point coordinates.

## Discriminant factors and orbital measures

For $p,q$ strongly regular with $j(p)=q$, compatibility supplies a
measure preserving isomorphism of the full stabilizers, identifies the
restricted character with the Levi character and makes the ambient
character trivial on the radical. By `archFactors` of
[ArchFactorsProof](ArchFactorsProof.md), the commutator Jacobian is
$a=\texttt{L.jac}(p)$ and the discriminant factors satisfy

$$
 d_G(q) = d_M(p)\sqrt{\delta_P(p)}\,a,
 \qquad \delta_P(p)=\texttt{L.modulus}(p).
$$

Here both $d$'s are `targetRoot`, with the squared modulus for the
complex absolute value inside the square root. After casting this
relation to $\mathbb C$, apply `constantTermOrbital` of
[OrbitalProof](OrbitalProof.md) with the full centralizers, using
`Transfer.Archimedean.orbitalIntegrals` for ambient integrability.
The result is $d_M(p)I_p^M(Sf)=d_G(q)I_q^G(f)$, including the case where
the character is nontrivial on the stabilizer and both forms vanish.
