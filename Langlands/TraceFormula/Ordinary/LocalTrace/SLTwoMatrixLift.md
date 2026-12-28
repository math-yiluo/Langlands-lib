# A Schwartz lift of the finite-level operator trace

This is an application of `MatrixChamberTrace` and `SLTwoChamberLift`.
The distinction between the full product of parameter spaces and its
diagonal comes from the definition of the map $\phi_L$ following (4.3)
in Arthur, *On the transfer of distributions: weighted orbital integrals*,
§4, pp. 41–42, and the proper spectral term of *A stable trace formula III*,
§6, (6.4).

## Operator data

`MatrixSpectrum R a T J m` uses an orbit label $\tau\in T$ and a twist
$z\in (S^1)^J$. Matrices at $p=(\tau,z)$ act on a space with finite basis
indexed by $m(\tau)$. The data consist of a normalized `MatrixChamber`
$C(p)$ and a test operator $A(p)$. The former is jointly smooth in real
exponential coordinates for $z$ and the displacement $\Lambda$ at every
point with $\Lambda=0$. The latter is smooth in exponential coordinates
and zero off finitely many orbit labels. No choice of common basis across
orbits is needed.

`traces` constructs `ChamberSpectrum` from these hypotheses. The trace of
$C_S(p,\Lambda)A(p)$ is smooth by the continuous real bilinear trace
pairing. A zero test makes every chamber trace vanish. For two spectra,
with second operators $D(q)$ and $B(q)$, `kernel` is

$$
 K(p,q)=\operatorname{tr}\bigl(W(C(p)\otimes D(q))(A(p)\otimes B(q))\bigr),
$$

where $W$ is the norm limit of the operator sum. `hasWeight_kernel` applies
`MatrixChamber.hasWeight_tensor`, and `weighted_pair` uses uniqueness to
identify the scalar weight with $K$.

## Diagonal Levi of SL₂

Use a uniformizer, probability Haar measures on the compact quotient of
the norm-one units and on the circle, and the character parametrization
of the diagonal torus with prescribed central character. In the two-place
application the second spectrum must already describe the contragredient
factor with the conjugated test. In relative rank one, `eval_matrixLift`
proves that the two pairs of diagonal Schwartz tests in `chamberLift`
realize $K(p,q)$ for **all** $p,q$. `sumOrbital_eq_matrixLift` gives
independence of the geometric correction from the finite presentation
of this full image by applying `sumOrbital_eq_chamberLift`.

`corrected_trace_matrixLift` specializes to trivial central subgroup and
torus Haar measure giving the norm-one units mass one. Assume the ambient
volume geometric expansion, integrability of its proper orbital integrand,
and the ambient spectral expansion with discrete term $D_{\rm disc}$ and
proper term $-\tfrac12\int K(p,p)\,dp$. The theorem supplies the diagonal
chamber limit to `corrected_trace_chamberLift`. It proves integrability of
the corrected orbital integrand and diagonal kernel, vanishing of the
corrected proper character, and equality of the elliptic term less one
half the corrected regular diagonal integral with $D_{\rm disc}$.
Constructing the matrices from induced representations and establishing
the two ambient expansions lie outside this implication.
