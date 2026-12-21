# The adjoint sign character

Arthur, *The Endoscopic Classification of Representations*, §1.5, p. 47,
(1.5.6)–(1.5.7), and Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, §2.5, p. 34, (2.5.3)–(2.5.6), use the
representation

$$
 \tau_\psi(s,p,h)=\operatorname{Ad}(s\psi(p,h))
 \quad\text{on }\widehat{\mathfrak g}.
$$

Write its tensor factors as $\lambda_k\otimes\mu_k\otimes\nu_k$ for the
centralizer, the parameter source $P=\mathcal L_\psi$ and the Arthur
$\mathrm{SL}_2$ respectively. For a representative $s$ of $x$ the formula is

$$
 \varepsilon_\psi^G(x)=
 \prod_{\substack{k\colon\,\mu_k\ \mathrm{symplectic}\\
              \varepsilon(1/2,\mu_k)=-1}}\det\lambda_k(s).
$$

## Matrix data

`CurveTangent` means the velocity at zero of a curve through the identity in
the dual matrix group, with complex derivative in each entry.
`ParameterImage.AdjointBasis` gives linearly independent tangent vectors
spanning all such velocities. It specifies the two commuting actions on
these vectors by conjugation. `AdjointFactor` includes positive dimensions,
irreducibility for $\mu_k,\nu_k$, and continuity for $\lambda_k$.
The centralizer representation may group together copies for a common
pair $(\mu_k,\nu_k)$. Determinants multiply over those copies.

The input `forms` states the normal form of the invariant pairing on a
grouped multiplicity space when $\mu_k$ is symplectic. If $\nu_k(-I)=I$,
the multiplicity matrices are symplectic in the indicated coordinates.
If $\nu_k(-I)=-I$, they preserve a nonsingular symmetric form. This is the
pairing convention from the orthogonal adjoint representation used in the
cancellation on Arthur p. 216. A nondegenerate alternating invariant form
on $\mu_k$ is tested by `SymplecticFactor`.

`RootNumbers.localValue` supplies the local epsilon factors at $1/2$ on
representations of $P$, indexed by the places of the base field. They
are inputs with finite multiplicative support on each $\mu_k$. `root`
is their product over all places, as in Mok p. 34. The comparison here is
conditional on the adjoint decomposition with its pairings and the local
values. It neither constructs these data for all parameters nor identifies
arbitrary supplied local values with analytic epsilon factors.

## Character and reduction

`RootNumbers.value` is the displayed product on representatives.
`AdjointSignStatement` asserts that it determines a unique character of
`ψ.Components` with values in $\mathbb Z^\times$, using the usual inclusion
of these units into $\mathbb C$. It also gives the reduced product over
`minus`, which imposes $\nu_k(-I)=-I$ in addition to the two selection
conditions. This is the parity reduction of Arthur §4.6, p. 216, (4.6.4),
and Mok §5.8, pp. 142–143, (5.8.10), expressed for irreducible source
factors. Passage to the specific standard representations in those sections
requires their decomposition results. For a generic parameter `minus` is
empty and every representative has value one, as in Mok §2.5, p. 35.
