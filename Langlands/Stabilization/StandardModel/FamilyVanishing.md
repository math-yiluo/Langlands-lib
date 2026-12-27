# When a supplementary identity forces the discrete spectrum to be empty

`FamilyVanishingStatement` applies Arthur, *The Endoscopic Classification
of Representations*, §3.5, pp. 163–164, Corollary 3.5.3 and (3.5.12), and
Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, arXiv v5, §4.3, pp. 99–100, Proposition 4.3.9 and (4.3.31), to
the discrete traces of a simple family $J$ at a fixed label $(t_0,c_0)$.
It draws further consequences from the positivity of multiplicities and
the Hilbert sum decomposition of the negative eigenspace.

## Two identities on compatible families

Fix a simple datum $e$ and a critical place $q$. Write $A$ for a compatible
family whose member at $e$ factors as $f_q g^q$. In `FamilyTraces.Vanishes`
the right hand side is
$$
  \sum_{\tau\in S} d(\tau,g^q)\,\Theta_\tau(f_q)
$$
for an arbitrary finite selection of packet basis labels. The coefficients
are zero whenever the component lift belongs to the indicated central
subgroup. The identity is required for every such family and factorization.

* The ordinary left hand side is the sum `∑' j, J.traced t₀ c₀ j A` over
  the entire datum type. A finite set of simple data covers the nonempty
  fibres. The traces include their endoscopic coefficients as in Arthur
  §5.2, pp. 264–267, (5.2.7) and (5.2.11), and Mok §6.2, pp. 161–163,
  (6.2.2) and the proof of (6.2.10).
* In the enlarged identity add $\tfrac18(\operatorname{tr}I(A_b) -
  \operatorname{tr}(R I(A_b)))$ at the companion member $b$. This is
  $\tfrac14$ times the trace on the negative eigenspace. See Arthur §5.2,
  pp. 267–268, (5.2.12), §5.4, p. 293, (5.4.11), and Mok §6.2, p. 163,
  (6.2.10), §6.4, pp. 184–185, (6.4.21)–(6.4.22).

In either identity every selected coefficient vanishes for every away test.
For **each** simple datum the fibre is empty and the compressed discrete
operator has zero trace on every test at that datum. In the enlarged case
the negative decomposition has empty index type, the negative space is
zero, $R=1$, and the endoscopic and operator forms agree on every test
at $b$. These last conclusions use the specified product formulas for both
companion traces.

## Inputs and choice of models

Assume the results in `FamilyVanishingLemmas`, finite-place products and
the adjoint sign formula, admissibility, symmetric transfer, lifting at $e$,
counted resolutions with spectral bounds, trivial central subgroups of the
target test spaces, and isotypic coverage at the transferred labels. The
critical basis has an `InducingSeries` for the given inducing data.
The projection to $e$ is surjective and ordinary models exist. For any
such model, the place data `FactorPlaces` of `FamilyCofinal` for the
unit-weight expansion suffice for the ordinary conclusions.

Independently, assume connected reductivity at $b$, inner product
preservation for the induction, lifting at $b$, finite range on the
specified bounds, a decomposition of the negative space and the two
product formulas. There is a companion model acting on the summands.
For this choice the enlarged conclusions require `FactorPlaces` for the
enlarged expansion. In each case the same place hypothesis also supplies
`FamilyProbes` for **all** choices of models on that side, including
isolation, finite interpolation and vanishing of individual weights under
the supplementary identity.
