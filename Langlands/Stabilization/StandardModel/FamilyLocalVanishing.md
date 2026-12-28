# Local data common to two supplementary identities

`FamilyLocalVanishingStatement` derives the two vanishing conclusions of
`FamilyVanishingStatement` using a single system of local comparison data.
The motivation comes from the passage between the global spectrum and
products of local representations in Arthur, *The Endoscopic Classification
of Representations*, §3.5, p. 161, before (3.5.9), and the vanishing
arguments on pp. 163–164, Corollary 3.5.3 and (3.5.12), and in Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
arXiv v5, §4.3, pp. 99–100, Proposition 4.3.9 and (4.3.31).

## Local comparison

Fix a simple family $J$, a simple member $e$, and the critical basis at
$q$. For every member $j$ and finite set of places $V$,
`FamilyTraces.ComparisonPlaces` requires a finite set $S$ containing $V$
and a finite set of data containing $j$ and all data active at the finite
places in $S$. The source and targets have the indicated unramified units
outside the enlarged set. Require compact coordinates, coordinate data,
exhaustive local spectra at each selected datum and place, and orbital
row data. When $q$ and $e$ occur, the nontrivial critical basis terms must
be placed in the local rows with the indicated central predicate.

`FamilyTraces.unlabelled` equips this localization with the Haar measures
of $J$ and an empty label type. This allows the local hypotheses to be
specified before choosing any global representations. In particular, a
change of the spectrum by adding a companion at any member requires no new
comparison data. The empty label type here imposes no condition on the
actual discrete fibres.

Assume the nonvanishing, occurrence and detection lemmas for Hecke actions,
the vanishing theorem and its auxiliary results, finite-place products and
the adjoint sign formula. Retain admissibility, symmetric transfer, lifting
at $e$, a finite cover of the fibres at $(t_0,c_0)$, counted resolutions
with spectral bounds, trivial central subgroups, isotypic coverage and an
inducing series as in `FamilyVanishing`. In addition, continuous real
multipliers preserving the symmetric tests must separate the identity at
each member. These assumptions allow local factors to be detected for the
actual unitary models.

## Conclusions

Consider an identity on compatible families $A$ whose member at $e$ factors
as $f_q g^q$. The right side is a finite sum of critical basis values on
$f_q$ with coefficients depending on $g^q$, zero for central lifts. The
ordinary left side is the full sum of the discrete traces `J.traced` at
$(t_0,c_0)$. The companion version adds
$$
   \tfrac18\bigl(\operatorname{tr} I(A_b)-\operatorname{tr}(R I(A_b))\bigr).
$$
For this version assume connected reductivity and lifting at $b$, unitarity
of the induction, the finite range condition on bounded tests, a decomposition
of the negative space, and the product identities for both companion traces.
See Arthur §5.2, pp. 264–268, (5.2.7) and (5.2.11)–(5.2.12), §5.4,
p. 293, (5.4.11), and Mok §6.2, pp. 161–163, (6.2.2) and (6.2.10),
§6.4, pp. 184–185, (6.4.21)–(6.4.22).

Each identity forces every selected coefficient to vanish on every away
test. Each simple fibre is empty and its compressed discrete operator has
zero trace on all tests. In the companion case the negative index type is
empty, the negative subspace is zero, $R=1$, and the endoscopic and
operator forms at $b$ agree on all tests.
