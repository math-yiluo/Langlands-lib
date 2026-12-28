# Uniform range for companion tests

The companion trace calculation uses the induction and its normalized
intertwiner in Arthur, *The Endoscopic Classification of Representations*,
§5.2, (5.2.11)–(5.2.12), pp. 267–268, and Mok, *Endoscopic Classification
of Representations of Quasi-Split Unitary Groups*, v5, §6.2, (6.2.10),
p. 163. `CompanionAdmissibilityStatement` gives a sufficient condition for
the finite-dimensional range input to `FamilyCompanion.FiniteRange`.
It is a derived statement about the test space, valid also for actions
other than the companion induction.

Fix Hecke data $D$ and place symmetries $\sigma$ for an affine group
scheme over a number field. Let $U$ be a Hilbert space test action on
$D.\mathrm{symmetric}(\sigma)$ with the specified Haar data. At each
open finite adelic subgroup $L\subseteq D.K_f$, `FiniteLevel.vectors`
consists of the vectors fixed by the image of $L$ in the adelic group.
The infinite factors commute with this image, so `FiniteLevel.action`
restricts the infinite adelic action to these vectors.

Assume archimedean admissibility at every such level. For each continuous
matrix representation of the compact subgroup $D.K$, the space of
intertwiners into the level vectors is finite dimensional. Then for each
Hecke bound $b$ there is a **single** finite-dimensional subspace of the
original Hilbert space containing every $U(f)x$ as $x$ varies and $f$
runs over the symmetric tests satisfying $b$. The bound includes both a
finite level and a finite-dimensional space of compact coefficient
functions. The subspace may depend on the bound.

This implication requires neither unitarity nor a trivial prescribed
central subgroup. It leaves admissibility of the particular induction
as an input.
