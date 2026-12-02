# KP Bundle F scalar extension and absolutely special points

This supplement to the revised KP roadmap of 2 November 2026 specifies
the scalar-extension and special-point inputs of Proposition 14.8.4.
It expands the Bundle F targets in §2, the work packages in §4 and
the tame-applications gate in §8. See the entry for Proposition 14.8.4
and its dependencies in the [source ledger](kp-source-ledger.md).

## Chevalley origins and adjusted jumps

Let \(k\) be a discretely valued Henselian field, \(G\) a quasi-split
connected reductive \(k\)-group, and \(S\) a maximal \(k\)-split torus.
Write \(T=Z_G(S)\) for its maximally split maximal torus. Construct the
apartment origin from a \(k\)-pinning with torus \(T\). The algebraic
input is a Borel over \(k\) and a Galois-compatible choice of simple
absolute root vectors, with their root maps. KP §2.9(c) gives the
weak Chevalley–Steinberg system and its sign refinement in the
semisimple simply connected case. Transport the resulting root-group
formulas using the root-group identifications for central isogenies.
For the apartment of the general reductive group, use the adjoint
pair \((G_{\mathrm{ad}},S_{\mathrm{ad}})\) as in corrected §6.1(c)
and Definition 6.1.27.

Construction 6.1.17 gives the unadjusted point \(o\). In type R1, use
the value \(\omega\) of the root-field coordinate. For a multipliable
root \(a\) of type R2 and a lift \(\widetilde a\), let
\(\widetilde b\) be the sum of \(\widetilde a\) and its nonorthogonal
partner above \(a\). In trace–norm coordinates \((u,v)\) for
\(k_{\widetilde a}/k_{\widetilde b}\), use \(\omega(v)/2\) on
\(U_a(k)\) and \(\omega(v)\) on \(U_{2a}(k)\). Show independence of the
root lifts and sign refinement, the valuation axioms and
\(\omega\)-compatibility as in Proposition 6.1.19, and agreement with
the split Chevalley root functions. Construction 6.1.21 compares the
unadjusted functions with those of the associated split point by
root-group restriction. Proposition 6.1.22 says that all Chevalley
points for \(T\) form a single \(T_{\mathrm{ad}}(k)\)-orbit. In KP's
convention the translation by \(t\) is \(-\omega_{T_{\mathrm{ad}}}(t)\).
The torus valuation comparison under base change transports this
translation.

For Construction 6.1.18 choose a \(k\)-Borel containing \(S\) and a single
translation vector \(v\) with \(a(v)=0\) on its R1 relative simple roots
and \(a(v)=\mu_a/2\) on its R2 relative simple roots. Here \(\mu_a\) is
the maximal value of a trace-one coefficient for the associated quadratic
root-field extension, measured with the extension of \(\omega\). Adjust
every relative root \(b\) by \(\phi'_b=\phi_b-b(v)\). For an R2 simple
root \(a\), this subtracts \(\mu_a/2\) at \(a\) and \(\mu_a\) at \(2a\),
and adds the same amounts at \(-a\) and \(-2a\), respectively.

With \(v_a>0\) the generator of the value group of \(k_{\widetilde a}\)
for the extended valuation, Fact 6.5.1 gives the following sets of
finite jump depths in the adjusted convention. The quotient column
uses \(U_a/U_{2a}\), with trivial denominator in type R1.

| Root and quadratic ramification index | \(J_a\) | \(J_{a/2a}\) | \(J_{2a}\) |
|---|---|---|---|
| R1 | \(v_a\mathbb Z\) | \(v_a\mathbb Z\) | |
| R2, \(e_{a/b}=1\) | \(\tfrac12 v_a\mathbb Z\) | \(v_a\mathbb Z\) | \(v_a\mathbb Z\) |
| R2, \(e_{a/b}=2\) | \(\tfrac12 v_a\mathbb Z\) | \(v_a\mathbb Z\) | \(v_a(2\mathbb Z+1)\) |

Proposition 6.4.11 uses \(J_a\) for ordinary specialness. On the chosen
R2 simple roots, \(\mu_a\in v_a\mathbb Z\) gives \(a(v)\in J_a\).
The shift is zero on the R1 simple roots, so the simple-root criterion
uses the same lattices at the two origins. The scalar-extension map
uses the unadjusted origin, and the absolute-specialness criterion
uses \(v_a\mathbb Z\) for each nondivisible \(a\).

The Library provides `TorusCentralizerTorusData.galoisCompatiblePinningData`
for the prescribed centralizer and
`SplitPinning.galoisCompatibleRootPinning` for compatible root data.
`quasiSplitIntegerApartmentExistence` constructs a compatible
normalizer-stable equipollence class and centralizer for a prescribed
maximal split torus. Compare the pinning-induced origin with the
Galois-fixed split apartment point used in that construction. The
split case has `SplitChevalleyApartment`. For a quasi-split affine
group over a field with a supplied maximal split torus and centralizer,
`quasiSplitR1RootFieldCoordinates` gives algebraic root-field
coordinates for each nondivisible, nonmultipliable root.
`algebraicSU3RootCoordinatesExistence` gives algebraic R2 coordinates
for an indivisible multipliable root of a connected reductive group
with a maximal split torus and a represented torus centralizer.

The valued result `multipliableRootGroupCoordinatesExistence` applies
over \(K=F^{\mathrm{ur}}\) for a nonarchimedean local field \(F\).
Given `MaximalUnramified.BuildingData` and a multipliable root, it
supplies that root's unitary chart and a point of the supplied
apartment realizing its depth formula. Construct coherent R2 charts
over the general Henselian base from the common pinning and prove
their depth formulas at its Chevalley origin. This origin must work
for all roots together. `CoordinateAffineRootJumps` compares the jumps
with the affine roots given the matching depth formulas.

## Finite separable scalar extension

In the same quasi-split setting, construct the injective
\(G(k)\)-equivariant map \(\mathcal B(G)\to\mathcal B(G_\ell)\) of
§7.9.2 for each finite separable \(\ell/k\). On the target use the
apartment for \(S_\ell\), the maximal \(\ell\)-split subtorus of
\(T_\ell\). The base-changed pinning gives its unadjusted Chevalley
point \(o_\ell\).

Use \(S\to T\) followed by base change of cocharacters to \(T_\ell\).
Factor this direction through \(V(S_\ell)\) and prove that it takes
the root-annihilating directions into the corresponding subspace
there. On the reduced translation spaces write \(\bar\iota\) for
the induced map. With independently integer-normalized valuations,
the apartment map sends \(o+w\) to \(o_\ell+e(\ell/k)\bar\iota(w)\). KP use the
common extended valuation, for which the coefficient is \(1\).
Base change of the adjoint-torus translation proves independence
of the pinning. Use the apartment realization of Proposition 7.6.3
for the equivariant extension and conjugacy of maximal split tori
for independence of the chart. For \(k/k\) the pinning origin and the
direction both agree with those of the original apartment, so
equivariance gives the identity on the same building.

For a finite Galois extension the image of the apartment equals
the fixed apartment. The pinning gives a fixed origin and the
fixed real cocharacter directions descend by invariants, also on
the reduced quotients by averaging. The image of the whole building
lies in the fixed building, with possible strict containment in
the wild case by Remark 7.9.3. Over \(K=F^{\mathrm{ur}}\) and for
a finite Galois extension splitting \(T\), compare this map with
the finite Galois construction. Use the same valuation
normalization, identify the affine apartment values including the
origin, and use \(G(K)\)-equivariance to obtain equality on the
building. For different compatible realizations, transport the
maps along their equivariant chart comparisons.

For the literal base change of a split torus,
`SplitTorusTranslationBaseChange` identifies the reduced translation
spaces. For a smooth affine group with opposite-root factor pairs and
a nonzero restricted valuation, `RootBuildingFieldExtension`
constructs the equivariant quotient map from the literal restriction
of a supplied upstairs apartment class for that torus. It proves
uniqueness for its specified apartment values. With a Galois-stable
upstairs class, `RootBuildingGaloisFieldExtension` proves that this map
lands in the fixed locus.

## Absolute specialness

For §7.11, take a discretely valued Henselian \(k\) with perfect
residue field and building descent as in Axiom 4.1.27. For a
connected reductive \(G\), use the embedding of the quasi-split
buildings over compatible maximal unramified extensions
\(k^{\mathrm{ur}}\subset\ell^{\mathrm{ur}}\). The restriction from
\(\operatorname{Gal}(\ell^{\mathrm{ur}}/\ell)\) to
\(\operatorname{Gal}(k^{\mathrm{ur}}/k)\) gives the equivariance
needed on fixed points. Check that the descended map agrees
with the direct map when \(G\) is quasi-split, including the
identity-extension comparison. Over nonarchimedean local fields,
`bruhatTitsCompletionCertificate` supplies the constructed
unramified descent data.

Reuse `KPApartmentData.IsSpecialBuildingPoint` as the ordinary
specialness test. Definition 7.11.1(2) asks that this test hold
for the image of \(x\) over **every finite separable extension**,
including \(k/k\). For an enlarged point, test its reduced
projection. Proposition 7.11.4 says that for a quasi-split
\(G\) and an unadjusted Chevalley origin \(o\) in the apartment
of \(T\), the following conditions on \(x=o+w\) are equivalent.

1. \(x\) is absolutely special.
2. \(a(w)\in v_a\mathbb Z\) for every nondivisible relative root \(a\).
3. \(x=t\cdot o\) for some \(t\in T_{\mathrm{ad}}(k)\).
4. \(x\) is a Chevalley point.

To obtain the lattice condition, test the point after extension
to the field of definition of an absolute lift of \(a\). There
the lift gives a relative root of type R1, with jump lattice
given by the value group of that field. In the converse direction
use the adjoint torus coordinates indexed by orbits of simple
absolute roots to realize the translation. A Chevalley point
extends to a Chevalley point over every finite separable
extension and is special there by Proposition 6.4.11. In
particular, the unadjusted origin is absolutely special.

## Closest points and adapted pairs

Section 14.8 uses a strictly Henselian field. In the local-field
application \(K=F^{\mathrm{ur}}\) is the separable inertia fixed
field. `MaximalUnramified.isQuasiSplit` supplies quasi-splitness
there. For a closed inclusion of connected reductive groups
\(G\hookrightarrow H\) over \(K\), choose the maximally split
maximal tori \(T,T'\) used for the apartment maps. Take a finite
Galois extension \(\ell/K\) splitting both \(T\) and \(T'\).

The two-specialness form of Proposition 14.8.4 assumes ordinary
specialness of the source point in \(\mathcal B(G)\) and of its
image in \(\mathcal B(G_\ell)\). The first is used in the
closest-point argument of Lemma 14.8.3 and the second in the
split argument of Lemma 14.8.2. The scalar-extension maps in this
form have the finite Galois splitting scope above. Absolute
specialness implies both premises by the identity-extension case
and the comparison at \(\ell\). This gives the source form
with an absolutely special source point.

For an enlarged source point \(\widetilde x\) and a point
\(\widetilde y_1\) over \(\ell\) whose full stabilizer contains
the image of the full stabilizer of \(\widetilde x_\ell\),
project \(\widetilde y_1\) to the embedded enlarged base building
of \(H\). Write \(\theta_H\) for the reduced scalar-extension map
and \(i_H:V(A_H)\to V(A_{H_\ell})\) for the central direction
induced by base change, with the same valuation normalization.
Here \(A_H\) and \(A_{H_\ell}\) are the maximal split central
tori. The enlarged image is the product
\(\theta_H(\mathcal B(H))\times i_H(V(A_H))\). Use the nonempty
closed convex reduced image and the Euclidean subspace on the
central side. The squared product distance is the sum of the
two squared distances, so each coordinate of the closest point
minimizes its own distance. `Langlands.Geometry.Metric.KP.nearestPointProjection`
proves Proposition 1.1.20 in the complete nonpositively curved
geodesic setting. The full enlarged stabilizers are
the \(G(\ell)^1\)- and \(H(\ell)^1\)-stabilizers at the reduced
coordinates. The resulting adaptedness assertion retains the
stabilizer inclusion at every translate as in Remark 14.5.2.

For existence with absolutely special source, choose that
source point by Proposition 7.11.4. Obtain
\(\widetilde y_1\) by applying the building fixed-point theorem
to the image of the bounded source stabilizer over \(\ell\).
The projection argument then produces an adapted pair with
this chosen source point.

## Work packages and release evidence

| Work package | Output and integration check |
|---|---|
| Reductive groups and root data | Compatible pinning for the prescribed \(T\), its adjoint comparison and the coordinated R1 and R2 root maps. |
| Valued roots and apartments | Unadjusted Chevalley point, comparison with split and quasi-split apartments, and adjusted jump formulas. Check both R2 ramification indices. |
| Building construction and descent | Finite separable embeddings and their identity and Galois comparisons, followed by the unramified descent comparison. Check fixed apartment equality separately from containment of the whole building. |
| Special points and admissible embeddings | The four-way criterion, both specialness premises at the chosen splitting field, and the closest-point and existence results with an absolutely special source. |

The two-specialness argument applies directly when its two
premises are supplied. The source-form corollaries also consume
the all-extension definition and the comparison of the
embeddings. For the roadmap's tame-applications gate, verify
the statements and proofs on the constructed building interfaces
and use an admissible-embedding consumer with a specified adapted
pair and the relevant lift conditions. The scalar-extension tests
include a split specialization, a finite separable non-Galois
extension and a multipliable-root example. The whole fixed-building
equality in tame descent keeps the hypotheses of Theorem 12.9.2.

## Sources

- Revised KP roadmap of 2 November 2026, `kp-padic-representation-roadmap-2026-11-02-revised`,
  SHA-256 `9a9042cfef09d60340d25127d695053c662c68acfb5b6be3390a358a1bd51677`,
  §§2, 4 and 8.
- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
  See §2.9(c), printed pp.116–117, and §6.1, pp.205–210, for
  the pinning and valuation, Proposition 6.4.11 and Fact 6.5.1,
  pp.228 and 230, for the special-point and jump formulas,
  §7.9.2 and Remark 7.9.3, p.275, for scalar extension, §7.11,
  pp.278–280, for absolute specialness, and §14.8, pp.505–508,
  for adapted points. Book PDF pages equal printed pages plus 31.
- Authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`,
  SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
  PDF p.32 gives the adjoint construction for §6.1(c) and
  Definition 6.1.27. PDF pp.1–2 revise the proof of Proposition
  1.1.20. The Library proves the proposition using a squared
  midpoint estimate and a continuity argument valid at zero
  minimum distance.
  [Nearest-point projection proof](../../Langlands/Geometry/Metric/KPNearestPointProof.md).
