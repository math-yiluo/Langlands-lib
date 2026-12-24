# Conventions of Arthur and Mœglin–Waldspurger for the stabilized trace formula

The following works give the two sets of conventions for stabilization.

- J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
  groups*, American Mathematical Society Colloquium Publications 61, 2013
  (`arthur-2013-endoscopic-classification`), Chapters 2–3.
- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vols. 1
  and 2, Progress in Mathematics 316 and 317, Birkhäuser, 2016
  (`moeglin-waldspurger-2016-twisted-stabilization-1`,
  `moeglin-waldspurger-2016-twisted-stabilization-2`).

The rows on geometry, exceptional places and the trivial twist also cite J. Arthur, *A stable trace formula I. General
expansions*, J. Inst. Math. Jussieu 1 (2002) (`arthur-stable-trace-formula-I`), as "Arthur I".
The Tamagawa comparison also uses J. Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`), cited as “Arthur II”.

Each row gives the object, Arthur's convention, Mœglin–Waldspurger's (MW) convention and the
Lean declaration specifying the translation. Names ending in `Statement` and the name
`TwistedGroupDictionary` refer to propositions. For example, the theorem
`Langlands.Stabilization.Conventions.leviHeight` proves `LeviHeightStatement`.
A row without a declaration records a convention that both sources state identically.
Page numbers are printed pages. See the last section for
the PDF offsets. Conventions for the endoscopic classification and for the weighted fundamental
lemma are compared in [Interfaces for ordinary and twisted endoscopic
classification](../endoscopy/classification-interfaces.md) and in [the weighted fundamental
lemma note](../endoscopy/weighted-fundamental-lemma.md).

A notational warning applies to every row. MW write `G` for the connected group and `G̃` for
the twisted space. Arthur writes `G⁰` for the connected group and `G` for the twisted group
(triplet `(G⁰, θ, ω)`). Thus MW's `𝔞_G` is Arthur's `a_{G⁰}`, and MW's `𝔞_{G̃}` is Arthur's
`a_G`.

## Groups, twisted spaces and characters

| Object | Arthur | MW | Lean |
|---|---|---|---|
| Twisted group | Triplet `(G⁰, θ, ω)`, `G = G⁰ ⋊ θ` with distinguished point `1 ⋊ θ`, (3.1.3)–(3.1.4), p. 125 | Twisted space `G̃` with `γ g = ad_γ(g) γ`, I.1.1, p. 3 | `Langlands.Stabilization.Conventions.TwistedGroupDictionary` (module `TwistedGroupStatement`) gives division rule (3.1.4) and the formula `ad_{gγg′} = ad_g ∘ ad_γ ∘ ad_{g′}`. Choosing `γ` gives the Arthur chart with `θ = ad_γ`. Two such charts are isomorphic precisely when their twists agree modulo inner automorphisms. |
| Inner twisted space | Specialize the twist `θ` in (3.1.3), p. 125, to an inner automorphism | “à torsion intérieure”, I.1.1, p. 3, and the quasi-split case I.1.7, pp. 10–11 | `InnerTwistStatement`, part of `TwistedGroupDictionary` |
| Transport to the quasi-split inner form | Choose `ψ` and a splitting-preserving `θ* = Int(g_θ) ψ θ ψ⁻¹`, §3.2, p. 130 | Change the base point after identifying groups over the algebraic closure, I.1.1–2, pp. 3–4 | `ArthurInnerFormStatement` in `TwistedGroupDictionary` identifies the transported bitorsor for the given `ψ` and `g_θ`. It works on points and does not assert rationality of the change of origin. |
| Twisting character | The automorphic character `ω` on `G⁰(𝔸)` has Langlands dual `a_ω`, §3.1, p. 125 and §3.2, p. 130 | The class `𝐚` determines `ω` by Langlands duality, locally in I.1.5, pp. 8–9 and globally in VI.1.1, p. 591 | The character convention is identical. The choice of representative is treated separately below. |
| Representative of the dual class | Fix `a_ω` and use `ᴸθ_ω(g,w) = (θ̂(g)a_ω(w)⁻¹,w)`, §3.2, pp. 130–131 | The conjugation cocycle `c` represents the prescribed class locally, I.1.5, pp. 8–9. Globally the class is taken modulo the kernel of localization, VI.1.1, p. 591. | `Langlands.Stabilization.Conventions.TwistingCocycleStatement` identifies the data for cohomologous local prescriptions and for locally cohomologous global prescriptions. If `c(w) = a_ω(w) z w(z)⁻¹`, the element `z⁻¹ s̃ θ̂⁻¹` satisfies Arthur's equation. The central correction may vary by place. |
| `ω`-twisted action | Kernel `Σ_γ f(x⁻¹γy) ω(y)`, p. 128, and `(I_P(χ, y)φ)(x) = φ(xy) ω(θ⁻¹ xy)`, p. 127 | `ρ(xγy, ω) = ω(y) ρ(x) ρ(γ, ω) ρ(y)`, X.5.1, p. 1204 | Both sources use `ω(y)` on the right. The Library's `Langlands.TraceFormula.TwistedDiscrete.TwistCovariant` uses this identical convention. |

## Auxiliary data

| Object | Arthur | MW | Lean |
|---|---|---|---|
| Auxiliary datum | Central extension `G̃′ → G′` by an induced torus with an L-embedding `ξ̃′`, §3.2, pp. 131–133 | `G′₁`, `G̃′₁`, `C₁`, `ξ̂₁`, `λ₁`, I.2.1, p. 27 | The central extension is identical. `Langlands.Endoscopy.SimultaneousTransfer.Auxiliary` gives the extension and its twists. |
| Twist of the auxiliary group | `θ̃′` chosen trivial, p. 132 | `G̃′₁` à torsion intérieure, I.2.1, p. 27 | `Langlands.Stabilization.Conventions.ArthurAuxiliaryStatement`, first conjunct |
| Test functions | In `H(G, χ)` require `f(xz) = f(x) χ(z)⁻¹`, compactly supported modulo `X_G`, §3.1, p. 123 | `C^∞_{c,λ₁}(G̃′₁(F))`, compactly supported modulo `C₁(F)`, I.2.4, p. 34 | The second conjunct of `ArthurAuxiliaryStatement` gives `moduloCenterTestSpace = Auxiliary.testSpace` over a nonarchimedean local field for an `Auxiliary.Action` |
| Smooth tests on real and complex points | Local smoothness, right inverse character and support modulo the center from §3.1, p. 123 and §3.2, pp. 131–133 | Left inverse character on `C₁(F)` and the change by `λ̃₁₂` on paired lifts, I.2.4–5, pp. 34, 38 | `Langlands.Stabilization.Conventions.ArchAuxiliaryStatement` identifies the support and character conditions for `Archimedean.auxiliaryTests`. With both character laws and smooth local lifts in both directions it gives a unique linear equivalence on tests and its contragredient on their algebraic duals. |
| Change of auxiliary data | One datum fixed for each `G′`, pp. 131–133 | Gluing via `f₂(q) = λ̃₁₂(p,q) f₁(p)` on the fibre product, I.2.5, pp. 35–39, especially p. 38 | `Langlands.Stabilization.Conventions.AuxiliaryDistributionStatement` applies to aligned transitions over a nonarchimedean local field of characteristic zero with coherence on the target, convergent, locally constant stable orbital integrals and fixed measures. `Transition.testEquiv` induces `b` on stable quotients. The forward map on stable forms is `δ ↦ δ ∘ b⁻¹`, taking the orbital evaluation at `p` to `λ̃₁₂(p,q)⁻¹` times that at a paired `q`. |
| Stable forms on real and complex points | Auxiliary group fixed in §3.2, pp. 131–133 | Kernel of regular stable orbital integrals and change of test on the stable quotient, I.2.4–5, pp. 34, 38 | `Langlands.Stabilization.Conventions.ArchStableStatement` gives `SO_q(ef) = λ̃₁₂(p,q) SO_p(f)` for corresponding transversals with compatible quotient measures and an invariant multiplier. With target transversal independence, continuity and density of the paired locus, `δ ↦ δ ∘ e⁻¹` identifies stable forms. |

## Weyl factors and determinants

| Object | Arthur | MW | Lean |
|---|---|---|---|
| Spaces `a_G`, `a_M^G` | `a_G = a_{G⁰}^θ` and `a_M^G` is the null space of `a_M → a_{G⁰,θ}`, §3.1, pp. 125–126 | `𝔞_{G̃}` for the split part of `Z(G)^θ` and quotients `𝔞_M/𝔞_G`, `𝔞_G/𝔞_{G̃}`, X.5.1, pp. 1205–1206 | `Langlands.Stabilization.Conventions.BasedLeviStatement` realizes `TwistedLeviSpaces` in the standard Levi cocharacter space and identifies the projection and fixed space. A positive period on the center suffices for the complement in the next row. The action of the based representative on the Levi requires a stable index. |
| Determinant in the discrete part | `∣det(w − 1)_{a_M^G}∣⁻¹`, (3.1.1), p. 124 | `∣det(u − 1)_{𝔞_M/𝔞_G}∣⁻¹` (X.5.1, p. 1205) times `j(G̃)⁻¹`, where `j(G̃) = ∣det(1 − θ)_{𝔞_G/𝔞_{G̃}}∣` (p. 1206 and VI.6.2, p. 706) | `ArthurMWDeterminantStatement` and `ArthurKSDeterminantStatement` give `∣det(w − 1)_{a_M^G}∣ = ∣det(w − 1)_{𝔞_M/𝔞_G}∣ · j(G̃)` for a compatible Weyl action when the kernel and image of `Ad θ − 1` are complementary. |
| Kottwitz–Shelstad's determinant | With the measures of Kottwitz–Shelstad use `a_M^{G⁰}`. Arthur identifies `∣π₀(κ_G)∣⁻¹` with `∣det(Ad θ − 1)_{a_{G⁰}^G}∣⁻¹` in (3.2.5), p. 136. | The factor on the central quotient is `j(G̃)⁻¹`, VI.6.2, p. 706. | `ArthurKSDeterminantStatement` factors the determinant. `Langlands.Stabilization.Coefficient.ArthurDeterminantStatement` gives the precise restriction index in the component formula. |
| Weyl weights | `∣W_0^M∣ ∣W_0^G∣⁻¹`, `W_0` of `G⁰`, (3.1.1), p. 124 | `w(M) = ∣Norm_{G(F)}(M)/M(F)∣`, X.5.1, p. 1205 | `Langlands.TraceFormula.TwistedDiscrete.ProperLevi.sum_semistandard_weight` sums the weights over an orbit of Levi subgroups to `∣W^G(M)∣⁻¹`. MW print `w(M)` where this count gives `w(M)⁻¹`. `Langlands.Stabilization.Spectral.ProperCoefficientStatement` gives the comparison on regular classes using `LeviWeylCountStatement`. |

## Endoscopic data and global coefficients

| Object | Arthur | MW | Lean |
|---|---|---|---|
| Endoscopic datum | `(G′, 𝒢′, s′, ξ′)`, §3.2, pp. 130–131 | `(G′, 𝒢′, s̃)`, `s̃ ∈ Ĝθ̂`, I.1.5, pp. 8–9 | `ArthurDualStatement` and `ArthurDatumStatement` in `TwistedGroupDictionary` identify centralization by `s ⋊ ᴸθ_ω` with `Ad_{s̃}(g,w) = (c(w)g,w)` on the endoscopic subgroup for its actual conjugation cocycle `c`, with `s̃ = s θ̂`. For `θ = 1` and `c = 1`, `ArthurDualStandardStatement` gives ordinary commutation. |
| Automorphism groups | `Out_G(G′) = Aut_G(G′)/Int_G(G′)`, p. 131 | `A = Aut(G′)`, `Out(G′)`, I.1.5, p. 9. Component and barred orders in VI.5.1, p. 693 and VI.6.2, pp. 706–707. | `Langlands.Stabilization.Coefficient.AutomorphismIndicesStatement` and `OuterFiniteStatement` in the global elliptic matrix model with reductive ambient group and diagonal Cartan for `Ĝ′`. Put `U = Z(Ĝ)^Γ`, `B = Ĝ′ U`, `R = Ĝ′ U⁰`, `A₀ = ker(A → Out(G′))`. The component order of `A/Ĝ′` is `[B : R] [A : B]`. The barred order `[A : B]` is `[A₀ : B] ∣Out(G′)∣`, with `centralDefect = [A₀ : B]`. |
| Global coefficient | `ι(G, G′)`, (3.2.4), pp. 135–136 | `i(G̃, G′)`, VI.5.1, p. 693, and VI.6.2, p. 706 | In the reductive matrix model with a diagonal Cartan for the endoscopic dual, `Langlands.Stabilization.Coefficient.MWArthurCoefficientStatement` gives `ι = [target : im r] · centralDefect · i`, where `r = kappaRestriction A.θ`. Equality holds exactly when `r` is surjective and the defect is one. |

### Labesse's elliptic coefficient and the moving determinant

For corresponding elliptic data the comparison to establish is
\[
 J(L)=j(\widetilde G)>0,\qquad
 a(E)=\iota_{\rm KS}=j(\widetilde G)i_{\rm MW},\qquad
 a(E)/J(L)=i_{\rm MW}.
\]
Here \(i_{\rm MW}=i(\widetilde G,G')\). The subscript on \(\iota_{\rm KS}\)
distinguishes it from Arthur's coefficient in the table. In the matrix
model of that row, `Coefficient.mwArthurCoefficient` proves the middle
equality between KS and MW. The passage from Labesse's data requires
additional comparisons, detailed below. Lean names in this subsection
are relative to `Langlands.Stabilization`.

Labesse, *Stable twisted trace formula: elliptic terms* (2004), V.2,
p. 524 and V.4, pp. 528–529, uses
\[
 T_e(f,\omega)=\sum_E a(E)ST_e^E(f^E),\qquad
 a(E)=\frac{J(L)\tau(G)}{\lambda(E)c(L,H)d(L)\tau(H)}.
\]
In `TwistedElliptic.EllipticEndoscopy.Measures`, `coefficient` uses
`EllipticMeasures.twistedTau` and `ratio_spec` fixes the direction of the
Haar comparison \(d\zeta=c(L,H)(n_\theta)_*dz\) from \(A_L\) to \(A_H\).
The factor \(c(L,H)\) therefore multiplies the orbital integral after
central averaging. The proof of the averaged identity needs matching on
all corresponding translates. This change of variables already occurs
inside V.4.2 and is distinct from dividing the entire expansion by
\(J(L)\). With the same stable distributions, each term of the divided
expansion is \(i_{\rm MW}ST_e^E(f^E)\) once the comparison holds.

To compare the determinants, identify the real dual of the rational
characters of \(G\) with the real scalar extension of the split lattice
in `Coefficient.GlobalData`, intertwining the two differences up to
sign. This identifies their kernels and conjugates the induced maps
on the quotients up to sign. Taking absolute determinants and using
`Coefficient.quotientDeterminant` for change of scalars gives \(J=j\).
`TwistedElliptic.jacobian_pos` uses invertibility on this quotient.

For the remaining factors put \(Z=Z(\widehat G)\),
\(Z_1=Z\cap\widehat H\), \(U=Z^\Gamma\),
\(C=|\pi_0((Z/Z_1)^\Gamma)|\) and \(P=|\pi_0(U^0\cap Z_1)|\).
These last orders correspond to `centralQuotient` and `overlap` in
`Coefficient`. Kottwitz–Shelstad, *Foundations of twisted endoscopy*
(1999), Lemma 6.4.B and §7.4, p. 115, give the expression
\[
 \iota_{\rm KS}=\frac{\tau_1(G)P}{C\,|\mathrm{Out}_G(H)|\,\tau_1(H)}.
\]
One must identify the induced outer group with Labesse's outer
automorphisms and compare the two connected covolumes with
\(\tau_1(G),\tau_1(H)\). In `TwistedElliptic.HasConnectedOrder` this
involves both the degree-one adelic-class group and the kernel of
localization. The remaining identity is \(J C=d(L)c(L,H)P\).

Here is a finite-index reduction, following KS (6.4.13)–(6.4.14),
pp. 99–101. Take \(X=X_F^*(G)\), \(Y=X_F^*(I)\) for an adapted elliptic
centralizer, including torsion in \(Y\), and write
\(X^\theta\xrightarrow{b}X_\theta\xrightarrow{r}Y\) for projection
and restriction. The comparisons needed for this reduction are as follows.

* The map \(rb\) is injective, the cokernels are finite and
  \(|\mathrm{coker}\,b|=J\). The last index is the index of the image
  of \(1-\theta\) on \(X/X^\theta\).
* Identify the endoscopic character coordinates on \(A_L\) via the
  conorm with those given by \(rb\). Then the unit boxes in
  `TwistedElliptic.IsSplitHaar` give \(c(L,H)=|\mathrm{coker}(rb)|\).
  The index on the free part counts the change of volume, and the
  centralizer box has mass \(1/|Y_{\rm tors}|\).
* Identify \(|\ker r|=P\) by the dual torus component calculation.
  For \(d(L)\), identify the dual of the degree-one cokernel of
  `TwistedElliptic.TorusResolution` with the quotient of the component
  group of order \(C\) by the image of an injection of
  \(\mathrm{coker}\,r\), as in the exact sequence from (6.4.13).
  This gives \(d(L)|\mathrm{coker}\,r|=C\).

Indeed, injectivity of \(rb\) gives the exact sequence
\[
 0\longrightarrow\ker r\longrightarrow\mathrm{coker}\,b
 \longrightarrow\mathrm{coker}(rb)\longrightarrow
 \mathrm{coker}\,r\longrightarrow 0 .
\]
Taking orders gives \(J|\mathrm{coker}\,r|=P c(L,H)\). Multiplying
by \(d(L)\) yields the claimed identity. This argument is conditional
on the geometric, measure and cohomological identifications above.

For the pinned principal \(GL_2\) datum over \(\mathbb Q\) with trivial
character, `Coefficient.evenGLCoefficient` specializes to \(j=2\),
\(\iota_{\rm KS}=1\) and \(i_{\rm MW}=1/2\). Thus the matching Labesse
values under the comparison are \(a(E)=1\) and \(a(E)/J(L)=1/2\).
For the identity twist `TwistedElliptic.jacobian_refl` gives \(J=1\).

## Exceptional places

The two sources choose different sets of exceptional places, so no row in this section is an
identical convention. Each declaration is a statement comparing the two choices.

| Object | Arthur | MW | Lean |
|---|---|---|---|
| Ramification sets | Arthur I, pp. 13, 24, 30, infinite places and the ramification of `G`, `Z`, `ζ` | VI.1.1, p. 592, infinite places, ramification of `G`, failure of the twisted hyperspecial and inflation tests, small primes. VI.1.15, p. 613, adds the ramification of the character for the central extension | `Langlands.Stabilization.Conventions.ExceptionalPlacesStatement` (`arthurRam`, `mwRam`, `mwCentralRam`). Inverting the characters preserves the character test |
| Hyperspecial subspace | Arthur I, pp. 24, 30, the unramified connected group and its local levels | I.6.1 (2)–(4), p. 156, a twisted hyperspecial subspace | `Langlands.Stabilization.Conventions.HyperspecialStatement` gives the comparison. At the identity twist, existence reduces to a pinned level |
| Twisting class | Arthur I, p. 24, no twisting class | I.1.5, pp. 8–9, and I.6.1 (3), p. 156, the class comes by inflation in cohomology | `Langlands.Stabilization.Conventions.ResidueInflationStatement` shows that the condition does not depend on the representative and holds for the trivial class |
| Fundamental lemma and a common set | Arthur I, Assumption 5.2, p. 71, and Corollary 8.2, p. 108, require that `V` contain the ramification and `V_fund(G)`, for which no formula is given | VI.1.1, p. 592, and VII.2.1, p. 774, require `p > 5` and `p > N(G)[F_v : ℚ_p] + 1` (I.6.1 (Hyp), p. 157, uses the ramification index instead of the degree). VI.1.10, pp. 604–605, adds unit conditions on the values of the system of functions | `Langlands.Stabilization.Conventions.PrimeBoundsStatement` and `ExceptionalPlacesStatement` (`commonPlaces`) show that the union of the required sets serves both under the finiteness hypotheses. |
| Initial model | Arthur 2013, §3.3, p. 139, `G` unramified outside the set | VI.1.1, pp. 591–592, also models over the ring of integers away from the set | `Langlands.Stabilization.Conventions.IntegralPlacesStatement` gives the comparison. At the identity twist the model of the group gives the twisted model |
| Test factors | Arthur 2013, pp. 129, 134, spherical functions outside the set | VI.1.1, pp. 592–593, extension by unit functions | `Langlands.Stabilization.Conventions.TestPlacesStatement` shows that in the ordinary case a unit function is a spherical function supported on the local compact subgroup |

## Measures, heights and discriminants

| Object | Arthur | MW | Lean |
|---|---|---|---|
| Levi height `H_M` | `e^{⟨χ, H_M(x)⟩} = ∣χ(x)∣_𝔸` for rational characters `χ` of `M`, §3.1, pp. 121–122, 124 | Height pairing with the rational characters fixed by the twist, vol. 1, II.1.6, p. 197, and IV.1.1, p. 424. The local origins of `p̃_V` outside `V` lie in the hyperspecial subsets, VI.1.1, pp. 592–593. | `Langlands.Stabilization.Conventions.LeviHeightStatement` identifies MW's sum of local terms (`mwLeviLog`) and finite-set formula (`mwFiniteLog`) with Arthur's pairing on invariant characters. At the identity twist every rational character is invariant. Neither height depends on the twisting character. |
| Local parabolic height | Local contribution to the adelic identity, §3.1, pp. 121–122 | Logarithm on invariant characters and relative volume, II.1.2, pp. 185–186 and II.1.6, p. 197 | `Langlands.Stabilization.Conventions.LocalLeviHeightStatement` gives `log q` times the projection of ordinary negative valuation coordinates for matching parabolics with the same compact subgroup. At the identity twist all rational characters contribute. For a positive orthogonal set with a matching bijection, the relative hull volume scales by `(log q)^dim V` on the relative space `V`. |
| Projected height and split centre | Project `H_M(ma)` to the fixed space. For an Iwasawa factorization `u(ma)k`, obtain the same projection from `H_P`, §3.1, pp. 121–122, 124–126. | Invariant characters determine the projected height, II.1.6, p. 197 and VI.1.1, pp. 592–593. The height space maps into the archimedean centre, X.5.1, p. 1205. | `Langlands.Stabilization.Conventions.ProjectedHeightStatement` identifies `B.height m` by the local sums at `ma` for `a = B.a`. At the identity twist and `a = 1` it recovers `H_M(m)`. If the twist preserves the positive split centre, `B.lift` has image its fixed subgroup. |
| Adelic and positive split centre measures | Haar measure on `G⁰(𝔸)/A⁺_{G,∞}`, §3.1, pp. 128–129 | Fix compatible measures on the real height spaces, VI.1.3, p. 595 and X.5.1, pp. 1204–1206 | `Langlands.Stabilization.Conventions.HeightMeasureStatement` gives the quotient in translated zero-height coordinates. Scaling the adelic and fixed-height measures by `a` and `b` relative to Haar and inner product volume scales the quotient by `a/b`. This treats the positive split centre. |
| Norm-one quotient and Tamagawa factors | Absolute Tamagawa numbers in the descent weight, Arthur II, §1, pp. 12–14, (1.7) | Height lattice of covolume one for Tamagawa normalization, VI.1.3, p. 595. Compare VII.3.3 (1), p. 791 and VII.4.1 (3), pp. 795–796. | `Langlands.Stabilization.Conventions.TamagawaMeasureStatement` gives the measure change and, under `KottwitzVolume` or `OnoVolume`, the quotient mass `τ* = τ/b` for height covolume `b`. With Kottwitz volumes `stableWeight` uses the corrected masses `b τ*` of the group and its descendant. |
| Logarithmic strip | Use the norm-one quotient in the absolute Tamagawa number, Arthur II, §1, pp. 12–14 | For the height measure of covolume one, VI.1.3, p. 595 and VII.4.1, pp. 795–796, take a unit box in coordinates dual to a basis of rational characters. | `Langlands.Stabilization.Conventions.LogStripStatement` identifies the mass in this strip of a rational fundamental domain in the full adelic group with the mass of the norm-one quotient for a connected reductive group. For any measurable coordinate region the multiplier is its Lebesgue measure. |
| Generalized discriminant | Arthur I, §1, p. 15. The first nonzero coefficient of `det((1 + t)I − Ad(x))` is field-valued, including at singular points. | I.1.3, p. 5 and I.2.4, pp. 34–35. Take the normalized absolute value of `det(1 − T_s)` on the quotient by the fixed Lie subspace for the semisimple part `s`. | `Langlands.Stabilization.Conventions.WeylComparisonStatement` identifies the shifted coefficient for `T_x = d(Int(x)θ)` with the moving determinant for twisted semisimple `s` when the twist has finite geometric outer order, `T_x` commutes with `T_s` and their difference is nilpotent. This includes `x = s`. The identity twist gives the ordinary discriminant at every point. |
| Semisimple orbital integral over a nonarchimedean local field of characteristic zero | Arthur I, pp. 3, 15, 17, before (1.1). For the full Levi, multiply the neutral orbital integral by one square root of the absolute discriminant. | I.2.4, pp. 34–35. Write `H = G_γ(F)` for the neutral rational centralizer and `Z = Z_G(γ; F)` for the full one. Multiply the normalized neutral integral by `[Z : H]⁻¹` in the transfer sum. | `Langlands.Stabilization.Conventions.OrbitalComparisonStatement` gives pushforward of the neutral quotient measure as `[Z : H]` times the full one for compatible Haar measures. Thus `[Z : H]⁻¹ fullSemisimpleJ` uses the full quotient, with the same square root. It vanishes if `ω` is nontrivial on `Z`. The identity twist with trivial character gives the ordinary formula. |
| Regular orbital integrals on real and complex points | The square root `A_p` of the absolute generalized discriminant and the neutral quotient in Arthur I, pp. 3, 15, 17, before central averaging in (1.1). Compare Shelstad (2012), §2, pp. 1924–1925 and §5, p. 1937. | In I.2.4, pp. 34–35, `I_p` includes `A_p`, and transfer uses the inverse rational index `k_p⁻¹`. Write `d` for the square root of `d(θ*)`. The coefficient of `k_p⁻¹ I_p` on p. 35 is `d · Δ₁`. | `Langlands.Stabilization.Conventions.ArchOrbitalStatement` gives `k_p⁻¹ I_p = d · sourceRoot(p) · sourceOrbital(p)` for compatible measures with counting measure on rational components. The full centralizer quotient occurs in `sourceOrbital`. For a geometrically inner source twist `d = k_p = 1`. With arbitrary zero-extended multiplier `b_{δ,p}` the target root times `transferSum` has summands `(b_{δ,p}/d) k_p⁻¹ I_p`. The calculation leaves factor identification and convergence open. |
| Regular orbital integrals for transfer | The summands in the transfer mapping, §3.2, pp. 131–132. In the raw convention of Kottwitz–Shelstad (1999), §5.5, pp. 70–71, integrate over the full source quotient without discriminants. | I.2.4, pp. 34–35. Use the neutral quotient with rational component index and sum once per rational class. On the auxiliary side integrate by lifts from the group downstairs. | `Langlands.Endoscopy.Transfer.OrbitalStatement` converts the unnormalized neutral integral to `sourceOrbital` by the reciprocal index. With coherent measures `stableOrbitalIntegral` is independent of the transversal and transforms by the inverse central character. |
| Local matching coefficients | Arthur §3.2, (3.2.1), p. 131, factors the global kernel into local factors. For raw orbital integrals the discriminant quotient is `Δ_IV = D_G(p)/D_H(δ̄)` with `D` denoting **square roots** here, Kottwitz–Shelstad (1999), §4.5, p. 46. | I.2.4, pp. 34–35. The normalized row has `b = d(θ*)^{1/2}` outside the sum with factor `Δ₁`. | `Langlands.Endoscopy.Transfer.MatchingStatement` compares the matching equations on a nonarchimedean field of characteristic zero with compatible measures and convergence. `rawFactor = b · Δ₁ · Δ_IV` uses extension by zero. The equivalence includes the two formulations of transfer existence and leaves the absolute normalization of `Δ₁` as input. |

## The trivial twist

Set `θ = 1`, `ω = 1` and `𝐚 = 1`. The geometric and spectral comparisons use the
same input distributions and transfer relations on both sides. They identify the
coefficients and the sums formed from these inputs. Existence of transfers and
analytic stabilization are separate questions.

| Object | Arthur | MW | Lean |
|---|---|---|---|
| Global coefficient | `ι(G, H)`, (3.2.4), pp. 135–136 | `i(G, H)`, VI.5.1, p. 693 and VI.6.2, p. 706 | For standard data in the matrix model above, `Langlands.Stabilization.Coefficient.ArthurKottwitzCoefficientStatement` gives `j = ∣π₀(κ_G)∣ = 1` and equality of MW, Arthur, Kottwitz and Kottwitz–Shelstad coefficients. |
| Elliptic and orbital coefficients | Proper sum, residual and endoscopic coefficients, Arthur I (7.1)–(7.4), pp. 92–95 | Subtract the proper transfers and include the distinguished term in the quasi-split case, VI.5.2 and VI.5.4, pp. 694, 696 | `Langlands.Stabilization.Conventions.TrivialTwistExpansionStatement`, first conjunct, identifies both coefficient families and evaluates the proper distribution on matching tests when the transfers match the bases. Global standard representatives may have a locally trivial secondary cocycle. |
| Geometric forms | Quasi-split residual and endoscopic forms in Arthur I, §7, (7.5)–(7.6), pp. 95–97 | Sum of proper transfers, VI.5.2 and VI.5.4, pp. 694, 696 | `TrivialTwistExpansionStatement` identifies each part. By the definition of `DistributionBasis.blockSum`, summing `transferredPart` over the semisimple parts gives the same proper sum `P` in both ranges. In the quasi-split case `residualForm = I − P` and `endoscopicForm = I`. Otherwise `endoscopicForm = P`. |
| Full and proper endoscopic sums | (3.2.3), p. 134 and Arthur I (10.1)–(10.2), (10.14)–(10.15), pp. 131, 141 | VI.5.9–10, pp. 704–705 and X.8.1 (1), p. 1241 | `TrivialTwistExpansionStatement`, second conjunct, identifies the full finite sums for transfer-invariant forms. For MW's proper sum `P`, Arthur's `stableForm` is `I(f) − P` and `endoscopicForm` is `P + ε(G)(I(f) − P)`. |
| Levi spaces and determinants | `a_G = a_{G⁰}` and `a_M^G = a_M^{G⁰}`, pp. 124–126, 136 | `j(G̃) = 1`, VI.6.2, p. 706 and X.5.1, pp. 1205–1206 | `Langlands.Stabilization.Conventions.TrivialTwistDeterminantStatement` identifies the spaces and determinants. |
| Orbital integrals | Ordinary conjugation, Arthur I, p. 17 | Chart at `1`, I.1.1, p. 3 and I.2.4, pp. 34–35 | `Langlands.Endoscopy.TwistedSpace.ordinaryComparison` identifies the chart and the centralizer and compares integrals for compatible measures. `Langlands.TraceFormula.orbitalIntegral` specializes `twistedOrbitalIntegral` at the identity. |
| Discrete trace | Multiplicities in the ordinary discrete trace, §3.1, p. 124 | Identity twist in the discrete representation, X.5.1, pp. 1203–1204 | `Langlands.TraceFormula.TwistedDiscrete.identityTwist` gives the multiplicity formula. `canonicalIdentityTwist` identifies the canonical twisting isometry with the identity. |
| Selected discrete distribution | Ordinary discrete part, (3.1.1)–(3.1.2), pp. 124–125 | Weighted regular-class terms and Fourier integral, X.5.1, pp. 1204–1206 | `Langlands.Stabilization.Conventions.TrivialTwistSpectralStatement` uses unit origin and identity implementing isometry. It gives ordinary right translation, transfer by `g ↦ d⁻¹g`, and the Fourier shift with phase `−2πi⟨qH_G(g),p⟩`. The coefficient at `X` uses `+2πi⟨X,p⟩`. `atRadius` sums the zero coefficients, with one inverse normalizer order and one inverse absolute determinant per proper class. These equalities do not assert convergence. |

## Editions and page offsets

PDF pages are counted from 1 at the first page of the file.

- Arthur I and II use the printed pagination of the registered preprints. In the cited sections the PDF page equals the printed page.

- For Arthur 2013 subtract 16 from the PDF page (§3.2 begins on printed p. 130, PDF p. 146).
- For MW vol. 1 subtract 28 from the PDF page (printed p. 3 is PDF p. 31).
- MW vol. 2 continues the pagination of vol. 1. In Chapter VI printed page = PDF page + 560
  (VI.6.2 on printed p. 706, PDF p. 146). In Chapter X printed page = PDF page + 561 (X.5.1,
  printed p. 1205, is PDF p. 644). Check the running head before converting.
