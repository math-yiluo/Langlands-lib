# The pinned twist of `GL₂` over a nonarchimedean local field

The module `Langlands.TraceFormula.Local.PinnedGLStatement` states
`PinnedGLStatement`, which evaluates the Library's p-adic twisted objects (the
twisted space `rationalTwist`, its centralizers and the density
`ParabolicHeights.centralizerDensity` of the equisingular integral
`equisingularJ` of the module `EquisingularJ`) on a nontrivial twist: the
pinned outer automorphism `twist F`, `θ(g) = J ᵗg⁻¹ J⁻¹`, of `GL₂` over a
nonarchimedean local field `F`, defined in the module `PinnedGL`. The module
states the result and does not prove it.

## Statement

`PinnedGLStatement` quantifies over a nonarchimedean local field `F` and is the
conjunction of eight clauses. Twisted conjugation is the Library's
`rationalTwist (twist F)`, with `conj x y = x⁻¹ y θ(x)`.

1. On rational points, `θ(x) = J · ᵗx⁻¹ · J⁻¹`: `points F` of the image of `x`
   under `twist F` is `J F * matrixContragredient (points F x) * (J F)⁻¹`.
2. `θ` preserves the upper triangular matrices: if the `(1, 0)` entry of `x` is
   zero, so is that of `θ(x)`.
3. `θ` preserves the diagonal matrices: if both off-diagonal entries of `x` are
   zero, so are those of `θ(x)`.
4. `θ` fixes every `upper F b`. With 2 and 3, `θ` preserves the standard pinning
   (the upper triangular Borel subgroup, the diagonal torus and the simple root
   vector).
5. Twisted conjugation of the origin: `conj x 1 = centralPoint F (det x)⁻¹`,
   i.e. `x⁻¹ θ(x) = det(x)⁻¹ · 1`.
6. The twisted centralizer of the origin is the symplectic group of `J`: `x`
   lies in `(rationalTwist (twist F)).centralizer 1` if and only if
   `x J ᵗx = J`.
7. The same centralizer is `SL₂(F)`: `x` lies in it if and only if
   `det x = 1`.
8. The density of the equisingular integral at the origin: for parabolic
   heights `D : ParabolicHeights (twist F) (twist F) I V` of the full group (the
   Levi is `GL₂` itself with the same twist), with a finite index type `I` and a
   finite-dimensional real space `V`, whose chart sends the origin to the
   origin (`D.point 1 = 1`), every model `C : PointCentralizer (twist F) (D.point 1)`
   of the full twisted centralizer, every equisingularity proof `hs`, every Haar
   measure `dV` on `V`, every character `ω` of `GL₂(F)` whose kernel contains
   the neutral points of `C`, every function `f` on `GL₂(F)` and every `x`,

   `D.centralizerDensity dV C hs ω f (H x) = ω(x) · f(centralPoint F (det x)⁻¹) · v(H x)`,

   where `H x` is the left coset of `x` and `v = D.centralizerWeight dV C hs`.

## Mathematical content

For an invertible `2 × 2` matrix `x` one has `x J ᵗx = det(x) J`, so
`J ᵗx⁻¹ J⁻¹ = det(x)⁻¹ x`. Hence on `GL₂` the pinned twist is
`g ↦ det(g)⁻¹ g`, and the clauses follow from this formula:
`x⁻¹ θ(x) = det(x)⁻¹ · 1`, and `θ(x) = x` exactly when `det x = 1`, i.e. when
`x J ᵗx = J`. In clause 8 the point of the origin is `D.point 1 = 1`, and the
kernel of `ω` contains the neutral points of `C`, so the integrand
`ω(x) f(x⁻¹ · 1 · θ(x))` of `weightedOrbit` is `ω(x) f(det(x)⁻¹ · 1)`.
By the definition of `equisingularJ`, its value at the origin, for a Jordan
decomposition whose semisimple part has image `1`, is
`sqrtDiscriminant (twist F) 1` times the integral of this density against the
quotient measure of the orbit measure; the statement does not evaluate that
integral.

## Mathematical origin

Arthur (*The endoscopic classification of representations: orthogonal and
symplectic groups*, 2013, §1.2, (1.2.1), printed p. 9) defines the
automorphism `θ̃(N)(x) = J̃ ᵗx⁻¹ J̃⁻¹` of `GL(N)` and notes that it stabilizes
the standard splitting of `GL(N)`; for `N = 2` its matrix is
`J = [[0, 1], [-1, 0]]`. MW II.1.2 (Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, printed pp. 185–186) defines the twisted
weighted orbital integral at a `G̃`-equisingular element `γ` as
`D^{G̃}(γ)^{1/2} ∫_{M_γ(F)\G(F)} ω(g) f(g⁻¹ γ g) v^{G̃}_{M̃}(g) dg`, where on
the twisted space `g⁻¹ γ g` is twisted conjugation. The module takes `N = 2`
and `γ = 1` over a nonarchimedean local field and checks that the Library's
p-adic twisted objects give the expected twisted conjugation, twisted
centralizer and integrand for this twist. Clause 4 is the part of the
splitting statement that concerns the simple root vector, in the form of the
unipotent matrices `[[1, b], [0, 1]]`. It is the p-adic counterpart of
`Langlands.Stabilization.Local.WeightedReal.PinnedGL.PinnedGLCheckStatement`.
