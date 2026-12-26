# The auxiliary constant term with a central character

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, §I.2.4 pp. 34–35
and §I.3.1 pp. 56–57 (`moeglin-waldspurger-2016-twisted-stabilization-1`), work with test
functions on a central extension `G̃₁(F)` of the twisted space `G̃(F)` by a central torus `Z`,
with a prescribed central character and support compact modulo `Z(F)`. On p. 57 they extend the
constant term to this setting. The normalized formula follows Waldspurger, *La formule des
traces locale tordue*, §5.4 p. 125 (`waldspurger-2012-formule-traces-locale-tordue`), as in the
module `Langlands.TraceFormula.Local.ConstantTerm.Basic`: the integral runs over the unipotent
radical and the compact subgroup of the quotient group `G`, with the measure deduced from the
Haar measures on `G(F)` and `M(F)`, and `K` acts on `G̃₁(F)` by conjugation through lifts.

## The auxiliary chart

`AuxiliaryChart P B₁ C₁ Z` is a central extension over a twisted Levi chart `P : LeviChart B C`
(with `B : TwistedSpace G X`, `C : TwistedSpace M Y`, unipotent radical `P.U` and compact
subgroup `P.K`). Its fields are:

- `ambient`: the twisted space `B₁ : TwistedSpace G₁ X₁` is topological;
- `π : G₁ →ₜ* G`, `surjective`, `openMap`: a surjective open continuous homomorphism;
- `i : M₁ →ₜ* G₁`, a continuous homomorphism (injectivity is not required), and `c : Z →* M₁`,
  with `Z` a commutative group, such that `i ∘ c` lands in the center of `G₁` (`central`) and its
  image is the kernel of `π` (`kernel`);
- `conjCenter`: conjugation by `i(c(a))` is trivial on `X₁`. For a twisted space `G̃₁ = G₁ θ`,
  conjugation by a central `z` is `x ↦ z⁻¹θ(z) x`, so this holds when the twist fixes `Z`
  pointwise, for instance when it is geometrically inner as in the auxiliary extensions
  `SimultaneousTransfer.Auxiliary` of the Library;
- `j : Y₁ → X₁`, continuous (`continuousJ`), a morphism of twisted spaces over `i` from
  `C₁ : TwistedSpace M₁ Y₁` (`left`, `right`);
- continuous maps `πX : X₁ → X` and `πY : Y₁ → Y` over `π`: `πX(g x) = π(g) πX(x)`,
  `πX(x g) = πX(x) π(g)` (`projectLeft`, `projectRight`) and `πX(j y) = P.j(πY y)` (`projectJ`);
- `surjectiveY`, `openY`, `fiberY`: `πY` is surjective and open, and `πY y = πY y'` exactly when
  `y' = c(a) y` for some `a ∈ Z`. So `πY` identifies `Y` with the quotient of `Y₁` by the action
  of `Z` through `c`, as for the preimage `M̃₁(F)` of `M̃(F)` in a central extension by an induced
  torus, where `M₁(F) → M(F)` is surjective with kernel `Z(F)`;
- `σ : P.U →ₜ* G₁` with `π ∘ σ` the inclusion of `P.U` (`lift`): the lift of the unipotent
  radical.

The structure does not express that `Z` is a torus: `Z` is an abstract commutative group mapping
onto the kernel of `π`, and the statements below do not need more.

`AuxiliaryChart.act g x` is `B₁.conj (Function.surjInv A.surjective g) x`, conjugation of
`x ∈ X₁` by a chosen lift of `g ∈ G`. By `conjCenter` and `kernel`, every lift gives the same
point.

## The auxiliary constant term

For Haar measures `dg` on `G` and `dm` on `M`, a character `ω : G →* ℂˣ` and `f : X₁ → ℂ`,
`AuxiliaryChart.constantTerm dg dm ω f y` is

$$
 f_{M_1,\omega}(y)=\delta_P(\pi_Y y)^{1/2}\int_{U\times K}\omega(k)\,
 f\big(k^{-1}\,j(y)\,\sigma(u)\,k\big)\,du\,dk ,\qquad y\in Y_1,
$$

with `δ_P = P.modulus`, the conjugation by `k ∈ P.K` given by `act`, and `du dk` the measure
`P.radicalMeasure dg dm` of the module `Langlands.TraceFormula.Local.ConstantTerm.Iwasawa`.
The character `ω` is a character of the quotient `G`; a character of `G₁` trivial on the image
of `Z` is of this form, since `π` is surjective.

## Statements

- `AuxiliaryCentralStatement`: for a character `χ : Z →* ℂˣ`, if
  `f(i(c(a)) x) = χ(a)⁻¹ f(x)` for all `a` and `x`, then
  `f_{M₁,ω}(c(a) y) = χ(a)⁻¹ f_{M₁,ω}(y)` for all `a` and `y`. This is the convention of
  `SimultaneousTransfer.Auxiliary.testSpace`.
- `AuxiliaryCompactStatement`: let `ω` and `f` be continuous, and let the support of `f` lie over
  a compact subset of `X` (`f x ≠ 0 → πX x ∈ S`, the support condition of
  `SimultaneousTransfer.Auxiliary.testSpace`). Then the integrand is integrable at every
  `y ∈ Y₁`, `f_{M₁,ω}` is continuous, and, for `Y₁` locally compact, its support is compact
  modulo `Z`: there is a compact `Ω ⊆ Y₁` such that every `y` with `f_{M₁,ω}(y) ≠ 0` has a
  translate `c(a) y` in `Ω`. The reason is that `πX` carries the integrand at `(y, u, k)` to
  `k⁻¹ P.j(πY y) u k`, so the closed embedding `P.product` confines `(πY y, u)` to a compact set
  and `πY y` to a compact subset `T` of `Y`. Since `πY` is open and surjective and `Y₁` is
  locally compact, `T` is covered by the images of finitely many compact subsets of `Y₁`; their
  union is `Ω`, and `fiberY` moves a point over `T` into `Ω` by an element of `Z`.
- `AuxiliaryComparisonStatement`: comparison with `SimultaneousTransfer.AuxiliaryLevi.constant`
  over a nonarchimedean local field. The data are auxiliary extensions `E : Auxiliary θ φ` and
  `B : Auxiliary σ ψ`, compatible Levi coordinates `L : AuxiliaryLevi E B`, stable data
  `S : Stable E`, a twisted Levi chart `P` on the rational points of the downstairs groups with
  locally constant modulus, and an auxiliary chart `A` over `P` on the rational points of the
  upstairs groups. Let `du` and `dk` be Haar measures on `P.U` and `P.K` whose product satisfies
  the Iwasawa formula for `dg` and `dm`. Assume:
  - `P.parabolicChart h du dk = L.down.chart`;
  - `A.π` is `E.project`, `A.j` is `L.up.chart.j`, and `A.πY` is `B.project` (so the fields
    `surjectiveY`, `openY` and `fiberY` of `A` are properties of `B.project`);
  - `A.σ u` is `L.radical u` for `u ∈ P.U`.

  Then `A.constantTerm dg dm 1 f.val y = L.constant S f y` for every `f ∈ E.testSpace S.χ` and
  every `y`. The character is `ω = 1` because `AuxiliaryLevi.constant` carries no character. The
  root `L.down.chart.root` is then `√(P.modulus)`, as in the module
  `Langlands.TraceFormula.Local.ConstantTerm.Parabolic`. The conjugation `S.action.act` agrees
  with `act`, since both are conjugation through lifts.
- `AuxiliaryStatement` is the conjunction of the three.

The module states these properties and does not prove them.
