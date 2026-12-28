# The group-theoretic core of the class of a transporter

The calculation follows J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
Jussieu 3 (2004), IV.1 p. 509 and IV.2 pp. 513–514. There a transporter `x` of an adelic
prenorm gives a cocycle of `Gal(F̄/F)` in the complex of tori `Ssc → Tsc → V`, and the
class of that cocycle in adelic-class hypercohomology does not depend on the choices.

This module isolates the group theory of that computation. Each group of geometric
adelic points becomes an abstract group, and each geometric fact
the computation uses becomes a field of the structure `Frame`. The module
`Langlands.Stabilization.TwistedElliptic.ObstructionClass` states the concrete
definitions, and this module copies their shapes.

## The frame

For a group `Γ` equipped with a topology, `TransporterAlgebra.Frame Γ` records
the following data and properties.

- groups `H` (the enlarged group), `CI`, `CG` (the two simply connected covers), `G0`
  (geometric points of the quasi-split group), `CG0` (geometric points of `CG`), and
  commutative groups `S`, `T`, `Ssc`, `Tsc`, `V` (the tori).
- actions of `Γ` by monoid endomorphisms on all of them except `S`, and homomorphisms
  `ι : CI → H`, `π : CG → H`, `lift : CI → CG`, `sS : Ssc → CI`, `tT : Tsc → CG`,
  `f : Ssc → Tsc`, `sT : S → T`, `tH : T → H`, `rr : Tsc → T`, `v : T → V`,
  `cP : G0 → H`, `π0 : CG0 → G0`, `dCG : CG0 → CG`. The maps other than `sT`
  are equivariant. The relations are
  `π ∘ lift = ι`, `tT ∘ f = lift ∘ sS`, `tH ∘ rr = π ∘ tT`, `π ∘ dCG = cP ∘ π0`,
  `v ∘ sT = 1`.
- injectivity of `sS`, `tT`, `tH`, and two preimage properties. If `ι g` lies in the
  torus `tH(T)` then `g ∈ sS(Ssc)`, and if `π g` lies in `tH(T)` then `g ∈ tT(Tsc)`.
- subgroups `ZG` (central geometric points), `ZJ` (the centre of `J`), `ZS` (elements
  acting trivially in the stable lifted conjugation), `NS`, `ZA` (central elements of
  `H`), `GTsc` and `GV` (geometric points), with the properties of these subgroups that
  the computation uses. Among them, central points and points of `ZJ` have toral images
  whose image in `V` is geometric (`ZG_torus`, `ZJ_torus`), and a point of `CG0` over a
  central point maps to a geometric point of `Tsc` (`ZG_lift`).
- two relations `LS h a b` and `LA h a b`, read "conjugating `a` by a lift of `h` gives
  `b`". The hypotheses include uniqueness of `b`, existence for the respective
  toral `h`, multiplicativity, composition (for `LS` with the outer conjugator in `NS`),
  inner conjugation, neutral elements,
  equivariance, triviality on the tori, the image in `H`, and compatibility of the two
  relations (`LA_stable`, `LA_ZJ`).
- local constancy of `σ ↦ σ(c)` on `CI` and `CG`.
- the inner twisting cochain `u : Γ → G0`, whose defect `u σ · σ(u τ) · u(στ)⁻¹`
  lies in `ZG`.
- a coefficient complex `Dc : CoeffComplex Γ` with equivariant maps
  `pA : Ssc → Dc.A`, `pB : Tsc → Dc.B`, `pC : V → Dc.C` satisfying
  `pB ∘ f = Dc.f ∘ pA` and `pC ∘ v ∘ rr = Dc.g ∘ pB`.
  The maps `pB` and `pC` kill `GTsc` and `GV` respectively.

`Frame.discrepancy x σ = x · cP(u σ) · σ(x)⁻¹`. A factorization `Frame.Fact x` has the
fields of `Enlargement.Factorization`. Its equations are `u σ = π0(U σ) · z σ` with `z σ ∈ ZG`,
`x = π(X) · tH(t)`, and `discrepancy x σ = cP(b σ) · ι(k σ) · tH(sT(s σ))` with
`b σ ∈ ZJ`, the cochains `U`, `z`, `b`, `k`, `s` being locally constant.
`Fact.StableEquation`, `Fact.AmbientEquation`, `Fact.triple` and `Fact.Represents`
are the definitions of `ObstructionClass` with `LS` and `LA` in place of the two
lifted conjugations.

## The main theorem

With `[ContinuousMul Γ]`, `Frame.transporter_class` gives every `x : Φ.H` a class
`c : Φ.Dc.H0` such that every factorization `A` of `x` satisfies

- `A.Represents e ↔ e = c` for every class `e`, and
- every pair of solutions `d` of the stable equation and `w` of the ambient equation is
  locally constant, and `A.triple d w` is a total cocycle (`CoeffComplex.IsCycle`).

When `x` has no factorization the statement holds with `c = 1`.

## The proof

Write `θ σ = β σ · sT(s σ)`, where `tH(β σ) = cP(b σ)` is a toral lift of the `ZJ`
factor (`Fact.β`). Then `discrepancy x σ = ι(k σ) · tH(θ σ)`, and `LS` by `tH(θ σ)` is
`LS` by `tH(sT(s σ))`, because `cP(b σ) ∈ ZS`.

**The stable equation.** The discrepancy satisfies
`disc σ · σ(disc τ) = cP(ξ σ τ) · disc(στ)` with `ξ` the defect of `u`
(`discrepancy_cocycle`). For any `y` with `LS(tH(sT(s σ)))(σ(k τ)) y` and any `g`
with `k σ · y · g = k(στ)`, it gives
`ι g = cP(ξ σ τ)⁻¹ · tH(θ σ · σ(θ τ) · θ(στ)⁻¹)` (`stable_image`). By `ZG_torus` the
right side lies in `tH(T)`, so the stable preimage property gives `g ∈ sS(Ssc)`. This
is the existence of solutions (`stable_exists`). Uniqueness (`stable_unique`) follows
from uniqueness in `LS` and injectivity of `sS`. Local constancy (`stable_lc`) holds
because `d(σ, τ)` is determined by `s σ`, `σ(k τ)`, `k σ` and `k(στ)`, all locally
constant in `(σ, τ)`. The identity `∂d = 1` (`stable_cocycle`) compares the two ways of
writing `k(στυ)` as `k σ` times conjugates of `k τ` and `k υ`. Composing the lifted
conjugations by `s σ` and `σ(s τ)` gives the lifted conjugation by `s(στ)`, up to an
element of `ZS` and the inner conjugation by `sS(d(σ, τ))` (`stable_image_mul`).

**The ambient equation.** `Frame.Ad τ` is the endomorphism `a ↦ b` with
`LA(tH τ) a b`. It is multiplicative, `Ad(τ τ') = Ad τ ∘ Ad τ'`,
`Ad(rr e)` is conjugation by `tT e`, and `Ad` fixes `tT(Tsc)`. Write
`residual σ = tH(ρ σ)` with `ρ σ = θ σ · ζ σ⁻¹`, where `tH(ζ σ) = cP(z σ)`
(`Fact.tH_ρ`). Put `L = X · Ad t (dCG(U σ))` and
`B = lift(k σ) · Ad(ρ σ)(σ X)`. The ambient equation reads
`L = B · tT(w σ)` (`ambient_iff`). To find `w σ`, project the missing factor
`B⁻¹ · L = (lift(k σ) · Ad(ρ σ)(σ X))⁻¹ · (X · Ad t (dCG(U σ)))` to `H`.
By `ambient_pi` its image under `π` is `tH(ρ σ · σ(t) · t⁻¹)`. Thus the ambient
preimage property gives `w σ` with `tT(w σ) = B⁻¹ · L` (`ambient_exists`).
Since `π ∘ tT = tH ∘ rr` and `tH` is injective, every solution satisfies
`rr(w σ) = ρ σ · σ(t) · t⁻¹` (`ambient_rr`). Uniqueness and local constancy
follow as on the stable side (`ambient_unique`, `ambient_lc`).

**The cocycle identities.** Apply `σ` and then `Ad(ρ σ)` to the ambient equation for
`τ`, and compute `X · Ad t (dCG(U σ · σ U τ))` in two ways. The first identity is
`Ad(ρ σ)(lift(σ k τ)) = lift y` by `LA_stable`, `LA_ZJ`, and triviality of `Ad`
for central elements in `ZA`. Then `Ad(ρ σ · σ t)` is conjugation by `tT(w σ)` after `Ad t`, and
`Ad(ρ σ · σ ρ τ)` is conjugation by `tT(f(d(σ, τ)))` after `Ad(ρ(στ))`. The last one
uses `stable_image` and centrality of the `z` factors.

For `c = U(στ)⁻¹ · U σ · σ(U τ)`, `twist_defect` gives `π0(c) ∈ ZG`.
Hence `ZG_lift` gives `dCG(c) = tT(η)` for some `η ∈ GTsc`. The action
`Ad t` fixes `tT(η)`, so the comparison and injectivity of `tT` yield
`σ(w τ) · w σ = f(d(σ, τ)) · w(στ) · η` (`ambient_cocycle`).
Applying `pB` removes `η` by `pB_G`. For the last component,
`σ(t) = ρ σ⁻¹ · rr(w σ) · t`, and `v(ρ σ) ∈ GV` (`third`). Together with
`stable_cocycle`, and since `pB` and `pC` kill the geometric corrections, this gives
`Fact.isCycle`.

**Independence.** Let `A` and `A'` be two factorizations of the same `x` (`compare`).
The differences have the following form.

- `X' = X · tT e` and `t' = t · rr(e)⁻¹` for some `e : Tsc` (ambient preimage).
- `k' σ = k σ · sS(ε σ)`, with `ε` locally constant (stable preimage).
- `U' σ = U σ · c σ`, where `dCG(c σ) = tT(η σ)` with `η σ ∈ GTsc` (`ZG_lift`).

The two solutions are related by `d' = d · ∂(ε)⁻¹` and
`w' σ = w σ · η σ · e · σ(e)⁻¹ · f(ε σ)⁻¹`. In the comparison of the residual factors,
the correction `cP(z σ · z' σ⁻¹)` is central in `H`, and `LA_neutral` removes it. Hence
`A'.triple d' w' = A.triple d w · Dc.boundary (pA ∘ ε⁻¹, pB(e⁻¹))`, and the two classes
agree (`classOf_eq`). With existence and uniqueness of the solutions for each
factorization, this proves `transporter_class`.
