# Tests cuspidal at one place have cuspidal image in the canonical `L²([GL_n])`

Let `E` be a number field, `G = GL_n` over `E` (`GroupScheme.GeneralLinear.groupScheme`) and
`L²([G])` the canonical space `Lp ℂ 2 (canonicalMeasure E G)`.

## Statement

`generalLinear_canonicalIntegratedAction_mem_cuspidal E n hG f hf u hvan hfI φ` concerns a test
function `f` on `G(𝔸_E)` (`IsAdelicTestFunction`) and a finite place `u`. Suppose that for all
`x y : G(𝔸_E)` the function `g ↦ f (x · ι_u(g) · y)` on `GL_n(E_u)` has vanishing constant terms
(`HasVanishingConstantTerms`). Here `ι_u` inserts the local point with matrix `g` at the place `u`
(`ofPlace` after `(localGLEquiv E n (.inr u)).symm`). If `f` is integrable, then
`R(f) φ = canonicalIntegratedAction E G hG f hfI φ` lies in the cuspidal subspace
`canonicalFullAEL2CuspidalSubmodule` for every `φ ∈ L²([G])`.

## Relation to the literature

The theorem is a derived `GL_n` form of the argument of Getz–Hahn, *An Introduction to
Automorphic Representations* (2024), Definition 16.4.1 and Lemma 16.4.2 (printed p. 430); it is
not a literal instance of that lemma.

- *The source.* Definition 16.4.1 calls `f_v ∈ C_c^∞(G(F_v))` supercuspidal if
  `∫_{N(F_v)} f_v(g n h) dn = 0` for the unipotent radical `N` of every proper parabolic subgroup
  of `G_{F_v}` and all `g, h ∈ G(F_v)`. Lemma 16.4.2 takes a product test
  `f(g) = f^v(g^v) f_v(g_v)` with `f^v ∈ C_c^∞(A_G \ G(𝔸_F^v))` and `f_v` supercuspidal, so
  `f ∈ C_c^∞(A_G \ G(𝔸_F))`, and shows that `R(f)` has cuspidal image. Its proof unfolds the
  constant term of `R(f)φ` along each proper rational parabolic and uses the vanishing of
  `∫_{N(𝔸_F)} f(x⁻¹ n⁻¹ g) dn`, which follows from the supercuspidality of `f_v`.
- *The Library version.* Here `f` is a general test function on `G(𝔸_E)`, not necessarily a
  product, and not a function on `A_G \ G(𝔸_E)`. The local condition at `u` is imposed on the
  functions `g ↦ f (x · ι_u(g) · y)` for all adelic `x, y`. For each of them,
  `HasVanishingConstantTerms` asks that the integrals over two-sided translates of the unipotent
  radical of every proper standard block parabolic subgroup of `GL_n(E_u)` vanish. For `GL_n`
  every parabolic subgroup over `E_u` is conjugate to a standard block one. So for a product
  `f = f^u · f_u` with `f^u ≠ 0` and `f_u ∈ C_c^∞(GL_n(E_u))`, this condition amounts to the
  supercuspidality of `f_u`. In place of the factorization, the proof below
  passes from this two-sided local condition to the vanishing of the adelic radical integrals
  `∫_{N(𝔸_E)} f (x z y) dz`, for the unipotent radical `N` of every proper parabolic subgroup
  defined over `E` and all `x, y` (`generalLinearCuspFormLocalVanishing` and
  `generalLinearRadicalIntegralVanishing`). That vanishing is the input of the unfolding argument,
  which `groupSchemeCuspidalImage` carries out.

## Proof

1. *Matrix model.* Let `m = GeneralLinearGroupPoints.adelicHomeomorph E n` be the
   identification of `G(𝔸_E)` with the matrix group `AdelicGL E n`, and `f' = f ∘ m⁻¹`. The
   insertion at `u` in the matrix model, `AdelicGL.ofFinite ∘ FiniteAdelicGL.localInclusion`,
   corresponds under `m` to `ι_u` (`GeneralLinearGroupPoints.adelicHomeomorph_ofPlace`). So `f'`
   satisfies the same vanishing of constant terms at `u`. `f'` is continuous with compact support.
2. *Vanishing of radical integrals.* `generalLinearCuspFormLocalVanishing` turns the local
   condition into the vanishing of the integrals of `f'` over every two-sided translate of each
   upper two-block unipotent subgroup of `GL_n(E_u)`. `generalLinearRadicalIntegralVanishing`
   turns these into the vanishing of `∫ f (x z y)` over the adelic points `z` of the unipotent
   radical of every proper rational parabolic subgroup, for all `x y`, against
   `properParabolicHaarMeasure`.
3. *Cuspidal image in the positive-quotient model.* With the canonical split component,
   `groupSchemeCuspidalImage` shows that the model operator `haarQuotientL2IntegratedAction … f`
   of `f`, viewed as a compactly supported continuous function, takes values in the model
   cuspidal subspace.
4. *Transport.* `splitComponentL2Equiv_integratedAction` shows that `canonicalL2Equiv`
   intertwines the model operator with `R(f)`. `mem_canonicalFullAEL2CuspidalSubmodule_iff`
   identifies the canonical cuspidal subspace with the image of the model cuspidal subspace.
