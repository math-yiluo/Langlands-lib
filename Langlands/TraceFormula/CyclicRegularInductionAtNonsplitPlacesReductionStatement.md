# Cyclic automorphic induction at two non-split places from four local statements

The module `Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesReductionStatement`
states, as the proposition
`CyclicRegularInductionAtNonsplitPlacesReductionStatement.{uF, uE, uV, uW}`, that four local
statements of the Library imply
`Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement.{uF, uE, uV, uW}`:
cyclic automorphic induction, from a cyclic extension `E/F` of number fields of prime degree
`l` unramified at the infinite places, of a cuspidal class over `E` with supercuspidal
components at the places `w₀`, `w₁` above two non-split finite places `v₀ ≠ v₁` of `F`, whose
nontrivial conjugates have components at `w₀` different from that of the class. The file
states the implication and does not prove it.

## Statement

```
CyclicRegularInductionAtNonsplitPlacesReductionStatement.{uF, uE, uV, uW} :=
  CyclicInductionFundamentalLemmaStatement.{uF, uE} →
  CyclicInductionSupercuspidalCuspFormMatchingStatement.{uF, uE, uE} →
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{uF, uE, uF, uE} →
  CyclicInductionSupercuspidalEllipticTestStatement.{uF, uE, uE} →
  CyclicRegularInductionAtNonsplitPlacesStatement.{uF, uE, uV, uW}
```

The four premises are the local statements, all in the namespace `Langlands.BaseChange`:

1. `CyclicInductionFundamentalLemmaStatement` (module
   `Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement`): for an unramified cyclic
   extension of finite extensions of `ℚ_p` with `n < p`, a character `κ` with kernel the norm
   group, an `F_v`-basis of `E_w` that is an `O_{F_v}`-basis of `O_{E_w}`, a unit `e₀` of
   `E_w` with `σ₀ e₀ = (−1)^{r(d−1)} e₀` (`r` the rank over `E_w`), and the Haar measures
   giving `GL_n(O_{F_v})` and `GL_r(O_{E_w})` volume one, every spherical function on
   `GL_n(F_v)` and its image under a homomorphism of spherical Hecke algebras with
   `IsUnramifiedInductionHeckeHom` have matching `κ`-orbital integrals for the transfer factor
   defined by that basis, `κ`, `σ₀` and `e₀` (Waldspurger; Henniart–Herb 7.8, printed
   pp. 169–171). The integral-basis condition is not a normalization that can be dropped.
   The transfer factor does not depend on the basis, but the embedding does: if `B` takes
   the coordinates of a new `F_v`-basis of `E_w` to the old ones, the new embedding sends
   `γ` to `x⁻¹ γ x` with `x = diag(B, …, B)`, one block for each of the `r` coordinates of
   `E_w^r`, so `det x = (det B)^r`. Conjugating the embedding by `x` multiplies the
   `κ`-orbital integral of a fixed function on `GL_n(F_v)` by `κ(det x)⁻¹`, for the
   transported measures on the centralizers (Henniart–Herb 3.6 Remark 2, printed p. 141).
   Henniart–Herb 7.8, printed p. 170, accordingly keep the fundamental lemma for a
   conjugated embedding only when `κ` is trivial on the determinant of the conjugator. The
   factor `κ(det B)^r` is `1` when `d` divides `r`, but not in general: for a quadratic
   extension, `r = 1`, and `B` scaling one basis vector by a uniformizer, it is `−1`. It
   then reverses the sign of a nonzero spherical orbital integral: for a unit `a` of `E_w`
   whose reduction generates the residue extension, `O_{F_v}[a] = O_{E_w}`, so the lattices
   stable under `a` are the fractional ideals of `O_{E_w}`. They form one orbit of `E_w^×`,
   so the elements `g` with `g⁻¹ a g ∈ GL_2(O_{F_v})` form `E_w^× GL_2(O_{F_v})`, on which
   `κ ∘ det` is `1`, and the `κ`-orbital integral of the unit of the spherical Hecke algebra
   at `a` is the positive volume of this set modulo `E_w^×`. The fixed spherical functions
   then no longer match.
2. `CyclicInductionSupercuspidalCuspFormMatchingStatement` (module
   `Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingStatement`): for an
   irreducible supercuspidal representation of `GL_m(E_w)` isomorphic to none of its nontrivial
   conjugates, matching cusp forms on which it and its conjugates have one common nonzero
   trace.
3. `CyclicInductionGenericUnitaryNonvanishingLiftStatement` (module
   `Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftStatement`): an admissible
   unitarizable generic representation of `GL_m(E_w)` has a `κ`-lift to `GL_{md}(F_v)` and, for
   every Haar measure, a function supported in the regular semisimple set with nonzero twisted
   trace against the lift (Henniart–Herb, Theorem 5.6 with 4.5 (b), printed pp. 149–153;
   Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, 2.9 and 4.10).
4. `CyclicInductionSupercuspidalEllipticTestStatement` (module
   `Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTestStatement`): for an irreducible
   supercuspidal representation of `GL_m(E_w)`, matching functions supported in the regular
   elliptic elements with strongly regular images in the projective groups
   (`IsProjectivelyStronglyRegular`), on which it and its conjugates have one common nonzero
   trace.

**Universes.** In the conclusion `F : Type uF` and `E : Type uE`. The completions
`FiniteCompletion F v` and `FiniteCompletion E w` (module `Langlands.Global.Adelic`) lie in
`Type uF` and `Type uE`, and so do their realizations as `p`-adic fields used by the
fundamental lemma (`PadicField.{uF}` and `PadicField.{uE}`). The local components of a
cuspidal class over `E` are subrepresentations of spaces of automorphic forms
(`LocalRealization`, module `Langlands.Automorphic.LocalRealization`), in `Type uE`. So the
local field universes of premises 1 to 4 are `uF` for the base and `uE` for the extension, and
the representation universe of premises 2 to 4 is `uE`. The space of the lift in premise 3 lies
in `Type (max uF uV')`, here with `uV' = uF`, so in `Type uF`, the universe of the local
components over `F`. The universes `uV` and `uW` of the conclusion (those of the
presentations of the classes over `F` and over `E`) do not occur in the premises.

## Use

Together with proofs of the four premises at these universes, a proof of the present
implication proves `CyclicRegularInductionAtNonsplitPlacesStatement` and, through the Library
theorem `restrictedCyclicRegularInduction_of_nonsplitPlaces`, its specialization
`RestrictedCyclicRegularInductionStatement` to a CM field and a place and its complex
conjugate.

## Why it is true (sketch)

The implication is the global part of the argument of Henniart–Herb, Theorem 7.7 and 8.10–8.13,
for a given cuspidal class; the paired page of
`Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement`, section Route,
describes it step by step, in the setting of Henniart–Herb 7.1–7.7 with fixed central
characters. In outline, with `n = (m + 1) l`, `G = GL_n` over `F` and `H` the restriction of
scalars of `GL_{m+1}` from `E` to `F`, let `χ` be the restriction to `Z(𝔸_F) = 𝔸_F^×` of the
central character of the given class, and `χ' = χ κ^{n(l−1)/2}` (7.6, printed p. 166).

1. **Test functions.** At `v₀` premise 2 and at `v₁` premise 4 give compactly supported
   matching pairs, with `τ` the component of the given class at `w₀`, respectively `w₁`; the
   conjugates at `w₀` are pairwise non-isomorphic by hypothesis. Fix a global `F`-basis of
   `E`, which defines the rational embedding of `H` in `G` and the transfer factors at every
   place, and the global element `e₀` of Henniart–Herb 7.4. Let `S` be a finite set of
   places of `F` containing the archimedean places, `v₀`, `v₁`, the places ramified in `E` or
   in the class, those of residue characteristic at most `n`, the places where `e₀` is not a
   unit, and the finitely many places where the global basis is not an `O_{F_v}`-basis of the
   maximal order of `E ⊗_F F_v`. Outside `S` the functions are spherical, with Haar measures
   giving the maximal compact subgroups volume one (7.8, printed p. 169).
   - At a non-split place `v ∉ S`, `E_w/F_v` is an unramified field extension of degree `l`,
     the global basis is an `O_{F_v}`-basis of `O_{E_w}` and `e₀` is a unit, so premise 1
     applies with that basis and `e₀`: it matches every spherical `φ_v` with its image under
     the homomorphism of the Library statement `UnramifiedInductionHeckeHomStatement`, which
     sends the unit to the unit (Henniart–Herb 7.8, printed pp. 169–170).
   - At a place `v` that splits in `E`, including every archimedean place since `E/F` is
     unramified at infinity, `κ_v` is trivial and `H_v = GL_{m+1}(F_v)^l` is a Levi subgroup
     of `G_v`. The normalized constant term along a parabolic subgroup with Levi `H_v` of the
     `K_v`-average of `φ_v` is a matching `f_v` (the descent formula, Henniart–Herb 7.7,
     printed p. 169). For `v ∉ S` it is spherical, it sends the characteristic function of
     `K_v` to that of `K_v ∩ H_v`, and it is the Satake homomorphism for the Levi subgroup
     `H_v`, which gives the comparison of unramified components used in the separation of
     step 4 (7.8, printed pp. 170–172; Lemma 8.13, printed p. 179). Premise 1, which concerns
     field extensions `E_w/F_v` of degree `l`, is not used at split places.
   - At the non-split finite places in `S` other than `v₀`, `v₁`, the component is generic
     and unitary (the class is cuspidal with unitary central character); premise 3 gives a
     `κ`-lift with a regularly supported function `φ_v` of nonzero twisted trace, and
     Theorem 3.8 (i) of Henniart–Herb (the Library theorem `cyclicInductionRegularTransfer`)
     a matching `f_v`, whose trace on the component is a nonzero multiple of that twisted
     trace by the definition of a `κ`-lift.
2. **Passage to fixed central characters.** Each compactly supported `φ_v` on `G_v` and `f_v`
   on `H_v` is replaced by its average
   `φ_v^{χ'}(x) = ∫_{Z(F_v)} χ'_v(z) φ_v(z x) dz`, respectively `f_v^{χ}` with `χ_v`
   (Henniart–Herb 7.6, printed pp. 166–167). The averages lie in `C_c^∞(G_v, χ'_v)` and
   `C_c^∞(H_v, χ_v)`, they match when `φ_v` and `f_v` match (7.6), and on a representation on
   which `Z(F_v)` acts by `χ'_v` (respectively `χ_v`) the substitution `x ↦ z x` shows that the
   operator, hence the trace and the twisted trace, is unchanged. At `v₀` the averages of the
   cusp forms of premise 2 are cusp forms compactly supported modulo the centre with a central
   character, hence finite linear combinations of matrix coefficients of supercuspidal
   representations (Harish-Chandra): this is condition (iv) of Lemmas 7.2 and 7.3 (printed
   pp. 162–163). At `v₁` the functions `φ_{v₁}`, `f_{v₁}` of premise 4 vanish outside the
   permitted loci: the regular elliptic elements of `G_{v₁}` with strongly regular image in
   `PGL_n(F_{v₁})`, respectively of `H_{v₁}` with strongly regular image in
   `PGL_{m+1}(E_{w₁})` (and with image of the same kind in `G_{v₁}`). These loci are invariant
   under conjugation and under multiplication by the central scalars `Z(F_{v₁}) = F_{v₁}^×`,
   because regular ellipticity and `IsProjectivelyStronglyRegular` are. The compact supports
   themselves are not invariant under scalars (the valuation of the determinant is unbounded
   on an orbit of `F_{v₁}^×` and bounded on a compact set). Being locally constant, the
   functions have open and closed supports equal to the sets where they do not vanish. The
   average `φ_{v₁}^{χ'}` vanishes outside `Z(F_{v₁}) · supp φ_{v₁}`, the inverse image of the
   image of the compact set `supp φ_{v₁}` in the Hausdorff quotient `Z(F_{v₁}) \ G_{v₁}`;
   that image is compact, hence closed, so this saturated set is closed, and it lies in the
   permitted locus by the invariance. The same holds for `f_{v₁}^{χ}`. So the averages are
   supported in the permitted loci: this is condition (v) of Lemmas 7.3 and 7.2 (printed
   pp. 162–164).
3. **Geometric sides.** Lemmas 7.2 and 7.3 then give the simple trace formulas for `H` and for
   `G` twisted by `κ ∘ det`. Their geometric sides are sums over the regular elliptic classes
   modulo translation by `Z(F) = F^×`, the class of `γ` weighted by `c_γ` (on `H`) or `c'_γ`
   (on `G`), the inverse of the number of `z ∈ F^×` with `z γ` conjugate to `γ` in `H(E)`,
   respectively in `G(F)` (Henniart–Lemaire, *Formules de caractères*, 4.3–4.4, printed
   pp. 71–73). A term is a product of local orbital integrals; if it is nonzero, the orbital
   integral at `v₁` is nonzero, so some conjugate of `γ` in `G_{v₁}` (respectively `H_{v₁}`)
   lies in the support of the averaged function at `v₁`. That support lies in the permitted
   locus of step 2, which is invariant under conjugation, so `γ` itself is regular elliptic
   with strongly regular projective image at `v₁`; for `γ ∈ H(E)` this includes its image in
   `G(F_{v₁})`. For a nonzero term of `G`, `γ` is regular elliptic in `G(F)`, so its
   centralizer is `L^×` for the field `L = F[γ]` of degree `n`, and the twisted term vanishes
   unless `κ ∘ det` is trivial on `𝔸_L^×`, that is, unless `N_L(𝔸_L^×) ⊆ ker κ = F^× N_E(𝔸_E^×)`;
   by class field theory this forces `L ⊇ E`, so `γ` is conjugate in `G(F)` to an element of
   `H(E)` (Henniart–Herb, proof of Lemma 7.3, printed p. 165). So every contributing class has
   a representative `γ ∈ H(E)` whose image in `G(F_{v₁})` is regular elliptic with strongly
   regular image in `PGL_n(F_{v₁})`. If `g γ g⁻¹ = z γ` with `g ∈ G(F)` and `z ∈ F^×`, then
   `z = 1` by `IsProjectivelyStronglyRegular` at `v₁`, applied over an algebraic closure of
   `F_{v₁}`; since conjugacy in `H(E)` implies conjugacy in `G(F)`, this gives
   `c_γ = c'_γ = 1` (4.4, printed p. 73). The count modulo `F^×` is then the count of
   Henniart–Herb. Since `γ ∈ H(E)` is regular elliptic in `G(F_{v₁})`, `F[γ]` is a field of
   degree `n` containing the scalars `E` of `H`, and every element of `H(E)`
   conjugate in `G(F)` to some `z γ`, `z ∈ F^×`, is conjugate in `H(E)` to some `z σ^i γ`. If
   `σ^i γ` is conjugate in `H(E)` to `z σ^j γ` with `z ∈ F^×`, then `γ` is conjugate in `G(F)`
   to `z γ`, so `z = 1`, and then `i = j`, because the characteristic polynomials over `E` of
   the `σ^i γ` are the `l` pairwise distinct conjugate factors of the characteristic polynomial
   of `γ` over `F`, which is separable. So each contributing class of `G(F)` modulo `F^×` meets
   `H(E)` in exactly `l` classes modulo `F^×`, permuted by `Gal(E/F)`. The centralizers of `γ`
   in `G` and `H` are one torus, so the volumes agree, and the product formula for the
   transfer factors (Henniart–Herb, Lemma 7.4, printed pp. 165–166) with the matching at every
   place identifies the geometric sides: `Σ_ρ tr ρ(f) = l · Σ_π tr(π(φ) A_π)` (7.7, printed
   pp. 167–168; Henniart–Lemaire 4.6, printed p. 74). Here `ρ` runs over the cuspidal
   representations of `H(𝔸_E)` with central character `χ` on `Z(𝔸_F)`, and `π` over those of
   `G(𝔸_F)` with central character `χ'` and `π ⊗ κ ≅ π`.
4. **Separation.** Varying the spherical functions separates both spectral sides by Hecke
   characters outside a finite set. On the side of `H`, the cuspidal representations with the
   Hecke character of the given class are its conjugates (Henniart–Herb, Lemmas 8.11 and 8.13,
   printed pp. 177–179, through the poles of Rankin–Selberg `L`-functions); each contributes
   the same nonzero product of local traces, by the common traces of premises 2 and 4 (which
   the averaging does not change), the Galois invariance of the orbital integrals at the places
   of premise 3, and the choice of test functions at the other places. So the side of `G` is
   nonzero for that Hecke character, and a cuspidal class over `F` with the induced Hecke
   eigenvalues at almost all places exists: it is weakly induced from the given class.

The projective conditions of premise 4 serve only the setting with fixed central characters. A
proof through the Library's simple trace formulas, which have no central character and use the
quotient by the positive split centre, counts classes in `G(F)` and `H(E)` themselves and uses
premises 2 and 4 without averaging.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192, file
  `/home/taskhub/central-library/Henniart-Herb--Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)--1995.pdf`
  (printed page = PDF page + 130). Theorem 3.8, printed p. 142; 4.5, printed p. 149;
  Theorem 5.6, printed p. 153; 7.1–7.8, printed pp. 161–172, in particular 7.2 (iv)–(v) and
  7.3 (iv)–(v), printed pp. 162–164, and 7.6, printed pp. 166–167; 8.10–8.13, printed
  pp. 177–179.
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
  angew. Math. 645 (2010), 41–84, DOI 10.1515/CRELLE.2010.059, file
  `/home/taskhub/central-library/Henniart-Lemaire--Formules de caracteres pour l'induction automorphe--2010.pdf`
  (printed page = PDF page + 40). 2.9, printed pp. 52–53, and 4.10, printed p. 77 (premise 3);
  4.3–4.4, printed pp. 71–73 (the simple trace formulas modulo the centre and the factors
  `c_γ`, `c'_γ`); 4.6 with its Remark, printed p. 74 (the comparison).
- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Annals of Mathematics Studies 120, Princeton, 1989, Theorem III.6.2, printed
  p. 215, and Lemma III.6.4, printed p. 217.

## Derived content

The implication is formulated for this Library: the sources prove the global statement from
the local results without stating it as an implication between them. The four premises are the
local statements of the Library that the comparison uses and whose proofs are not in this
file; the global argument of the sketch is what a proof of the implication must supply.

## Dependencies

`Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement` (the conclusion), and
the modules of the four premises listed above.
