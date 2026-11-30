# Brylinski–Deligne covers of split groups: source-to-declaration ledger

This note maps the source statements behind the explicit structure theory of
the covering groups of split reductive groups (K₂ of fields and symbols,
Matsumoto's theorem, covers by generators and relations, covers over local
and global fields, the modified root datum and the L-group) to the Lean
declarations of the Library. It describes Library commit
`e85e36c7b9615ffc5c2bbf2c69bb6db093b34fd3`: every declaration and module
named below was read at that commit. A row says what a declaration states
and under which hypotheses; it is not a Lean result. The symbols and K₂ are
shared with the development of the Kazhdan–Patterson covers in
`Langlands/Covering/KazhdanPatterson/`; rows that rest on a declaration of
that directory say so.

The sheaf-theoretic theory of Brylinski and Deligne (K₂ as a Zariski sheaf,
the classification theorem as an equivalence of categories, descent, groups
that are not split, integral models) and the representation theory of the
covers are not part of the development mapped here, and no row assumes them.

## Status codes

- **D** — a definition or construction in the Library, with the lemmas of its
  module. The evidence is the module path.
- **P** — a theorem in the Library proves the source assertion in the form
  described in the row.
- **S** — the Library contains the assertion as a `Prop`-valued definition
  (a statement); the commit read contains no theorem of that type.
- **G** — no declaration of the source assertion was found at the commit read.

A row marked "D, P" names a construction together with theorems about it. A
row with several assertions whose statuses differ gives the status of each,
and its declaration column says which declaration belongs to which assertion.

Module paths are relative to `Langlands/`. Namespaces: `Langlands.KTheory` for
`KTheory/`, `Langlands.Covering.BrylinskiDeligne` for
`Covering/BrylinskiDeligne/`, `Langlands.Covering.Dual` for `Covering/Dual/`,
`Langlands.GroupTheory` for `GroupTheory/`; other namespaces are shown.

## Sources

Each source is cited by its id in the literature register, followed by the
SHA-256 of the retained file that was read.

- `milnor-1971-introduction-algebraic-k-theory`,
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`:
  J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971).
- `bass-tate-1973-milnor-ring-global-field`,
  `e1ac8c15b1d5c1ef9d1512e7aec48720aa1ce97880e5b55e002d9617b361654f`:
  H. Bass and J. Tate, *The Milnor ring of a global field*, in Algebraic
  K-Theory II, Lecture Notes in Mathematics 342 (1973), pp. 349–446. The pages
  cited are those of the volume, printed at the foot of each page; the
  typescript's own numbers are at the head.
- `moore-1968-group-extensions`,
  `dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`:
  C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publ.
  Math. IHÉS 35 (1968), pp. 5–70. The pages cited are those printed at the foot
  of each page.
- `serre-1979-local-fields`,
  `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`:
  J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67 (1979).
- `steinberg-2016-lectures-chevalley-groups`,
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`:
  R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66,
  AMS (2016).
- `matsumoto-1969-sous-groupes-arithmetiques`,
  `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`:
  H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
  déployés*, Ann. Sci. ENS (4) 2 (1969), pp. 1–62.
- `tits-1966-normalisateurs-de-tores-i`,
  `8b05f6f9017c869388181f16c5598f2094d511ea9e46173c2a7b6f68fa6de96f`:
  J. Tits, *Normalisateurs de tores I. Groupes de Coxeter étendus*, J. Algebra
  4 (1966), pp. 96–116.
- `brylinski-deligne-2001-central-extensions`,
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`:
  J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  K₂*, Publ. Math. IHÉS 94 (2001), pp. 5–85.
- `gan-gao-2018-langlands-weissman-program`,
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`:
  W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), pp. 187–275. The retained file is the
  whole volume; a printed page is eighteen less than its page in the file.
- `weissman-2014-split-metaplectic-groups`,
  `52b8015c678377f6f0d2e9d9995558ba8a77a8fc870bce5c252c0decb1db78b3`:
  M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine
  angew. Math. 696 (2014), pp. 89–141.
- `weissman-2009-metaplectic-tori-local-fields`,
  `37727a6bf1a445086c893ae34a7d43de5fbfca498057dc2add9a8b5e8e145a38`:
  M. H. Weissman, *Metaplectic tori over local fields*, Pacific J. Math. 241
  (2009), pp. 169–200.
- `weissman-2016-covers-of-tori`,
  `b59ef51c49f55543eaaa9f77163e602d21b717c5388a1f0bf1a24dd485bc349b`:
  M. H. Weissman, *Covers of tori over local and global fields*, Amer. J.
  Math. 138 (2016), pp. 1533–1573.
- `kazhdan-patterson-1984-metaplectic-forms`,
  `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`:
  D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
  (1984), pp. 35–142. The pages cited are those of the article, printed in the
  running head.

Page numbers are printed pages.

## A. K₂ of fields and symbols

| # | Source assertion | Lean declaration | Status |
|---|---|---|---|
| A1 | Steinberg symbols on a field with values in a commutative group: bimultiplicative maps `c` with `c(x, 1 − x) = 1` (Milnor §11, p. 94) | `SteinbergSymbol F A`, with `map_mul_left`, `map_mul_right`, `steinberg`; `KTheory/MilnorK2` | D |
| A2 | K₂ of a field by generators `{a, b}` and the relations of bilinearity and Steinberg (Milnor Theorem 11.1, p. 93, taken as the definition) | `MilnorK2 F` (quotient of the tensor square of `Fˣ`), `MilnorK2.symbol`; `KTheory/MilnorK2` | D |
| A3 | A Steinberg symbol induces a homomorphism out of K₂ (Milnor Corollary 11.3, p. 94, existence) | `MilnorK2.lift`, `MilnorK2.lift_symbol`; `KTheory/MilnorK2` | D, P |
| A4 | Uniqueness in Corollary 11.3: a homomorphism out of K₂ is determined by its values on the symbols | `MilnorK2.hom_ext` (namespace `Langlands.KTheory.MilnorK2`; module `Covering/KazhdanPatterson/RealSpinArithmeticComparison`), for every field and commutative coefficient group; with `MilnorK2.lift_symbol` it gives the uniqueness of the homomorphism of A3. Clauses 4–6 of `MilnorK2LawsStatement` (`KTheory/MilnorK2LawsStatement`) state the same extensionality, that a homomorphism agreeing with a Steinberg symbol `s` on the symbols is `MilnorK2.lift s`, and the existence and uniqueness of that homomorphism, for every field and commutative coefficient group in independent universes; the commit read contains no theorem of that statement | P |
| A4′ | `c(a, −a) = 1` and `c(a, b) c(b, a) = 1` for every Steinberg symbol, in particular `{a, −a} = 1` and `{a, b}{b, a} = 1` (Milnor pp. 94–95) | Clauses 1–3 of `MilnorK2LawsStatement`: for every field `F`, commutative group `A`, Steinberg symbol `s : SteinbergSymbol F A` and units `a`, `b`, `s a (-a) = 1`, `s a b * s b a = 1` and `s b a = (s a b)⁻¹`; `KTheory/MilnorK2LawsStatement`. No theorem of `Langlands/` proves them; `Covering/KazhdanPatterson/HilbertPushoutCovers` takes the skew symmetry of its symbol as a hypothesis | S |
| A5 | Functoriality of K₂ in the field | For fields `F`, `G` and a ring homomorphism `f : F →+* G`: `MilnorK2.map f` with `MilnorK2.map_symbol` (`{a, b} ↦ {f a, f b}`), and `SteinbergSymbol.comap f` (restriction of a Steinberg symbol of `G` with values in a commutative group); `KTheory/MilnorK2Map`. The identity and composition laws are clauses 7–8 of `MilnorK2LawsStatement`: `MilnorK2.map (RingHom.id F)` is the identity, and `MilnorK2.map (g.comp f) = (MilnorK2.map g).comp (MilnorK2.map f)` for fields in three independent universes | D; S for the identity and composition laws |
| A6 | The tame symbol of a discrete valuation, `(−1)^{v(a)v(b)} a^{v(b)} / b^{v(a)}` in the residue field (Milnor Lemma 11.5, p. 98; Bass–Tate Ch. I §4, Proposition (4.5)(e), pp. 370–371). In both sources a discrete valuation is a homomorphism `v` from `Fˣ` onto ℤ with `v(x + y) ≥ min(v(x), v(y))` (Milnor p. 98; Bass–Tate (4.2), p. 367, an epimorphism `v : Fˣ → ℤ`) | `valuationOrder v` (the order `a ↦ −log v(a)`) and `tameSymbol v`, with values in the units of the residue field of `v.valuationSubring`, for every field `F` and every `v : Valuation F ℤᵐ⁰`, with no surjectivity hypothesis; `KTheory/TameSymbol`. When the orders of the units of `F` form `dℤ` with `d ≥ 1`, `tameSymbol v` is the `d`-th power of the source's tame symbol of the normalized valuation `valuationOrder v / d`, so the two agree for `d = 1`; for the trivial valuation (`d = 0`, for example on ℚ) it is identically one, and the valuation ring is `F` with maximal ideal zero, so the residue field is canonically `F` and its units `Fˣ` | D |
| A7 | The tame symbol is a Steinberg symbol, and so induces a homomorphism K₂(F) → κˣ sending `{a, b}` to the tame symbol of `a` and `b` (Milnor Lemma 11.5, p. 98, for a discrete valuation onto ℤ as in row A6) | For every field `F` and every `v : Valuation F ℤᵐ⁰`, with no surjectivity hypothesis: `tameSteinbergSymbol v : SteinbergSymbol F (IsLocalRing.ResidueField v.valuationSubring)ˣ`, with values `tameSymbol v`; `MilnorK2.tameResidue v : MilnorK2 F →* (IsLocalRing.ResidueField v.valuationSubring)ˣ`, the homomorphism it induces; `MilnorK2.tameResidue_symbol` (`{a, b} ↦ tameSymbol v a b`); and `MilnorK2.tameResidue_symbol_unitGroup_uniformizer` (`{u, π} ↦ ū` for a unit `u` of the valuation ring and `π` with `valuationOrder v π = 1`); `KTheory/TameResidue` | P |
| A7′ | For a discrete valuation, an epimorphism `v : Fˣ → ℤ` (Bass–Tate Ch. I (4.2), p. 367), the residue `∂ᵥ : K_*F → K_*k(v)` is an epimorphism of graded abelian groups of degree −1 ((4.5)(a), p. 370), which from degree two to degree one is the tame symbol by the second diagram of (4.5)(e), p. 371; Milnor p. 98 states that the tame symbol gives a homomorphism of K₂F onto κˣ | none: no graded Milnor K-theory and no residue map in other degrees is declared, and no declaration states that `MilnorK2.tameResidue v` is surjective when the orders of the units are all of ℤ | G |
| A8 | Tame symbols at the places of a function field, in the residue fields of the places, with finite support (Milnor Lemma 11.5, p. 98, and Bass–Tate Ch. I §4, (4.2)–(4.5), pp. 367–371, treat one discrete valuation; Bass–Tate Ch. II §1, pp. 393–394, put the residues at the finite places of a global field together into one homomorphism to the direct sum of the Milnor rings of the residue fields, which is the finiteness for a function field over a finite field) | `curvePlaceTameSymbol v a b` for a place `v : AlgebraicCurve.Place k F` of a field `F` with a `k`-algebra structure; `curvePlaceTameSymbol_support_finite` under `[PerfectField k]`, `[Algebra (RatFunc k) F]`, `[IsScalarTower k (RatFunc k) F]` and `[FunctionField k F]`, so for a perfect constant field, finite or not; `KTheory/CurvePlaceTameSymbol` | D, P |
| A9 | The Hilbert norm-residue symbol `(a, b)ₙ` of a nonarchimedean local field containing μₙ: the Artin automorphism of `a` acting on an n-th root of `b` (Milnor Remark 15.10, p. 152) | `hilbertNormResidue`, `algebraMap_hilbertNormResidue`; `KTheory/HilbertNormResidue`, with `KTheory/KummerCharacter` | D |
| A10 | `(a, b)ₙ` is bimultiplicative; it is trivial exactly when `a` is a norm from the radical field of `b` | `hilbertNormResiduePairing`, `hilbertNormResidue_eq_one_iff_mem_normSubgroup`; `KTheory/HilbertNormResiduePairing` | P |
| A11 | `(a, b)ₙ = 1` when `a + b = 1` (Milnor Remark 15.10) | `HilbertNormResidueSteinbergStatement` (`KTheory/HilbertNormResidueSteinbergStatement`), proved by `hilbertNormResidue_steinberg` (`KTheory/HilbertNormResidueSteinbergProof`) | P |
| A12 | The symbol of order two is the quadratic Hilbert symbol of the norm test, for `2 ≠ 0` | `HilbertNormResidueQuadraticStatement` (`KTheory/HilbertNormResidueQuadraticStatement`), proved by `hilbertNormResidue_quadratic` (`KTheory/HilbertNormResidueQuadraticProof`) | P |
| A13 | Moore §3, p. 170, uses that the values of the norm residue symbol generate the group of roots of unity of the field, to identify `S₀(A)` with `Hom(E_k, A)`. The assertion declared is stronger and is not in Moore: for every unit `π` of normalized order one, `a ↦ (a, π)ₙ` alone is onto μₙ(F). The page of the module derives it: `Xⁿ − π` is Eisenstein, so its radical extension has degree `n` and its Kummer character is onto μₙ(F), and the symbol is the composite of that character with the surjective Artin map of the finite extension (Milnor Remark 15.10, p. 152, for the reciprocity isomorphism and the description of the symbol on a root of the second entry) | `HilbertNormResidueSurjectivityStatement`: for a nonarchimedean local field, `n > 0`, a primitive n-th root of unity in `F` and every `π : Fˣ` with `normalizedUnitOrder F (.ofMul π) = 1`, the map `a ↦ hilbertNormResidue a π` is surjective; `KTheory/HilbertNormResidueSurjectivityStatement`, proved by `hilbertNormResidueSurjectivity` (`KTheory/HilbertNormResidueSurjectivityProof`) | P |
| A14 | Norm compatibility `(a, b)_{K'} = (N a, b)_K` for a finite separable extension (Serre, Ch. XIV §2, Exercise 4, p. 209, entries exchanged) | `HilbertNormResidueNormStatement` (`KTheory/HilbertNormResidueNormStatement`), proved by `hilbertNormResidueNorm` (`KTheory/HilbertNormResidueNormProof`) | P |
| A15 | A bimultiplicative pairing with values in μₙ(F) descends to `Fˣ/Fˣⁿ` | `pairingOnUnitPowerQuotient`, `eq_pairingOnUnitPowerQuotient`; `KTheory/HilbertPowerQuotient` | P |
| A16 | Reduction of μₙ(F) to the residue field and the power map `u ↦ u^{(q−1)/n}` used in the tame formula, for `n` prime to the residue characteristic. Serre Ch. XIV §3, p. 210: Lemma 1 (reduction maps the n-th roots of unity of the field isomorphically onto those of the residue field) and the Example after Lemma 2 (for a finite field of `q` elements, containing the n-th roots of unity means `n ∣ q − 1`, and the map of Lemma 2 is `x ↦ x^{(q−1)/n}`). Proposition 8 and its Corollary (pp. 210–211) apply them to compute the Hilbert norm-residue symbol `(a, b)_v` from the reduction of the tame quotient; that computation is row A17 | For a nonarchimedean local field `F` with residue field `𝓀[F]` of `q` elements, `n > 0` (`NeZero n`), a primitive n-th root of unity in `F` (`(primitiveRoots n F).Nonempty`) and `(n : 𝓀[F]) ≠ 0`, that is, `n` prime to the residue characteristic: `rootDegree_dvd_residueCard_sub_one` (`n ∣ q − 1`), `rootsOfUnityResidueEquiv` (reduction is an isomorphism `μₙ(F) ≃ μₙ(𝓀[F])`) and `tameResiduePower` (the homomorphism `𝓀[F]ˣ → μₙ(F)`, `u ↦ u^{(q−1)/n}` followed by the inverse of the reduction). All three take these four hypotheses; `KTheory/HilbertTameResidue` | D, P |
| A17 | The tame formula for the Hilbert symbol when the residue characteristic does not divide `n` (Serre Ch. XIV §3, Proposition 8 and its Corollary, pp. 210–211): with `α = v(a)`, `β = v(b)` and `c = (−1)^{αβ} a^β / b^α`, a unit whose reduction `c̄` is the tame symbol of A6, `(a, b)_v = Pₙ(c̄)`, which is `c̄^{(q−1)/n}` for a residue field of `q` elements, read in μₙ(F) through Lemma 1. In Serre's proof (p. 211) the symbol `(u, π)_v` is computed by letting `(π, K′/K)`, the Frobenius, act on an n-th root of `u`: the second entry acts on a root of the first. `hilbertNormResidue a b` (A9) lets the arithmetic Artin symbol of `a` act on an n-th root of `b`, so the entries are exchanged: written for `hilbertNormResidue a b`, the formula is `Pₙ` of the reduction of `(−1)^{αβ} b^α / a^β`, the inverse of the tame symbol of `(a, b)`. Also continuity (Moore §3, p. 169, property (5)′ of the norm residue symbol: continuous from `k* × k*` to the roots of unity) and nondegeneracy on `Fˣ/Fˣⁿ` (Serre Ch. XIV §2, Proposition 7 vi), p. 208: if `(a, b)_v = 1` for all `b` then `a ∈ K*ⁿ`; with v) the same holds in the second entry) | Two statements, for a nonarchimedean local field `F` (`IsNonarchimedeanLocalField F`), `n` with `NeZero n` and a primitive n-th root of unity `hζ`. `HilbertNormResidueTameStatement`, under the further hypothesis `hn : (n : 𝓀[F]) ≠ 0`: for all units `a`, `b`, `hilbertNormResidue hζ a b` is `tameResiduePower hn hζ` (row A16) applied to the inverse of `tameSymbol (discreteLocalValuation F) a b`, the tame symbol of A6 for the normalized valuation (surjective onto `ℤᵐ⁰`, so the source's tame symbol), carried to `𝓀[F]ˣ` by `discreteResidueEquiv F`; this is the formula with entries exchanged described in the first column; `KTheory/HilbertNormResidueTameStatement`. `HilbertNormResidueLocalLawsStatement`, with no tameness hypothesis: `hilbertNormResiduePairing hζ` is jointly continuous on `Fˣ × Fˣ` (Mathlib's topology on units; the subspace topology of `Fˣ` on `rootsOfUnity n F`), and the induced pairing `pairingOnUnitPowerQuotient n s` on `Fˣ/Fˣⁿ` (row A15) and its flip are injective, that is, both kernels are trivial; surjectivity onto the character group is not asserted; `KTheory/HilbertNormResidueLocalLawsStatement`. The commit read contains no theorem of either | S |
| A18 | The real and complex Hilbert symbols (Moore §3), and their laws: the Steinberg relation and continuity, properties (4)′ and (5)′ of the norm residue symbol (Moore §3, p. 169), and nondegeneracy on units modulo `n`-th powers, which Moore does not state; the proof of Theorem 3.2 (p. 172) uses that every element of `ℂ*` is a square and that the square class of an element of `ℝ*` is its sign | `realQuadraticHilbertSymbol`, `realHilbertSymbol`, `complexHilbertSymbol`; `KTheory/ArchimedeanHilbertSymbol`. The laws: `ArchimedeanHilbertSymbolLawsStatement`, for `n = 1` or `n = 2` the real pairing `realHilbertSymbol n` and for every `n` with `NeZero n` the complex pairing `complexHilbertSymbol n`: value `1` on pairs of units with sum `1`, joint continuity on pairs of units, and injectivity of the induced pairing `pairingOnUnitPowerQuotient n s` and of its flip; `KTheory/ArchimedeanHilbertSymbolStatement`. The commit read contains no theorem of it | D; S for the laws |
| A19 | Local Hilbert symbols at all places of a number field containing μₙ, with values in μₙ(K) | `finiteHilbertSymbol`, `infiniteHilbertSymbol`; `KTheory/NumberFieldHilbertSymbol` | D |
| A20 | The completions of a function field over a finite field at its places are nonarchimedean local fields | instance `curvePlaceCompletion_isNonarchimedeanLocalField`, under `[Finite k]`, `[Algebra (RatFunc k) F]`, `[IsScalarTower k (RatFunc k) F]` and `[FunctionField k F]` (for an infinite constant field the completions are not locally compact); `Global/CurvePlaceCompletionLocalField` | P |
| A20′ | Local Hilbert symbols at the places of a global function field containing μₙ, with values in μₙ of the global field: Moore §7, p. 186, takes the norm residue symbols of all places of a global field with values in the roots of unity of the global field before stating the product formula (row A21) | For fields `k`, `F : Type u` with `[Algebra k F]`, `n` with `NeZero n`, a primitive n-th root of unity `hζ` in `F` and a place `v : AlgebraicCurve.Place k F`: `curvePlaceRootsOfUnityEquiv hζ v`, the isomorphism `μₙ(F) ≃ μₙ(F_v)` induced by the completion embedding, and `curvePlaceResidueField_natCast_ne_zero` (`n` is not zero in the residue field of `v`). Under `[Finite k]`, `[Algebra (RatFunc k) F]`, `[IsScalarTower k (RatFunc k) F]` and `[FunctionField k F]`: `curvePlaceHilbertSymbol hζ v a b`, the symbol `hilbertNormResidue` (A9) of the images of `a`, `b` in the completion (a local field by A20), carried back to `rootsOfUnity n F`; `algebraMap_curvePlaceHilbertSymbol` and `curvePlaceHilbertSymbol_eq_iff` characterize it by its image in the completion; `KTheory/CurvePlaceHilbertSymbol` | D |
| A21 | The product formula `∏ᵥ (a, b)_{n,v} = 1` for `a, b ∈ kˣ`, over a global field `k` whose group μₙ(k) has `n` elements. Moore §7, p. 186, in the paragraph before Theorem 7.2, states it at the order `m` (Moore's `n`) of the group `E` of roots of unity of `k`: for a noncomplex place `v`, with `n(v)` the (finite) order of the group `E_v` of roots of unity of `k_v` (the norm residue symbol `(x, y)_v` is that for `n(v)`-th roots of unity), `m(v) = n(v)/m` and `b_v(x, y) = (x, y)_v^{m(v)} ∈ E`; at a complex place `b_v = 1` (the parenthesis in Theorem 7.2, same page); the reciprocity formula is `∏ᵥ b_v(x, y) = 1` for `x, y ∈ kˣ` (a corollary of the reciprocity law). The n-th symbol is `(x, y)_{n,v} = (x, y)_v^{n(v)/n}` for noncomplex `v` (the power prescription of Gan–Gao §3.1, p. 204, for `n` dividing `#μ(k_v)`) and `(x, y)_{n,v} = b_v(x, y) = 1` for complex `v` (Gan–Gao §3.1 takes `μ(ℂ)` to be trivial). Since `n` divides `m`, `(x, y)_{n,v} = b_v(x, y)^{m/n}` at every place, and the (m/n)-th power of Moore's formula is the fixed-degree formula. Brylinski–Deligne (10.4.1), p. 70, writes the same reciprocity as the weighted map `(ζ_v) ↦ ∏ᵥ ζ_v^{[μ_v : μ]}` on `⊕ᵥ μ_v` (row D4) | For a number field: `NumberFieldHilbertProductStatement`, for `K : Type u` with `[NumberField K]`, `n` with `NeZero n`, a primitive n-th root of unity `hζ` in `K` (so `μₙ(K)` has `n` elements) and `a b : Kˣ`: the symbols `finiteHilbertSymbol hζ v a b` at the height-one primes `v` of `𝓞 K` have finite multiplicative support, and the product over all infinite places `w` of `infiniteHilbertSymbol hζ w a b` times the finitary product of the finite-place symbols is `1` in `rootsOfUnity n K` (the local symbols of A19); `KTheory/NumberFieldHilbertProductStatement`; the commit read contains no theorem of it. For a function field (the symbols of A20′) no product formula is declared | S for number fields; G for function fields |
| A22 | The roots of unity of a nonarchimedean local field form a finite cyclic group (Moore §3, p. 169) | `LocalRootsOfUnityStatement` (`KTheory/LocalRootsOfUnityStatement`), proved by `localRootsOfUnity`, with `finite_localTorsionUnits` (the torsion subgroup of `Fˣ` is finite); `KTheory/LocalRootsOfUnityProof` | P |
| A23 | Moore's Theorem 3.1 in the nonarchimedean case, for bilinear symbols: a continuous Steinberg symbol of a nonarchimedean local field factors uniquely through the Hilbert symbol of order `#μ(F)`, the number of roots of unity of `F` (Moore Definition 3.1, p. 169, and Theorem 3.1, p. 170) | `NonarchimedeanMooreSymbolStatement`; `KTheory/NonarchimedeanMooreSymbolStatement` | S |
| A24 | Moore's Theorem 3.2 for bilinear symbols: continuous Steinberg symbols on ℝ factor through the quadratic Hilbert symbol, those on ℂ are trivial (Moore pp. 171–172) | `ArchimedeanMooreSymbolStatement`; `KTheory/ArchimedeanMooreSymbolStatement` | S |

Recorded hypotheses. A9–A14 and A17 are for a nonarchimedean local field
(`IsNonarchimedeanLocalField`) with a primitive n-th root of unity, in equal
and mixed characteristic; A13 fixes the second entry at a unit of normalized
order one; A12 assumes `2 ≠ 0` in the field and has the field in `Type`; A14 assumes a finite separable extension whose valuation extends
that of the base. A16 and the tame formula of A17 have, besides the local
field and the primitive root, the hypothesis that `n` is not zero in the
residue field; the continuity and nondegeneracy statement of A17 does not.
The real laws of A18 are stated for `n = 1, 2` only, the complex ones for
every positive `n`. A20′ and the function-field part of A21 concern a
function field over a finite field of constants; the number-field part of
A21 assumes a primitive n-th root of unity in the number field. A23 and A24 are the classification of bilinear continuous
symbols only; Moore's theorems for cocycles that are not bilinear have no
declaration. In A23 and A24 the coefficient group is Hausdorff, locally
compact and separable, as in Moore.

## B. Split groups by generators and relations, and Matsumoto's theorem

| # | Source assertion | Lean declaration | Status |
|---|---|---|---|
| B1 | Steinberg's relations (A), (B), (B′), (C) and the groups they present (Steinberg Ch. 6, Theorem 8, pp. 43–45) | `SteinbergPresentationData`, `SteinbergGroup F D`, `TorusDefectQuotient F D`, `SteinbergGroup.toTorusDefectQuotient`, `SteinbergGroup.ker_toTorusDefectQuotient`; `Covering/BrylinskiDeligne/SteinbergPresentation` | D |
| B2 | The elements `x_α(t)`, `w_α(a)`, `h_α(a)` in the points of a Chevalley group over a field, and the rank-one homomorphisms from SL₂ | `ChevGroup.steinbergX`, `steinbergW`, `steinbergH`, `rootRankOne`, `steinbergH_mul`, `steinbergW_conj`; `GroupScheme/SplitExistence/SteinbergPoints` and `RankOnePoints` (namespace `Langlands.GroupScheme.SplitExistence`) | D |
| B3 | Two assertions. (i) Let `𝔊` be the Chevalley group scheme over ℤ of a root system, `𝔗` a maximal torus of a splitting of `𝔊` and `𝔑` the normalizer group scheme of `𝔗`; for each reflection `s` let `𝔗_s` be the rank-one subtorus, `𝔊_s` the rank-one subgroup containing it and `𝔑_s` the normalizer group scheme of `𝔗_s` in `𝔊_s`. For an indecomposable ring `A`, Tits writes `𝔑_A`, `𝔗_A`, `𝔑_{s,A}`, `𝔗_{s,A}` for the groups of `A`-points of these group schemes (§4.2, pp. 112–113). The quotient `𝔑_A/𝔗_A` is canonically the Weyl group `W`, and with the subgroups `𝔑_{s,A}` it is an object of the category of §3.1 (p. 107); `𝔑_{s,A} ∩ 𝔗_A = 𝔗_{s,A}` (§4.2 (2)), and every element of `𝔑_{s,A} − 𝔗_{s,A}` has as square the point `h_s`, the coroot of `s` at `−1` (§4.2 (3)); Theorem 4.4 (p. 114) identifies this object with the one built from `Hom(X, Aˣ)` and `−1` in §4.3. (ii) The extended Weyl group (§4.6, pp. 115–116): when `−1 ≠ 1` in `A` (for instance when the characteristic of `A` is not two), the kernel of a morphism from the braid group `V` to `𝔑_A` depends only on the root system. The morphisms are those of the category of §§3.1–3.2 (pp. 107–108): homomorphisms over `W` sending each subgroup `V_s` into `𝔑_{s,A}`, equivalently (§3.2) sending each braid generator `q_i` into `𝔑_{s_i,A} − 𝔗_{s_i,A}`, the rank-one normalizer of its reflection outside the rank-one torus. The extended Weyl group is the quotient of `V` by this kernel, identified with its image in `𝔑_A`; it is generated by lifts of the simple reflections, which satisfy the relations (1)–(4) of §4.6 and, for a simply connected root system, are presented by them | For a field `k` of any characteristic, an affine group scheme `G` over `k` (`[IsAffineHom G.X.hom]`) and a supplied split pinning `p : SplitPinning G` with torus inclusion `i = p.inclusion`. The normalizer points `normalizerPoints i` (`GroupScheme/Torus/Maximal`) are the points `n` of `G(k)` for which conjugation by `n` restricts along `i` to an automorphism `σ` of the torus group scheme, `i ≫ int(n) = σ ≫ i`: the `k`-points of the normalizer group scheme of the torus, not the abstract normalizer in `G(k)` of the group of torus points; the centralizer points `centralizerPoints i` are those with `σ` the identity. Declarations: for each simple root `a`, `titsNormalizerPoint a`, the pinned lift of its reflection: the product `u · x_a(1) · u′`, with `x_a` the root map of `a` normalized by `p` and `(u, u′)` the unique ordered pair of points of the opposite root group for which the product normalizes the pinned torus; it is a normalizer point that acts on the character lattice by the simple reflection (`weylAction_titsNormalizerPoint`); `titsNormalizer`, the subgroup of the normalizer points generated by these lifts; `titsWeylProjection`, the restriction to it of the quotient map from the normalizer points to `relativeWeylGroup p.inclusion`, the normalizer points modulo the centralizer points; `titsSignSubgroup`, the subgroup of the torus points generated by the simple coroots at `−1`, with its image `titsSignSubgroupInNormalizer` in the normalizer points; under `[CharP k 2]` the sign subgroup is trivial (`titsSignSubgroup_eq_bot_of_charTwo`); `GroupScheme/Rational/TitsNormalizer` (namespace `Langlands.GroupScheme.SplitPinning`). The module states no relation among the lifts; it does not identify the centralizer points with the torus points, `relativeWeylGroup p.inclusion` with the Weyl group of the root datum, or `titsNormalizer` with the extended Weyl group of (ii), which Tits defines only when `−1 ≠ 1`; and it defines no braid group and no morphism from one | D |
| B4 | Central extensions, universal central extensions, uniqueness, the lift of an automorphism (Steinberg Ch. 7, pp. 47–50) | For groups `E`, `G` and a homomorphism `p : E →* G`: `IsCentralExtension p` (`p` surjective with central kernel); `IsUniversalCentralExtension.{v} p`, universality in a fixed universe `v`, the first universe parameter: `p` is a central extension projection and for every central extension projection `q : H →* G` with `H : Type v` there is a unique `f : E →* H` with `q ∘ f = p`; `IsUniversalCentralExtension.lift` and `lift_unique` for such `q`. `of_exists_lift`: if `E` is perfect (`[Group.IsPerfect E]`) and `p` is a central extension projection, the existence of such an `f` for every central extension projection `q` with `H : Type v` gives `IsUniversalCentralExtension.{v} p`. `liftAut` and `liftAut_unique` assume `IsUniversalCentralExtension.{u} p` with `u` the universe of `E` itself: every automorphism `σ` of `G` lifts to a unique automorphism of `E` covering `σ`, and the lifts form a homomorphism `MulAut G →* MulAut E`; `GroupTheory/UniversalCentralExtension` | P |
| B5 | In rank one the kernel of `G′ → G″` is central (Steinberg Ch. 6, Theorem 8 and Lemma 37, pp. 43–44; Ch. 7, Example (a), p. 47) | `SteinbergRankOneCentralityStatement`: for every field and presentation data `D` with `D.rank = .one` whose indices are exactly one index `α` and its opposite `D.opposite α ≠ α`, the kernel of `SteinbergGroup.toTorusDefectQuotient D` lies in the centre; `Covering/BrylinskiDeligne/SteinbergRankOneCentralityStatement`, proved by `steinbergRankOneCentrality` (`Covering/BrylinskiDeligne/SteinbergRankOneCentralityProof`) | P |
| B6 | Two assertions with different scopes. (i) Presentation (Steinberg Ch. 6, Theorem 8(b), stated p. 43, proved p. 45): for an orthogonally indecomposable root system and every field, the relations (A), (B) (in rank one (B′)) and (C) are a complete set of relations for the universal Chevalley group. (ii) Universality (Steinberg Ch. 7, Theorem 10, pp. 49–50): for an indecomposable root system and a field with more than four elements, and not of nine elements in rank one, the group defined by (A), (B), (B′) is a universal central extension of the universal Chevalley group | For (i), none. For (ii) in rank one: `SteinbergRankOneUniversalStatement`: for every field `F` with `Infinite F ∨ (4 < Nat.card F ∧ Nat.card F ≠ 9)` and presentation data `D` with `D.rank = .one` whose indices are exactly one index `α` and its opposite `D.opposite α ≠ α`, `SteinbergGroup.toTorusDefectQuotient D` is `IsUniversalCentralExtension.{w}` (row B4), with the competing extensions in a universe `w` independent of those of `F` and of the indices; `Covering/BrylinskiDeligne/SteinbergRankOneUniversalStatement`. The target is the torus-defect quotient of B1 (relations (A), (B′), (C)), which assertion (i) identifies with the universal Chevalley group; that identification is not declared. The commit read contains no theorem of this statement, and none for (ii) in higher rank | (i): G; (ii): S in rank one, G in higher rank |
| B7 | Steinberg cocycles: the equations (S1)–(S3) satisfied by the cocycle of a central extension in rank one (Matsumoto Proposition 5.5, pp. 26–27) and the definition of a Steinberg cocycle by them (p. 28); the abelian group `S(k)` generated by symbols `c(x, y)` subject to (S1)–(S3) (Matsumoto Corollary 5.11, pp. 30–31, where it presents the kernel of the universal extension in the symplectic case) | `SteinbergCocycle F A` (the equations), `SymplecticSteinbergK2 F` (the presented group) with `universalCocycle`, `SymplecticSteinbergK2.lift`, `lift_unique` (its universal property among Steinberg cocycles); `Covering/BrylinskiDeligne/SymplecticSteinbergK2`. The identification with a kernel, which is the content of Corollary 5.11, is row B11 | D, P |
| B8 | Matsumoto's Proposition 5.7 (pp. 28–29): identities of Steinberg cocycles, the bilinear square symbol, commutativity criterion | `SteinbergCocycleLawsStatement` (`Covering/BrylinskiDeligne/SteinbergCocycleLawsStatement`), proved by `steinbergCocycleLaws` (`Covering/BrylinskiDeligne/SteinbergCocycleLawsProof`); the module also names the laws for a Steinberg cocycle `c`: `SteinbergCocycle.neg_mul_right`, `neg_mul_left`, `inv_swap`, `square_left_eq_square_right`, `square_right_eq_div`, the bilinear square symbol `squareSymbol` (`a, b ↦ c(a, b²)`, a `SteinbergSymbol`) and `transposeInv` (`a, b ↦ c(b, a)⁻¹`, the cocycle `č`) | P |
| B9 | The formula `c(χ(g), χ(h))⁻¹ c(χ(gh), −χ(g)⁻¹χ(h))` on SL₂ attached to a Steinberg cocycle (Matsumoto Corollary 5.12(a), p. 31) | `sl2BruhatUnit`, `SteinbergCocycle.sl2Factor`, `sl2Factor_one_one`; `Covering/BrylinskiDeligne/SL2SteinbergFactor`: the formula and its value at the identity pair, over every field | D |
| B9′ | The formula of B9 is a 2-cocycle on SL₂(k) (Matsumoto Corollary 5.12(a), p. 31, deduced from Theorem 5.10, p. 30, for an infinite field) | `SL2SteinbergCocycleStatement`: for every field `F` (not only infinite fields), commutative group `A` and Steinberg cocycle `c : SteinbergCocycle F A`, `c.sl2Factor` satisfies `z(g, h) z(gh, k) = z(g, hk) z(h, k)` on `SL(2, F)` (trivial action on `A`); `Covering/BrylinskiDeligne/SL2SteinbergCocycleStatement`. The commit read contains no theorem of it | S |
| B10 | The form of the conclusion of Matsumoto's theorem (§5, pp. 22–31). Setting (§5, pp. 22–23): `G` split, simple and simply connected over a field `k`, assumed infinite from p. 23 on. For a central extension `E` of `G(k)` by a commutative group `A`, with the lifts of the root maps fixed by Steinberg's theorem, `c_α(s, t) = h̃_α(s) h̃_α(t) h̃_α(st)⁻¹` (`h̃_α(t) = w̃_α(t) w̃_α(1)⁻¹`) is the Steinberg cocycle of `E` at the root `α` (pp. 25–26). The cocycle classifying `E` is `c_α` for a long root `α` of the base `Δ` (definition after Proposition 5.7, p. 29); it does not depend on that choice, because in the non-symplectic case the `c_α` agree on roots of one length and in the symplectic case `Δ` has a single long root. By Lemma 5.8(a) (pp. 29–30) the cocycle at every root is one of `c`, `č`, `c♮` and `c³`, where `c` is the classifying cocycle, `č(x, y) = c(y, x)⁻¹` and `c♮(x, y) = c(x, y²)` (Proposition 5.7(b), (c), pp. 28–29); for a symplectic group `c♮` occurs at the short roots. Corollary 5.11 (pp. 30–31) identifies the kernel of Steinberg's extension with a group of symbols (row B11); through Theorem 5.10 (p. 30), under which an extension corresponds to its cocycle at a long simple root, the symbol `c(x, y)` corresponds to the torus defect at that root | For a field `F`, presentation data `D` on an index type `ι` (row B1), a group `G` and a commutative group `A`: `SteinbergGroup.HasMatsumotoKernel p roots symbol`, for a homomorphism `p : SteinbergGroup F D →* G`, a supplied set `roots : Set ι` of root indices and a supplied map `symbol : Fˣ → Fˣ → A`: the kernel of `p` lies in the centre, and one multiplicative equivalence `e : A ≃* p.ker` satisfies `e (symbol a b) = h_α(a) h_α(b) h_α(ab)⁻¹` for every `α ∈ roots` and all `a, b : Fˣ`, with `h_α(a) = w_α(a) w_α(−1)` in the Steinberg group; `hasMatsumotoKernel_comp_iff`: for a group `H` and an injective `q : G →* H`, the predicate holds for `q.comp p` exactly when it holds for `p`; `Covering/BrylinskiDeligne/MatsumotoKernel`. The set `roots` is a parameter: the module does not choose a long simple root, does not require `roots` to consist of long roots or to be nonempty, and records nothing of Lemma 5.8 about the defects at the other roots. This is a predicate; no instance of it is proved | D |
| B11 | Matsumoto's theorem (Theorem 5.10, p. 30; Corollary 5.11, pp. 30–31), for `G` split, simple and simply connected over an infinite field `k` (§5, pp. 22–23). Theorem 5.10: sending a central extension of `G(k)` by `A` to its cocycle at a long simple root (row B10) is an isomorphism from `H²(G(k), A)` onto the group of Steinberg cocycles `S(kˣ, A)` if `G` is symplectic, onto the group of bilinear Steinberg cocycles `S°(kˣ, A)` otherwise. Corollary 5.11: the kernel `π₁(G(k))` of Steinberg's extension `E(G(k)) → G(k)` is isomorphic, for `G` symplectic, to the abelian group `S(k)` generated by symbols `c(x, y)` (`x, y ∈ kˣ`) subject to (S1)–(S3) (row B7), and otherwise to the abelian group `S°(k)` generated by symbols subject to (S°1)–(S°3), `c(x, yz) = c(x, y) c(x, z)`, `c(xy, z) = c(x, z) c(y, z)` and `c(x, 1 − x) = 1` for `x ≠ 1` (Lemma 5.6, p. 28), which is the presentation of K₂(k) of row A2 | none | G |

Recorded hypotheses. The declarations of B1, B5, B7, B8 and B9 are for every
field. Steinberg's Theorem 8 of Chapter 6 has no hypothesis on the field; his
Theorem 10 of Chapter 7 excludes small fields (more than four elements, and
not nine elements in rank one), and Matsumoto's §5 is for a split, simple,
simply connected group over a field assumed infinite (pp. 22–23). The
hypothesis on small fields belongs to the second assertion of B6 only, where
the rank-one statement carries it as `Infinite F ∨ (4 < Nat.card F ∧
Nat.card F ≠ 9)`; the infinite field belongs to B9′ and B11, and the
statement of B9′ drops it (it is stated for every field). B11 has no
declaration.
The declarations of B10 are for every field, all presentation data and a
supplied set of roots.
The declarations of B3 are for every field, of characteristic two included,
and a supplied split pinning; Tits's extended Weyl group, assertion (ii) of
B3, assumes `−1 ≠ 1`.

## C. Covers of split reductive groups

| # | Source assertion | Lean declaration | Status |
|---|---|---|---|
| C1 | The quadratic form `Q` on the cocharacter lattice, its bilinear form `B_Q`, Weyl invariance, and a bisector `D` with `D(y, y) = Q(y)` (Brylinski–Deligne §3, pp. 31–32; Gan–Gao §§2.5–2.6, pp. 199–200) | `polarization`, `Bisector` (a bilinear form with diagonal `Q`), `Bisector.ofBasis` for a basis indexed by a finite linear order; for a split pinning `IsWeylInvariant`, `WeylInvariantQuadraticForm`, `isWeylInvariant_iff_coreflection` and `WeylInvariantQuadraticForm.nonempty_bisector`; `Covering/BrylinskiDeligne/QuadraticForm`, with `TriangularBilinearForm` | D, P |
| C2 | The extension of the lattice by `Fˣ` with cocycle `(−1)^{D(y, z)}` and commutator `(−1)^{B(y, z)}` (Brylinski–Deligne Proposition 3.11, pp. 31–32; Gan–Gao §2.6, p. 200) | `latticeSignCocycle`, `LatticeSignExtension`, `LatticeSignExtension.groupExtension`, `central`, and `commutator` with value `(−1)^{D(y, z) + D(z, y)}`, for a field `F`, an additive commutative group `Y` (`[AddCommGroup Y]`) and a ℤ-bilinear form `D : LinearMap.BilinForm ℤ Y`; `Covering/BrylinskiDeligne/LatticeSignExtension` | D, P |
| C3 | The extension `𝓔_Q` of the coroot lattice that the simply connected cover gives, with its distinguished generators (Gan–Gao §2.4, pp. 197–198), and its presentation (p. 198): it is generated by the `s_Q(α∨)`, `α∨ ∈ Δ∨`, and `F×`, subject to `F×` being central and `[s_Q(α∨), s_Q(β∨)] = (−1)^{B_Q(α∨, β∨)}` | A model, not the extension obtained from the simply connected cover: for a split pinning and a supplied integral bilinear form `B` on the coroot lattice, `RigidifiedCorootExtension` is the sign extension of C2 for the strictly lower triangular part of `B` in an ordered basis of simple coroots, with lifts `simpleCorootLift` of the simple coroots; `rigidifiedCoroot_generates` (the kernel and these lifts generate); `Covering/BrylinskiDeligne/RigidifiedCorootExtension`. The presentation is proved for symmetric `B` (`hSymm : B.IsSymm`) with `B(α_i∨, α_i∨)` even for every simple coroot (`hEven`). The source's `B_Q` is such a form: `corootPolarization p Q`, the restriction of the polarization of `Q` to the coroot lattice, with `corootPolarization_isSymm` and `corootPolarization_even` (`Covering/BrylinskiDeligne/LatticeDatum`). For such `B`, `rigidifiedCoroot_commutator` and `simpleCorootLift_commutator` say that the model satisfies the relations `[s(α_i∨), s(α_j∨)] = (−1)^{B(α_i∨, α_j∨)}`, and the lifting property below says that every group with a central image of `Fˣ` and elements satisfying these relations receives a unique compatible homomorphism from the model; together they say that the cocycle model realizes the presentation of p. 198 by its universal property: it is a group generated by the central image of `Fˣ` and the lifts (`rigidifiedCoroot_generates`), satisfying the relations, with a unique compatible homomorphism to every group satisfying them. This holds in particular for `corootPolarization p Q`, the form of `SimplyConnectedLatticeExtension` (row C4). What is not declared is the comparison of this model with the extension of the coroot lattice that the simply connected cover gives, since no declaration constructs that cover (row C8). The lifting property, `Covering/BrylinskiDeligne/RigidifiedCorootLift`, is proved for every `B`. Its data are a group `H`, `χ : Fˣ →* H` with image in the centre (`hχ`) and `g` on the simple coroots with `⁅g i, g j⁆ = χ((−1)^{B(α_i∨, α_j∨)})` for all `i, j`, equal indices included (`hg`). `rigidifiedCorootLift` is then a homomorphism with `χ` on `Fˣ` and `g` on the lifts, `rigidifiedCorootLift_unique` says it is the only one, and `rigidifiedCoroot_hom_ext` (homomorphisms to a monoid agreeing on `Fˣ` and on the lifts are equal) is the rigidity. For other `B` this lifting property is conditional on a target satisfying `hg` and is not a presentation of the model, because the model need not satisfy the relations. In rank one over a field of characteristic other than two with `B(α∨, α∨) = 1`, the self-commutator of the lift is `1`, while the relation asks for the image of `−1` under the injective map from `Fˣ` | D, P (the presentation for symmetric `B` even on the simple coroots, including `B_Q`; the lifting property for every `B`) |
| C4 | The data `(Q, 𝓔, φ)` and their incarnation by `(D, η)`. Brylinski–Deligne §6.1 and Theorem 6.2 (pp. 49–51) and Gan–Gao §2.5, Theorem 2.4 (p. 199): triples of a Weyl-invariant `Q`, an extension `𝓔` of `Y` by `F×` with commutator `(−1)^{B_Q}`, and an isomorphism `f : E_{Q_sc} ≅ q*(𝓔)` of extensions of `Y^sc`, with morphisms only for equal `Q`, the isomorphisms `φ` of extensions compatible with `f`; the automorphism group of a triple is `Hom(Y/Y^sc, F×)` (p. 199). Gan–Gao §2.6 (pp. 200–201): the category `Bis_G` of pairs `(D, η)`, `D` a bisector of `Q` and `η : Y^sc → F×`, with morphisms the functions `ξ : Y → F×` obeying (a) and (b) and composition by multiplication, and the incarnation functor `Bis_G → BD_G`, given on objects by `Y × F×` with the cocycle `(−1)^{D}` and `f(s_{Q_sc}(α∨)) = (α∨, η(α∨))`, which is an equivalence of categories (p. 201) | For a field `F`, a split pinning `p` and `Q : WeylInvariantQuadraticForm p`: `LatticeDatum p Q E` (an extension of `Y` by `Fˣ` on the group `E`, its commutator `(−1)^{B_Q}`, and `comparison`, an equivalence of extensions from `SimplyConnectedLatticeExtension` (the model of C3 for the restriction of `B_Q`) to the pull-back along `corootLatticeHom`), `LatticeDatum.central`; `LatticeDatum.Iso` with `refl`, `symm`, `trans`, `ext`, for data with the same `Q` only; the condition on an isomorphism `φ` is `q*(φ) ∘ f = f′` (`pullbackExtensionCongr` gives `q*(φ)`), because Gan–Gao's `f = f′ ∘ q*(φ)` does not type-check. `BisectorDatum p Q` with `Hom` (conditions (a) `map_add` and (b) `map_simpleCoroot`), `Hom.id`, `Hom.comp` and the instance `Category (BisectorDatum p Q)`; `BisectorDatum.incarnation`, the lattice datum on the sign extension of C2 for `D`, with `incarnation_comparison_simpleCorootLift`; `Hom.incarnation` (`(y, a) ↦ (y, a ξ(y))`, a formula the source does not print), an isomorphism of lattice data from `δ₁.incarnation` to `δ₂.incarnation` for `ξ : Hom δ₁ δ₂`, with `Hom.incarnation_id` (the identity goes to `Iso.refl`) and `Hom.incarnation_comp` (a composite goes to `Iso.trans`); `Covering/BrylinskiDeligne/LatticeDatum`. No hypothesis on `F`. Only `BisectorDatum p Q`, for a fixed `Q`, carries a `Category` instance. The lattice data have the isomorphism operations above but no category instance, and the incarnation is given by its unbundled components (the object map `BisectorDatum.incarnation` and the morphism map `Hom.incarnation` with their identity and composition laws); no `CategoryTheory.Functor` is declared. Not declared: the category `BD_G` as a category instance, the incarnation as a bundled functor, the equivalence of categories of p. 201, the automorphism group of p. 199, and the equivalence of Theorem 2.4 with central extensions of `G` by K₂, which is sheaf-theoretic and outside the scope of the programme | D, P for the lattice data with their isomorphism operations (`refl`, `symm`, `trans`), the category of bisector data for a fixed `Q`, and the incarnation maps on objects and morphisms with their identity and composition laws; G for the equivalence of categories and the automorphism group |
| C5 | `T(F) = Y ⊗ Fˣ` for a split torus, and the two explicit torus covers of the sources. The K₂-valued torus cover: Brylinski–Deligne (3.9.3) and 3.10, p. 31, give the multiplicative K₂-torsor on `T` by the cocycle image `x₁ ⊗ x₂ ↦ {pr₁* x₁, pr₂* x₂}` of a bilinear form `C` with `C(y, y) = Q(y)`; on F-points, for `D = Σᵢ x_{i1} ⊗ x_{i2}` a bisector of `Q`, the group law `(t₁, 1)(t₂, 1) = (t₁t₂, ∏ᵢ {x_{i1}(t₁), x_{i2}(t₂)})` of Gan–Gao §2.6, p. 201; Proposition 3.13 and Corollary 3.14 (p. 33) give its commutator `(t₁, t₂) ↦ Σ b_{ij} {x_i(t₁), x_j(t₂)}` on `T(F)`, for `B = Σ b_{ij} x_i ⊗ x_j` the bilinear form of `Q`. The local one: Gan–Gao §3.1 (p. 204) pushes the K₂-extension out along the n-th Hilbert symbol `(−, −)_n = (−, −)_F^{#μ(F)/n}`, for `F` a local field and `n` dividing `#μ(F)`, and §3.3 (p. 205) presents the resulting cover of `T` by central `ζ ∈ μₙ(F)` and the `y(a)` with `[y₁(a), y₂(b)] = (a, b)_n^{B_Q(y₁, y₂)}`, `y₁(a) y₂(a) = (y₁ + y₂)(a) (a, a)_n^{D(y₁, y₂)}` and `y(a) y(b) = y(ab) (a, b)_n^{Q(y)}` | An algebraic generalization in which the K₂ symbol and the Hilbert symbol are replaced by an arbitrary pairing. For a field `F`, a commutative group scheme `T` over `F` with `hT : IsSplitTorus T.toGrp`, a commutative group `A`, any integral bilinear form `D` on the cocharacter lattice (not required to be a bisector) and any bimultiplicative `h : Fˣ →* Fˣ →* A` (no Steinberg relation is required, so `h` need not factor through K₂(F)): `TorusSymbol.unitsTensorPointEquiv hT` (`Fˣ ⊗ Y ≃ T(F)`), `TorusSymbol.symbol hT D h` with `symbol_cocharacterPoint` (value `h(a, b)^{D(y, z)}` at `(y(a), z(b))`), the extension `TorusSymbol.Extension hT D h` of `T(F)` by `A`, and `TorusSymbol.inclusion_central`. `TorusSymbol.commutator_cocharacterPoint` takes the further hypothesis `hswap : h b a = (h a b)⁻¹` for all `a, b` and gives `⁅e, f⁆ = h(a, b)^{D(y, z) + D(z, y)}` for lifts `e`, `f` of `y(a)`, `z(b)`. The K₂ case is row C6, and `TorusK2Cover.pushoutEquiv` (row C6) identifies the push-out of the K₂ cover along a Steinberg symbol `s` with `TorusSymbol.Extension hT D.form s.toPairing`. No declaration at this commit packages the Hilbert symbol as a `SteinbergSymbol` or takes `h` to be a Hilbert symbol, so the cover of Gan–Gao §3.3 is not declared; `GroupScheme/Torus/TensorSymbol` (namespace `Langlands.GroupScheme.TorusSymbol`) | D, P |
| C6 | The central extension of `T(F)` by K₂(F) with cocycle `{a, b}^{D(y₁, y₂)}` (Brylinski–Deligne (3.9.3), p. 31; Gan–Gao §2.6, p. 201), and its push-out along a homomorphism out of K₂(F): along the n-th Hilbert symbol in Gan–Gao §3.1 (p. 204), along `K₂(F) → K₂^cont(F)` in Brylinski–Deligne 10.1 and Construction 10.3 (pp. 69–70) | For a field `F`, a commutative group scheme `T` over `F` with `hT : IsSplitTorus T.toGrp`, a quadratic form `Q` on its cocharacter lattice and a bisector `D` of `Q`: `TorusK2Cover.groupExtension hT D`, the extension of the rational points `T(F)` by `MilnorK2 F` defined by the cocycle of `D` and the symbol; `central`; `sectionMap`, the section `x ↦ (1, x)`; `sectionMap_cocharacterPoint_mul`: the product of the sections at `y(a)` and `z(b)` is `{a, b}^{D(y, z)}` times the section at `y(a) z(b)`; `Covering/BrylinskiDeligne/TorusK2Cover`. The push-out, for any commutative group `A` and Steinberg symbol `s : SteinbergSymbol F A`: `TorusK2Cover.pushoutMap` (`(k, x) ↦ (MilnorK2.lift s k, x)`, into the cover `TorusSymbol.Extension hT D.form s.toPairing` of C5), with `pushoutMap_inl`, `projection_pushoutMap`, `pushoutMap_sectionMap`, `ker_pushoutMap` and `pushoutMap_surjective` (when `MilnorK2.lift s` is surjective); `TorusK2Cover.Pushout`, the central push-out of C9 along `MilnorK2.lift s`, and `pushoutEquiv`, an isomorphism from it to that cover, identity on `A` (`pushoutEquiv_inl`) and over `T(F)` (`projection_pushoutEquiv`); `Covering/BrylinskiDeligne/TorusK2CoverPushout` | D, P |
| C7 | Two bisectors of `Q` give isomorphic extensions of the torus, by a stated coboundary. Brylinski–Deligne 3.9–3.10 (p. 31): `H² = coker(∧²X → X ⊗ X) = Sym²(X)`, the differential sending `A ∈ ∧²X` to `−A`; the class of the cocycle (3.9.3) of a bilinear form `C` is the quadratic form `C(y, y)`, and the isomorphism classes of multiplicative K₂-torsors on `T` form `Sym²(X)`. Gan–Gao §2.6 (p. 200): for two bisectors `D₁`, `D₂` of `Q` there is a function `ξ : Y → F×` with `ξ(y₁ + y₂) ξ(y₁)⁻¹ ξ(y₂)⁻¹ = (−1)^{D₁(y₁, y₂) − D₂(y₁, y₂)}`. The sources print no coboundary on `T(F)` | The cochain only. For a finite index type `I` with a linear order, a basis `e : Module.Basis I ℤ Y` and bisectors `D`, `D′` of `Q`: `bisectorDifferenceUpper e D D′`, the strictly upper triangular part `U` of `D′ − D` (`bisectorDifferenceUpper_sub_flip`: `U − Uᵗ = D′ − D`); `bisectorCochain hT e D D′`, the cochain `x ↦` the tensor symbol of `U` at `(x, x)` with values in `MilnorK2 F`, which is `{a, a}^{U(y, y)}` at `y(a)` (`bisectorCochain_cocharacterPoint`) and `∏_{i<j} {xᵢ, xⱼ}^{D′(eᵢ, eⱼ) − D(eᵢ, eⱼ)}` in the coordinates `pointCoordinates hT e` (`bisectorCochain_eq_prod`); `Covering/BrylinskiDeligne/TorusK2BisectorChange`. No declaration states that this cochain gives an isomorphism of the extensions of C6 for `D` and `D′`, and the function `ξ` of Gan–Gao is not declared | D for the cochain; G for the isomorphism |
| C8 | Programme target, not a statement of the sources: an explicit generators-and-relations presentation of the central extension of `G(F)` by K₂(F), with its splittings over the unipotent subgroups and the action of the normalizer of the torus. Brylinski–Deligne §11 (pp. 72–78) gives no such presentation. It starts from a given central extension `E` of `G` by K₂ and proves particular formulas in it: for `SL(2)`, the trivializing sections over `U±`, the section over `N(T) − T` defined through the trijection of Tits, and Steinberg's cocycle on the torus with `c(α∨(a), α∨(b)) = Q(α∨){a, b}` (11.1, (11.1.4)–(11.1.5), pp. 72–73); for `G` semisimple simply connected, the conjugation formula `int[n_α](t̃) = t̃ · s[n_α](α∨(α(t)⁻¹))` for `n_α ∈ N(T_α) − T_α` and a lift `t̃` of `t ∈ T` (Proposition 11.3, p. 75) and, for distinct simple roots `α`, `β`, the braid relation `prod(m_{αβ}; ñ_α, ñ_β) = prod(m_{αβ}; ñ_β, ñ_α)` among the canonical lifts (Proposition 11.4, p. 75); for `G` split reductive, the same conjugation formula through the simply connected cover (Proposition 11.9, p. 77) and the action of `N(T)` on the central extension of `Y` by `k*` attached to `E` (Proposition 11.11, (11.11.1)–(11.11.2), p. 77). The lattice extension: for `G` semisimple simply connected, Lemma 11.5 (p. 76) presents `Y` by the coroots with the relations `s_α(β)∨ = β∨ − α(β∨)α∨`, and Proposition 11.7 (p. 76) characterizes the central extension of `Y` by `k*` defined by `Q` (4.16) as a central extension of `Y` by `k*` with, for each root `α`, a map `[ ]` from `U*_α` to the inverse image of `α∨` obeying (3.11.1), (11.2.1) and (11.6.1), unique up to unique isomorphism | none | G |
| C9 | Functoriality of central extensions: pull-back, push-out along a homomorphism of central kernels, Baer sum | For groups (not assumed commutative) and a `GroupExtension S` of `B` by `A`: `pullbackExtension S f` along any `f : D →* B`, central by `pullbackExtension_central` when `S` is central; `centralPushoutExtension S hS j`, for `S` central (`hS`) and `j : A →* Subgroup.center D`, an extension of `B` by `D`, with `centralPushoutLift` (the map to a group `H` from `u : D →* H` and `v : E →* H` whose values commute and which agree on `A`); `baerSumExtension S₁ S₂ h₁ h₂` for two central extensions of `B` by the same `A`, central by `baerSumExtension_central`; `GroupTheory/ExtensionPullback`, `ExtensionCentralPushout`, `ExtensionBaerSum`. For the central push-out, `GroupTheory/ExtensionCentralPushoutKernel` adds `ker_centralPushoutFromOld` (the kernel of the map from the old middle group is the image of the kernel of `j`), `centralPushoutFromOld_surjective` (when every element of `D` is a value of `j`, `hj : ∀ d : D, ∃ a : A, (j a : D) = d`, that is, when the composite `A → Z(D) → D` is onto `D`; surjectivity onto the centre `Z(D)` does not suffice unless `D` is commutative) and `centralPushoutExtension_central` (when `D` is commutative). `pullbackExtensionCongr φ f` (namespace `Langlands.GroupTheory`, module `Covering/BrylinskiDeligne/LatticeDatum`) is the equivalence of pull-backs along `f` induced by an equivalence `φ` of extensions. The comparison of the quotient push-out with the extension defined by the pushed factor set of a section is `GroupExtensionPushout.quotientPushoutEquivCocycle` (`Covering/KazhdanPatterson/PushoutComparison`) | D, P |
| C10 | The covering group `(GL₂(F) × μ₂)/{(z, (η, z)₂) : z ∈ Fˣ}` of `PGL₂(F)`, with the quadratic Hilbert symbol and `η ∈ Fˣ` (Gan–Gao §4.6, pp. 211–212: the running example `G = PGL₂`, `D = 0`, `n = 2`). It is given there in the tame setting of §4 (p. 207): `F` a p-adic field with residue field `κ` and `p ∤ n`, so here of odd residue characteristic | The matrix construction in general, not only the source's case: for a commutative ring `R`, a commutative group `A` and a supplied character of the scalars `c : Rˣ →* A`, `PGL2ScalarGraph.Extension c` is the quotient of `GL (Fin 2) R × A` by the graph `{(uI, c u)}`, and `groupExtension c` is an extension of Mathlib's `ProjGenLinGroup (Fin 2) R` by `A`, central by `inclusion_le_center`; `swapLift_sq` computes the square of a lift of the class of the matrix with rows `(0, u)`, `(1, 0)` as the image of `(c u)⁻¹`; for a ring homomorphism `f : R →+* S` and a target character `d : Sˣ →* A`, `map f d` is the homomorphism from `Extension (d.comp (Units.map f.toMonoidHom))`, the quotient for the pull-back of `d` along the units map of `f`, to `Extension d`, induced by `GL₂(f)` and the identity of `A` (`map_mk`, `map_inclusion`); the source character must be this pull-back for the graph to be mapped into the target graph. The source's case is `R = F`, `A = μ₂`, `c u = (η, u)₂`; no declaration makes that specialization, and no local field or Hilbert symbol occurs in the module; `Covering/BrylinskiDeligne/PGL2ScalarGraph` | D, P |
| C11 | Worked instances with their data `(Q, 𝓔, φ)` identified: SL₂ with Kubota's cocycle, Sp₂ᵣ, the Kazhdan–Patterson covers of GL_r | none: row C8 has no declaration with which the separate development in `Covering/KazhdanPatterson/` could be identified | G |

## D. Covers over local and global fields

| # | Source assertion | Lean declaration | Status |
|---|---|---|---|
| D1 | The lattice `Y_{Q,n} = {y : B_Q(y, Y) ⊂ nℤ}`: finite index, free of the same rank (Gan–Gao §3.4, p. 206; Weissman 2014 §1.3, pp. 94–95) | `congruenceLattice B n` for an integral bilinear form on any `ℤ`-module; `congruenceLattice_free` for a finite free lattice; `congruenceLattice_finrank` and `congruenceLattice_finiteQuotient` for a finite free lattice and `0 < n`; `Covering/BrylinskiDeligne/CongruenceLattice`; for a split pinning and any quadratic form `Q` on the cocharacter lattice of the pinned torus, `cocharacterCongruenceLattice` with `cocharacterCongruenceLattice_finrank` and `cocharacterCongruenceLattice_finiteQuotient` (both for `0 < n`). The action of the Weyl group on this lattice, `cocharacterCongruenceWeylRep`, takes the further hypothesis that the Weyl action on cocharacters preserves the polarization of `Q` (`B_Q(wy, wz) = B_Q(y, z)`); `WeylInvariantQuadraticForm.congruenceWeylRep` supplies it from a Weyl-invariant form; `Covering/BrylinskiDeligne/PinnedCongruenceLattice` | D, P |
| D2 | The isogeny `T_{Q,n} → T` of split tori attached to the sublattice `Y_{Q,n}`, and the image of `T_{Q,n}(F)` (Gan–Gao §3.4, p. 206) | For a split torus `T`, a submodule `L` of its cocharacter lattice and `m` with `0 < m` and `mY ⊆ L`: `IsSplitTorus.realizeCocharacterSublattice` constructs a `CocharacterSublatticeRealization L m`, a split torus with cocharacter lattice `L`, isogenies to and from `T` whose composites are multiplication by `m`, and the field `range_rationalPoints` (the image on rational points is generated by the `ℓ(a)`, `ℓ ∈ L`); `GroupScheme/Torus/CocharacterSublattice` (namespace `Langlands.GroupScheme`). In `Covering/BrylinskiDeligne/TorusCoverCentre` (namespace `Langlands.Covering.BrylinskiDeligne`): `cocharacterValueSubgroup L`, the subgroup of `T(F)` generated by the `ℓ(a)` with `ℓ ∈ L`, and `range_eq_cocharacterValueSubgroup`, which says that it is the image on rational points of every realization of `L`; and, for `0 < n` and a quadratic form `Q` on the cocharacter lattice, `congruenceTorus hT n Q hn`, the realization of `congruenceLattice (polarization Q) n` (the lattice `Y_{Q,n}` of row D1) with `m = n`, that is, the torus `T_{Q,n}` with its isogeny to `T` | D, P |
| D3 | The cover of `G(F)` for a local field `F`, by push-out of the K₂-extension of `G(F)` along the Hilbert symbol, as a locally compact topological group, and its splittings over unipotent subgroups. Brylinski–Deligne 10.1–10.3 (pp. 69–70): for `F` a finite extension of ℝ, `ℚ_p` or `𝔽_p((T))`, push-out along the map `K₂(F) → K₂^cont(F)` to the target of the universal locally constant symbol, which is trivial for `F ≅ ℂ` and otherwise the group `μ_F` of roots of unity of `F` with the Hilbert symbol (Construction 10.3), a topological central extension of `G(F)` by the finite discrete group `K₂^cont(F)`. Gan–Gao §3.1 (pp. 204–205): for a local field `F`, with `μ(F)` the roots of unity of `F ≠ ℂ` and `μ(F)` trivial for `F = ℂ`, and for `n` dividing `#μ(F)`, push-out along the n-th Hilbert symbol `(−, −)_F^{#μ(F)/n}` with values in `μₙ(F)`, a short exact sequence of locally compact topological groups; §3.2 (p. 205): the unique splittings over the unipotent subgroups (the canonical unipotent section) | none for a split reductive group with data `(Q, 𝓔, φ)`; for the linear groups see the section below | G |
| D3′ | Three assertions. (i) The centre of the cover of the split torus is generated by μₙ(F) and the `y(a)` with `y ∈ Y_{Q,n}`, that is, it is the preimage of the image of the isogeny `T_{Q,n}(F) → T(F)`. Gan–Gao §3.4 (p. 206) states it for the cover of §3.1 (pp. 204–205): `F` a local field, `n` dividing `#μ(F)` (`μ(F)` the roots of unity of `F ≠ ℂ`, trivial for `F = ℂ`), and the push-out along the n-th Hilbert symbol `(−, −)_F^{#μ(F)/n}`. Weissman 2009 §4, Proposition 4.1 (p. 178), proves it in the form that the image `Z†(T)` of the centre in `T = T(F)` is the image of the isogeny `T#(F) → T(F)`, under the standing hypotheses of §3 (p. 175): `F` a local field not isomorphic to ℂ, `n` a positive integer such that `F` has enough n-th roots of unity (defined on p. 172: `μₙ(F)` has `n` elements), an extension of the torus by K₂ with its invariants `(Q, Ỹ)`, and a fixed injective character `μₙ(F) → ℂˣ`. The cover `1 → μₙ → T̃ → T → 1` is the push-out of `1 → K₂(F) → T⁰(F) → T(F) → 1` along the Hilbert symbol (pp. 176–177), and §4 (p. 177) adds that the torus is split; the proof uses the nondegeneracy of the Hilbert symbol. (ii) For a cover `μₙ → T̃ → T` of the points of a torus over a local field (the setting of Weissman 2016 §2, p. 1543, which takes the cover (1.5) of §1.3, p. 1538: `F` a local field with `#μₙ(F) = n`, the K₂-extension of the torus pushed out along the Hilbert symbol), the commutator pairing descends to a nondegenerate alternating form on the finite group `T/Z†(T)`, `Z†(T)` being the image of the centre. A Lagrangian decomposition `L × L* = T/Z†(T)` is chosen there: two subgroups on each of which the form is trivial, with `L · L*` the whole group and `L*` identified by the form with the Pontryagin dual of `L`. The preimage in `T̃` of the factor `L` of such a decomposition is a maximal commutative subgroup (Weissman 2016, Theorem 2.7, p. 1546, in its statement). The source's assertion is for a factor of a decomposition; a subgroup equal to its own annihilator need not be one (the multiples of `p` in `(ℤ/p²ℤ)²` with the standard alternating form have no complement), and for such a subgroup maximal commutativity of the preimage is assertion (iii). (iii) For the extension of an abelian group `G` by `A` defined by a bicharacter, a subgroup `H` of `G` is maximal among the subgroups on which the commutator pairing is trivial exactly when its preimage is a maximal abelian subgroup of the extension (Kazhdan–Patterson §0.3, pp. 52–53, for locally compact abelian groups `G` and `A`, a continuous bicharacter, and a fixed continuous faithful unitary character `e : A → ℂˣ` of the coefficient group) | For (i), the algebraic form, for an arbitrary pairing in place of the Hilbert symbol. For a field `F`, a commutative group scheme `T` over `F` with `hT : IsSplitTorus T.toGrp`, a commutative group `A`, an integral bilinear form `D` on the cocharacter lattice and a bimultiplicative `h : Fˣ →* Fˣ →* A`, with the extension `TorusSymbol.Extension hT D h` of row C5, in `Covering/BrylinskiDeligne/TorusCoverCentre`, namespace `Langlands.GroupScheme.TorusSymbol`: `commutatorPairing hT D h`, the pairing `C(x, z) = c_D(x, z) / c_D(z, x)` on `T(F)`, alternating and skew (`commutatorPairing_self`, `commutatorPairing_swap`), with `commutator_eq_inclusion_commutatorPairing` (the commutator of two elements of the extension is the image of `C` at their projections); `mem_center_iff`, `center_eq_comap_ker` and `map_center_eq_ker`: the centre is the preimage of the left kernel of `C`, and its image in `T(F)` is that kernel; `commutatorPairing_cocharacterPoint`, under `hswap : h b a = (h a b)⁻¹` for all `a, b`: `C(y(a), z(b)) = h(a, b)^{D(y, z) + D(z, y)}`. In the same module, namespace `Langlands.Covering.BrylinskiDeligne`, under three hypotheses on `h` and a natural number `n`, namely `hswap`, `hker` (for every `a`, `h(a, b) = 1` for all `b` exactly when `a` is an n-th power) and `hroot` (for every divisor `d` of `n`, every unit `u` with `u^d = 1` is an `(n/d)`-th power): `ker_commutatorPairing_eq`, the left kernel of `C` is `cocharacterValueSubgroup` (row D2) of `congruenceLattice (D + D.flip) n`, and `center_eq_comap_cocharacterValueSubgroup`, the centre is its preimage. The hypothesis `hroot` does not follow from `hswap` and `hker`, and the conclusion can fail without it even for a split torus of dimension one: over `F = ℝ` with `n = 4`, `D(y, z) = yz` on `ℤ` and `h` the quadratic sign pairing (`h(a, b) = −1` exactly when `a < 0` and `b < 0`), `h` is skew and its left kernel is the group of fourth powers, the commutator `h(a, b)^{2yz}` is trivial so the extension is commutative, while the congruence lattice is `2ℤ` and its cocharacter values are the positive reals; `hroot` fails at `d = 2`, `u = −1`. For a bisector `B : Bisector Q` of a quadratic form `Q` on the cocharacter lattice (extension `TorusSymbol.Extension hT B.form h`), `0 < n`, a primitive n-th root of unity `hζ : IsPrimitiveRoot ζ n` in `F` (which gives `hroot`, `exists_pow_div_eq_of_isPrimitiveRoot`), `hswap` and `hker`: `center_eq_comap_range_of_isPrimitiveRoot` and `map_center_eq_range_of_isPrimitiveRoot`, for every realization `R` (row D2) of `congruenceLattice (polarization Q) n`, the centre is the preimage of the image of `R` on rational points and the image of the centre is that image, and `center_eq_comap_range_congruenceTorus`, `map_center_eq_range_congruenceTorus` for `R = congruenceTorus hT n Q hn`; this is the form of Weissman 2009 Proposition 4.1. The lattice-theoretic step is `ker_eq_closure_congruenceLattice` (`Covering/BrylinskiDeligne/CongruenceRadical`): for a finite free `ℤ`-module `Y`, a commutative group `U`, maps `pt : Y → U →* P` additive in `y` whose values generate `P` (`hgen`), a pairing `h : U →* U →* A` and a pairing `C` on `P` with `C(pt y a, pt z b) = h(a, b)^{B(y, z)}` (`hC`), under `hker` (for every `a ∈ U`, `h(a, b) = 1` for all `b` exactly when `a` is an n-th power in `U`) and `hroot` (for every divisor `d` of `n`, every `u ∈ U` with `u^d = 1` is an `(n/d)`-th power in `U`), the left kernel of `C` is generated by the `pt y a` with `y` in `congruenceLattice B n`. The lattice `Y_{Q,n}` is also `cocharacterCongruenceLattice p Q n` of row D1, whose membership lemma `mem_cocharacterCongruenceLattice` is the test of Gan–Gao §3.4, `n ∣ B_Q(y, z)` for every cocharacter `z` (`Covering/BrylinskiDeligne/PinnedCongruenceLattice`). Not declared for (i): the case where `h` is the n-th Hilbert symbol. For `hilbertNormResiduePairing` (row A9), `hker` is the nondegeneracy of row A17, and `hswap` would follow from the Steinberg relation of row A11 and the law `c(a, b) c(b, a) = 1` of row A4′; rows A17 and A4′ are statements without a proof at this commit, and no declaration takes `h` to be a Hilbert symbol (row C5). For (ii), the cover-specific result: no declaration states a Lagrangian decomposition of `T/Z†(T)` for the cover of a split torus, or the maximal commutativity of the preimage of its factor `L`. Assertion (iii) is proved in one case, algebraically: `torusCover_maximalAbelian_iff` (`Covering/KazhdanPatterson/TorusRadical`), for the group of tuples `Fin r → U` over a commutative group `U` and the bicharacter `torusPairing H c` of a supplied pairing `H`, with no topology and no character of the coefficient group; it also says that every maximal commutative subgroup of the extension is such a preimage. The same module has `torusCover_center_eq`, the commutator-radical criterion for these tuples, the analogue of `center_eq_comap_ker`; both are described in the section below | (i): D, P for a pairing `h` under `hswap`, `hker` and `hroot`, or under `hswap`, `hker`, `0 < n` and a primitive n-th root of unity in `F` for the statements with `T_{Q,n}`; G for the Hilbert symbol; (ii): G; (iii): P in the case described |
| D3″ | Splitting of the cover over `K = G(𝒪)` in the tame case of Gan–Gao §4 (p. 207): `F` a p-adic field with ring of integers `𝒪` and residue field `κ`, and `p ∤ n`. Theorem 4.2 (§4.5, p. 211) is for the tame extension, whose degree is `n = #κˣ` (§4.2, p. 208): if `Y/Y^sc` is free or `η` takes values in `𝒪ˣ`, the algebraic residual extension splits, and hence so does the extension of `K`. The paragraphs after it (p. 211) obtain the cover of a degree `n` with `p ∤ n` as a push-out of the one of degree `#κˣ`, so that it splits under the same conditions, and more generally whenever `η` takes values in `𝒪ˣ · Fˣⁿ`; these conditions are sufficient and need not be necessary, and a splitting, when it exists, need not be unique. The example of §4.6 (pp. 211–212: `PGL₂`, `D = 0`, `n = 2`, `η` a uniformizer) is a cover that does not split over `K`; the assertion is therefore conditional on the cover data, not general for degree prime to the residue characteristic | none | G |
| D4 | The adelic cover and its splitting over the rational points. Brylinski–Deligne §§10.4–10.7 (pp. 70–72): for a global field `F`, a linear algebraic group `G` over `F` and a multiplicative K₂-torsor on `G`, a topological central extension of `G(𝔸)` by the group `μ` of roots of unity of `F`, canonically split over `G(F)` (10.4.3); the local extensions are put together by the weighted reciprocity map (10.4.1), `(ζ_v) ↦ ∏_v ζ_v^{[μ_v : μ]}` on `⊕_v μ_v`, where for a noncomplex place `μ_v` is the group of roots of unity of `F_v` and `[μ_v : μ]` the index of `μ` in it, and for a complex place `μ_v` is defined to be the trivial group, so that complex places contribute no factor; with Moore's exact sequence (10.4.2) (p. 70), and the extension is the inductive limit of the extensions over finite sets of places of §§10.5–10.7 (pp. 70–72). Gan–Gao §13.1 (pp. 243–244), for a number field `k` and `n` with `#μₙ(k) = n`, writes the fixed-degree form: the restricted product of the local covers of degree `n` with respect to the images of splittings `s_v : G(𝒪_v) → G̃_v` given at almost all finite places, modulo `{(ζ_v) ∈ ⊕_v μₙ(k_v) : ∏_v ζ_v = 1}`, a topological central extension of `G(𝔸)` by `μₙ(k)` with a splitting over `G(k)` | The group-theoretic construction, with no topology and no field. In `Covering/AdelicCover` (namespace `Langlands.Covering`), for an arbitrary index type `ι` (no finiteness, no `[Nonempty ι]`), group extensions `S i` of `G i` by `A i` with central kernels (`hS`), subgroups `L i ≤ E i` of which almost all meet the kernel trivially (`hL`), a commutative group `C` and homomorphisms `m i : A i →* C`: `AdelicCover S L hS m hL`, the restricted product `Πʳ i, [E i, L i]` pushed out along the product map `∏ᶠ i, m i (a i)` of its kernel (`restrictedKernelProd`); `adelicCoverExtension`, an extension of `RestrictedBase S L` (the restricted product of the `G i` relative to the images of the `L i`) by `C`, central by `adelicCoverExtension_central`; `adelicCoverOfRestricted` with `ker_adelicCoverOfRestricted` (its kernel is the image of the families of the kernel with product one, the product relation); `adelicCoverOfLocal i` (under `[DecidableEq ι]`), with `adelicCoverOfLocal_inl` (it is `m i` on `A i`), `adelicCoverOfLocal_injective` (when `m i` is injective) and `adelicCoverOfLocal_commute` (images at distinct indices commute). The rational lift: for a group extension `S₀` of `G₀` by `K₀`, homomorphisms `φ i : E₀ →* E i` with `hφ` (`φ i e ∈ L i` for almost all `i`), homomorphisms `h i : K₀ →* A i` with `hφh` (`φ i` restricts to `h i` on the kernel) and the product formula `hprod` (`∏ᶠ i, m i (h i x) = 1` for every `x : K₀`), `adelicCoverRationalLift : G₀ →* AdelicCover S L hS m hL`, through which the diagonal homomorphism of `E₀` factors, with `adelicCoverRationalLift_unique`, `adelicCoverExtension_rightHom_comp_rationalLift` (for homomorphisms `ψ i : G₀ →* G i` covered by the `φ i`, the lift lies over the diagonal `restrictedDiagonal` of the `ψ i`) and `adelicCoverRationalLift_injective` (when the `ψ i` are jointly injective). The restricted product of extensions it is built from: `restrictedProductExtension`, `restrictedKernelProd`, `restrictedDiagonal` (`GroupTheory/ExtensionRestrictedProduct`, namespace `Langlands.GroupTheory`). The maps `m i` stand for the weighted reciprocity map (10.4.1) of Brylinski–Deligne or for the identity maps of Gan–Gao §13.1, and `hprod` for the product formula of row A21, but no declaration supplies them. Not declared: the local covers of a split torus or of a split reductive group with data `(Q, 𝓔, φ)`, the splittings `s_v` over `G(𝒪_v)`, the topology, and the verification of `hL`, `hφ`, `hφh` and `hprod` for them; for the linear groups see the section below | D, P for the abstract construction; G for a split torus or split reductive group |

## E. The modified root datum and the dual group

| # | Source assertion | Lean declaration | Status |
|---|---|---|---|
| E1 | `n_α = n / gcd(n, Q(α∨))`, the modified coroots `n_α α∨` and roots `α / n_α`, and their pairing (Gan–Gao §5.1, pp. 212–213; Weissman 2014 §1.3, pp. 94–95) | For a root datum `P` with cocharacter module `Y`, a quadratic form `Q` on `Y` and an integer `n`: `corootScale` (`n_α`), `scaledCoroot` (`n_α α∨`); `corootScale_pos` for `0 < n`; `corootScale_reflectionPerm` when `Q` is invariant under the coreflection used; `degree_dvd_polarBilin_scaledCoroot` (`n ∣ B_Q(n_α α∨, y)`) for `0 < n` and `Q` invariant under the coreflection of `α`. For a submodule `L` with `n ∣ B_Q(y, α∨)` on `L`, under the same two hypotheses: `dividedRoot` (`α / n_α` as a functional on `L`), `sub_dividedRoot_smul_scaledCoroot` (the reflection formula `y − (α/n_α)(y) · n_α α∨ = s_α(y)`), and `dividedRoot_scaledCoroot` (value `2` on `n_α α∨`, assuming `n_α α∨ ∈ L`); `Covering/Dual/CorootScale`. On the lattice `congruenceLattice Q.polarBilin n` (the lattice `Y_{Q,n}` of row D1), for `hn : 0 < n` and `hQ`, that `Q` is invariant under every coreflection of `P`: `modifiedRoot P Q n hn hQ i`, `α / n_α` as an element of the integral dual of the lattice, `modifiedCoroot P Q n hn hQ i`, `n_α α∨` as an element of the lattice (`coe_modifiedCoroot`), and `modifiedRoot_modifiedCoroot_self` (value `2`); `Covering/Dual/ModifiedRootDatum` | D, P |
| E2 | These form a root datum on `Y_{Q,n}` and its dual lattice (Weissman 2014 §1.3, Construction 1.3, pp. 94–95, with the simple roots and coroots; Gan–Gao §5.1, p. 213, with all roots and coroots, citing earlier work for the assertion), with the same Weyl group; neither source states the identification of the Weyl groups as a numbered result | For a root datum `P : RootDatum ι X Y` of Mathlib with `[Finite ι]`, `[P.IsReduced]` and `[Module.Finite ℤ Y]`, a quadratic form `Q` on `Y`, `hn : 0 < n` and `hQ` (as in E1): `modifiedRootDatum P Q n hn hQ`, a `RootDatum ι` whose cocharacter module is `congruenceLattice Q.polarBilin n` and whose character module is its integral dual `Dual ℤ (congruenceLattice Q.polarBilin n)` (the source's dual lattice in `X ⊗ ℚ`, identified with the integral dual), with root `modifiedRoot` and coroot `modifiedCoroot` at every index (`modifiedRootDatum_root`, `modifiedRootDatum_coroot`), the reflection permutation of `P` (`modifiedRootDatum_reflectionPerm`), reduced (instance `modifiedRootDatum_isReduced`), and Cartan entries related by `n_i ⟨α_i / n_i, n_j α_j∨⟩ = n_j ⟨α_i, α_j∨⟩` (`corootScale_mul_modifiedRootDatum_pairing`); for a base `b : P.Base`, `modifiedBase P Q n hn hQ b`, a base of the modified datum with the same support (`modifiedBase_support`); `Covering/Dual/ModifiedRootDatum`. The Weyl group, under the same hypotheses: `modifiedWeylGroupEquiv P Q n hn hQ : P.weylGroup ≃* (modifiedRootDatum P Q n hn hQ).weylGroup`, which sends the reflection at each index to the reflection at the same index (`modifiedWeylGroupEquiv_ofIdx`) and is compatible with the cocharacter actions through the inclusion of the lattice (`congruenceLatticeInclusion_modifiedWeylGroupEquiv`); more generally `quadraticAut P Q`, the automorphisms of `P` preserving `Q`, maps injectively to the automorphisms of the modified datum (`modifiedAutHom`, `modifiedAutHom_injective`); `Covering/Dual/ModifiedWeylGroup` | D, P |
| E3 | The dual group as the pinned split group of the dual root datum, and its centre | none | G |

## F. The L-group of a cover of a split group

| # | Source assertion | Lean declaration | Status |
|---|---|---|---|
| F1 | The first extension: the cocycle `h(a, b)^{Q(y)}` with values in characters of `Y_{Q,n}` modulo a sublattice, its order-two and parity properties (Gan–Gao §5.2, pp. 213–214) | `FirstTwistData A L`: a commutative group `A`, a `ℤ`-module `L`, a degree `n > 0`, a quadratic form `Q` on `L` with `n ∣ B_Q(x, y)` for all `x, y`, a submodule `M` with `n ∣ Q` on `M`, and a bimultiplicative pairing `A × A → ℂˣ` with `n`-th powers trivial. `FirstTwistData.c₁` (the cocycle with values in characters of `L/M`), `c₁_sq`, `c₁_eq_one_of_odd` (for odd `n`), `FirstTwistData.Extension`; the extension is commutative when the pairing is skew (`extensionCommGroup`); `Covering/Dual/FirstTwist`. `FirstTwistData.QuotientExtension R` for a subgroup `R` of `A`, under two further hypotheses: the pairing is trivial on `R × R`, and the pairing is skew; `FirstTwistQuotient` | D, P |
| F2 | The second extension: the dual of an abelian extension and its pull-back along a homomorphism to characters (Gan–Gao §5.2, (5.1)–(5.2), pp. 214–215; §13.2, p. 244) | The general operation only: for a supplied extension `1 → B → E → D → 1` of commutative groups, `dualExtension` (the sequence of `ℂˣ`-valued characters; `Covering/Dual/CharacterExactSequence`); for a group `A` and a homomorphism `κ : A → Hom(B, ℂˣ)`, `characterPullback` and `secondTwist S κ`, an extension of `A` by `Hom(D, ℂˣ)`; `secondTwistOfPairing` for `κ` given by a bimultiplicative pairing `B × A → ℂˣ`; `Covering/Dual/SecondTwist`. The module has no degree `n`. The sequence (5.1) of Gan–Gao, which is built from the cover data, and its local (`B = A = Fˣ/Fˣⁿ`, Hilbert symbol) and global (§13.2) specializations are not declared | D |
| F3 | The Baer sum of the two extensions, the resulting extension of the Weil group by the dual group, its distinguished splittings, and the global form | none in `Covering/Dual/` | G |

Recorded hypotheses. F1 and F2 are algebraic and have different hypotheses,
listed in their rows: F1 carries the degree `n` and its divisibility
conditions, F2 carries none. No local or global field enters their
declarations; the base group stands for `Fˣ/Fˣⁿ` locally and for a quotient of
the idèle group globally. In the source, §5 of Gan–Gao is for a split group
over a local field `F` and data `(Q, 𝓔, φ, n)` with `#μₙ(F) = n` (§5.1,
p. 212), and §13.2 for the adelic cover of §13.1, over a number field `k`
with `#μₙ(k) = n` (p. 243).

## Related declarations in the Kazhdan–Patterson directory

`Langlands/Covering/KazhdanPatterson/` (namespace `Langlands.KazhdanPatterson`)
holds a separate development of the covers of `SL_{r+1}` and `GL_r` in matrix
coordinates. Besides the two declarations cited in rows A4 and C9, the
following modules of that directory treat themes of the rows marked G above.
The matrix applications in `TypeASteinberg`, `SteinbergPushout`,
`HilbertPushoutCovers`, `CoverCenter`, `NonarchimedeanCoverTopology` and
`AdelicSteinbergSplitting` concern `SL_{r+1}` and `GL_r` only. Two of these
modules also contain general lemmas, in the namespace
`Langlands.CentralTwoCocycle`, on a central two-cocycle
`σ : CentralTwoCocycle G A` (a normalized two-cocycle with trivial
coefficient action) on an arbitrary group `G` with values in an arbitrary
commutative group `A`, with no field and no matrix group: in
`SteinbergPushout` the kernel lemmas `kernelCoefficient`,
`inl_kernelCoefficient`, `ker_projection_le_center` and `ker_projection_pow`,
and in `CoverCenter` the commutator formula `commutator_of_commute` and the
centre test `mem_center_iff_centralCommutatorCharacter`, with
`centralCommutatorCharacter` and `right_mem_center`; the entries of the two
modules describe them. `Torus`, `TorusCover` and `TorusRadical` concern the Kazhdan–Patterson pairing on `r`-tuples of a
commutative group, the torus pairing of `GL_r`. Three modules are not tied
to type A and take an arbitrary family of groups and local cocycles, with no
field and no matrix group: `AdelicCocycle` constructs the restricted-product
cover, `AdelicTopology` its topology, and `AdelicRationalSplitting` the
algebraic descent of a restricted family of local lifts along a supplied
group quotient. `AdelicSteinbergSplitting` applies `AdelicCocycle` and
`AdelicRationalSplitting` to the special linear group; it uses no topology.
Each entry lists what its declarations take as inputs and as hypotheses.
The directory contains further modules that this section does not describe,
among them `AdelicDiagonal`, `AdelicSteinbergLevels`, `AdelicKPPullback`
and `AdelicTameLevels`, which carry the adelic construction to `GL_r`:
`steinbergAdelicKPRationalSplitting` (`AdelicTameLevels`) is a homomorphism
from `GeneralLinear r F` to the extension of an assembled product cocycle,
defined under hypotheses that include the coefficient condition `hcoeff`,
the reciprocity law `hrec` and the injectivity `hTor`.

- `TypeASteinberg`, for every field `F` and every `r`: `TypeARoot m`, the
  ordered pairs of distinct indices in `Fin m`; `typeASteinbergData r`, an
  instance of the presentation data of row B1 on `TypeARoot (r + 1)`, of rank
  one exactly when `r = 1`; `TypeASteinbergGroup r F`, its Steinberg group;
  `typeASteinbergProjection r F`, the homomorphism to
  `SpecialLinearGroup (Fin (r + 1)) F` that sends the generator of the root
  `(i, j)` with parameter `t` to the transvection, with
  `typeASteinbergProjection_surjective`; and `typeATorusQuotientProjection`,
  through which it factors (`typeASteinbergProjection_eq_comp`) and which is
  defined on the quotient by the torus defects. The module does not prove that
  `typeATorusQuotientProjection` is injective (the presentation, row B6) or
  that the kernel of `typeASteinbergProjection` is central.
- `SteinbergPushout`. General part, for `σ : CentralTwoCocycle G A` with
  `G` any group and `A` any commutative group: `kernelCoefficient σ`, the
  homomorphism from the kernel of the projection of the extension to `A`
  given by the coefficient coordinate, with `inl_kernelCoefficient` (the
  inclusion of `A` sends it back to the kernel element);
  `ker_projection_le_center`, that the kernel of the projection lies in the
  centre of the extension; and `ker_projection_pow`, that for a natural number
  `n` with `a ^ n = 1` for all `a : A` every element of that kernel has `n`-th
  power one. Special linear part. Hypotheses: `hc`, that the kernel of
  `typeASteinbergProjection r F` lies in the centre of the Steinberg group,
  and a supplied homomorphism `ρ` from that kernel to a commutative group `A`.
  `steinbergPushoutCocycle hc ρ` is the cocycle on
  `SpecialLinearGroup (Fin (r + 1)) F` with values in `A` obtained from a
  section of the projection by pushing its factor set along `ρ`. With further
  inputs `n` with `(n : F) ≠ 0`, the hypothesis `a ^ n = 1` for all `a : A`, a
  supplied bimultiplicative `H : Fˣ →* Fˣ →* A` and an integer `c`,
  `steinbergKPCocycle` is a cocycle on `GeneralLinear r F`, and
  `steinbergKPCocycle_equiv` identifies its extension with that of
  `kpPullbackCocycle (steinbergPushoutCocycle hc ρ) H c`, the pull-back along
  the embedding `g ↦ diag(g, (det g)⁻¹)` multiplied by
  `H(det g, det h)^(c + 1)` (module `Pullback`). `steinbergKPCocycle_diagonal`
  has two more hypotheses, `ρ` of the torus defect of every simple root at
  `(x, y)` equal to `(H x y)⁻¹`, and `(H x y)⁻¹ (H y x)⁻¹ = 1`; it gives the
  value `torusPairing H c t u = ∏_{i<j} H(tᵢ, uⱼ) · H(∏ tᵢ, ∏ uᵢ)^c` on
  diagonal matrices.
- `HilbertPushoutCovers`: the same construction with `A = rootsOfUnity n F`,
  for an arbitrary field `F`. Hypotheses: `[NeZero n]`; `hζ`, that a
  primitive `n`-th root of unity exists in `F`; a supplied bimultiplicative pairing
  `H : Fˣ →* Fˣ →* rootsOfUnity n F` with `H a b = 1` whenever `a + b = 1`.
  This `H` is an input: it is not the Hilbert symbol of a local field defined
  from the Artin map (row A9), and no local field occurs. Two further
  hypotheses: `hc`, the centrality of the kernel of `typeASteinbergProjection`,
  and a supplied multiplicative equivalence `k` of that kernel with
  `MilnorK2 F` in rank `r + 2` (`milnorKPCocycle`) or with
  `SymplecticSteinbergK2 F` in rank one (`symplecticKPCocycle`). Their
  existence is the conclusion of Matsumoto's theorem in type A (row B11); at
  the commit read `hc` and `k` occur only as hypotheses, and no declaration
  proves the one or constructs the other. Under the additional hypotheses that `k` sends each symbol to the torus defect at one
  root and that `H a b · H b a = 1`, `milnorKPCocycle_diagonal` gives the
  value `torusPairing H c t u` on diagonal matrices, and
  `symplecticKPCocycle_apply` gives `H(det g, det h)^c` on `GeneralLinear 1 F`.
  `card_kp_projection_fiber`: every fibre of the projection of the extension
  of `GeneralLinear r F` by `rootsOfUnity n F` defined by a cocycle has `n`
  elements, under the same hypotheses on `n`.
- `Torus`, `TorusCover`: for commutative groups `U` and `A`, a supplied
  bimultiplicative `H : U →* U →* A` and an integer `c`, the pairing
  `torusPairing H c` above on tuples `Fin r → U`, the extension `TorusCover H c`
  of the group of tuples by `A` that it defines, and its commutator
  `torusCover_commutator` with values `torusCommutatorPairing H c t s =
  torusPairing H c t s / torusPairing H c s t`. Under the hypothesis
  `H b a = (H a b)⁻¹`, `torusCommutatorPairing_eq` gives
  `H(∏ tᵢ, ∏ sᵢ)^(2c + 1) / ∏ᵢ H(tᵢ, sᵢ)`.
- `TorusRadical`, in the same generality. `torusCover_center_eq`: the centre
  of `TorusCover H c` is the preimage of `torusRadical H c`, the kernel of the
  commutator pairing. `torusCover_maximalAbelian_iff`: the maximal commutative
  subgroups of `TorusCover H c` are exactly the preimages of the subgroups of
  `Fin r → U` maximal among those on which the commutator pairing is trivial.
  Neither has a hypothesis on `H`. `torusCover_center_eq` is the
  commutator-radical criterion for the centre; it is not assertion (i) of row
  D3′, which identifies the centre with the preimage of the image of
  `T_{Q,n}(F)`, and which `TorusCoverCentre` declares for a split torus and
  a pairing under hypotheses (row D3′). `torusCover_maximalAbelian_iff` is
  assertion (iii) of row D3′ for the bicharacter `torusPairing H c`, without
  the topology and the coefficient character of Kazhdan–Patterson §0.3. No
  field, Hilbert symbol, lattice `Y_{Q,n}`, isogeny or Lagrangian
  decomposition occurs in the module.
  `torusCover_mem_center_iff_powers` has two hypotheses: `H b a = (H a b)⁻¹`
  for all `a, b`, and, for a natural number `e`, that the left radical of `H`
  is the group of `e`-th powers (`H u a = 1` for all `a` exactly when `u` is
  an `e`-th power). Its conclusion: an element of `TorusCover H c` over the
  tuple `t` is central exactly when, for every index `i`, the element
  `(∏ⱼ tⱼ)^(2c + 1) / tᵢ` of `U` is an `e`-th power. The condition is on these
  elements, not on the coordinates `tᵢ` themselves.
- `CoverCenter`. General part, for `σ : CentralTwoCocycle G A` with `G` any
  group and `A` any commutative group: `commutator_of_commute`, that for
  elements `x`, `y` of the extension whose images `x̄`, `ȳ` commute in `G` the
  commutator `⁅x, y⁆` is the image of `σ(x̄, ȳ) / σ(ȳ, x̄)`;
  `centralCommutatorCharacter σ z`, for `z` in the centre of `G`, the
  homomorphism `g ↦ σ(z, g) / σ(g, z)` from `G` to `A`; `right_mem_center`,
  that a central element of the extension lies over a central element of `G`;
  and `mem_center_iff_centralCommutatorCharacter`, that an element over a
  central element `z` of `G` is central exactly when
  `centralCommutatorCharacter σ z` is trivial. General linear part, for a
  field `F`: `character_eq_one_of_diagonal`, that for a natural number `e`
  with `(e : F) ≠ 0` a homomorphism `GeneralLinear r F →* A` into a group with
  `a ^ e = 1` for all `a` that is trivial on the diagonal matrices is trivial.
  For a cocycle `σ` on `GeneralLinear r F` with values in `A`
  whose restriction to diagonal matrices is `torusPairing H c` (a hypothesis),
  `scalarCommutatorCharacter_diagonal` gives the value
  `torusCommutatorPairing H c (fun _ => a) t` of the character
  `centralCommutatorCharacter` of the scalar matrix `a` on the diagonal
  matrix of `t`, and `scalarLift_mem_center_iff` (with `e`, `(e : F) ≠ 0` and `a ^ e = 1` for all
  `a : A`) says that an element over the scalar matrix `a` is central exactly
  when the constant tuple `a` lies in `torusRadical H c`, and,
  with `0 < r`, `H b a = (H a b)⁻¹`, a natural number `e` with `(e : F) ≠ 0`,
  `a ^ e = 1` for all `a : A`, and the left radical of `H` equal to the `e`-th
  powers, `cover_mem_center_iff_scalar_power` says that an element of the
  extension is central exactly when it lies over a scalar matrix `a` with
  `a^(r − 1 + 2rc)` an `e`-th power.
- `NonarchimedeanCoverTopology`: for a nonarchimedean local field `F`
  (`[Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`), natural numbers `r` and `n` with
  `[NeZero n]`, the hypothesis `hζ` that `F` has a primitive `n`-th root of
  unity, a supplied cocycle `σ` on `SpecialLinearGroup (Fin (r + 1)) F` with
  values in `rootsOfUnity n F`, a supplied
  `H : Fˣ →* Fˣ →* rootsOfUnity n F` and `c : ℤ`, a supplied
  `S : OpenSubgroup (SpecialLinearGroup (Fin (r + 1)) F)` and a homomorphism
  `s : S →* σ.Extension` with `hs`, that `s u` lies over `u` for every
  `u : S` (a splitting of `σ` over the open subgroup `S`, assumed, not
  constructed), `nonarchimedeanKPTopology` is a topology on the
  extension of `kpPullbackCocycle σ H c`; with it the extension is a
  topological group, Hausdorff, locally compact and totally disconnected, and
  its projection to `GeneralLinear r F` is a local homeomorphism. The module
  does not take `σ` or `H` from a Hilbert symbol.
- `AdelicCocycle`, `AdelicTopology`, for an arbitrary family of groups: an
  index type `ι`, groups `G i` with subgroups `K i`, a commutative group `A`
  and `D : RestrictedProductCocycleData K A` (central local cocycles
  `D.localCocycle i` on `G i` with values in `A`, each trivial on
  `K i × K i`). For every `ι`: `cocycle`, the product cocycle (the finite
  product over `i` of the local values) on the restricted product
  `Πʳ i, [G i, K i]`; `liftedLevel i`, the image of `K i` under the section of
  the `i`-th local extension; `coverMap`, a homomorphism from the restricted
  product of the local extensions with respect to the lifted levels
  (`RestrictedLocalCovers`) to the extension of `cocycle`, with central kernel
  (`ker_coverMap_le_center`); and, under `[DecidableEq ι]`, the injective
  homomorphism `localEmbedding i` of each local extension into the extension
  of `cocycle`. Under `[Nonempty ι]` only: `coverMap_surjective` and
  `quotientCoverEquiv`, the extension as the quotient by the kernel of
  `coverMap` (the central families of product one). For an empty `ι` and
  nontrivial `A` the restricted product and its quotient are trivial while
  the extension is isomorphic to `A`, so the hypothesis cannot be dropped.
  The declarations of `AdelicTopology` take supplied topologies on the local
  extensions, and their further hypotheses differ:
  - `baseCoordinates_isLocalHomeomorph`, for every `ι`, with topologies on
    the `G i`, `hπ`, that every local projection is a local homeomorphism,
    and `hOpen`, that the lifted level is open for almost all `i`: the
    componentwise projection of `RestrictedLocalCovers` is a local
    homeomorphism.
  - `adelicTopology` and `quotientCoverHomeomorph` take only the local
    topologies and `[Nonempty ι]`: the topology on the extension induced
    through `quotientCoverEquiv` by the quotient topology, and the resulting
    homeomorphism between the quotient and the extension.
  - The remaining theorems take `[Nonempty ι]`, the hypothesis that every
    local extension is a topological group, and `hOpen`:
    `adelic_isTopologicalGroup` and `coverMap_isOpenQuotientMap` with nothing
    more; `adelicProjection_isLocalHomeomorph` with topologies on the `G i`
    and `hπ`; `adelic_t2Space` with topologies on the `G i`, `hπ` and
    Hausdorff local extensions; `adelic_locallyCompactSpace` with locally
    compact local extensions and `hCompact`, that the lifted level is compact
    for almost all `i`; `continuous_localEmbedding`, with `[DecidableEq ι]`
    (each local extension maps continuously into the adelic one).
- `AdelicRationalSplitting`: algebraic descent for arbitrary groups, with no
  topology and no `[Nonempty ι]`. Inputs: `D` as above and groups `W`, `Q`.
  For homomorphisms `f i : W →* (D.localCocycle i).Extension`,
  `levelDomain f` is the subgroup of the `w` with `f i w` in the lifted level
  for almost all `i`, and `eventually_liftedLevel_of_generators` reduces this
  condition to a generating set of `W`; under `hf`, that every `w`
  satisfies it, `restrictedLift f hf : W →* RestrictedLocalCovers` is the
  resulting homomorphism. For homomorphisms `q : W →* Q`,
  `d : Q →* Πʳ i, [G i, K i]` and `f : W →* RestrictedLocalCovers`:
  `ker_le_ker_coverMap_comp`, under `hproj` (`baseCoordinates ∘ f = d ∘ q`),
  a set `S` generating the kernel of `q`, and `hrec`, that for every `w ∈ S`
  the product over `i` of the coefficients of the components of `f w` is
  one, says that the kernel of `q` lies in the kernel of `coverMap ∘ f`.
  `diagonalLift q f hq hker`, for `q` surjective (`hq`) and `hker`, that the
  kernel of `q` lies in the kernel of `coverMap ∘ f`, is the induced
  homomorphism `Q →* D.cocycle.Extension`: `diagonalLift_apply_projection`
  (it sends `q w` to `coverMap (f w)`), `projection_diagonalLift` (under
  `hproj` it lies over `d`) and `diagonalLift_injective` (under `hproj` and
  the injectivity of `d`).
- `AdelicSteinbergSplitting`: the application of `AdelicRationalSplitting`
  to the special linear group, a conditional counterpart of part of row D4,
  with no topology. Inputs, with `F`, `A` and the `E i` in one universe: a
  field `F`, fields `E i` with homomorphisms `f i : F →+* E i`, cocycle data
  `D` on the groups `SpecialLinearGroup (Fin (r + 1)) (E i)` with subgroups
  `K i`, and homomorphisms `g i` from `TypeASteinbergGroup r F` to the local
  extensions. The `g i` are inputs of the descent; for one field `E` and the
  cocycle `steinbergPushoutCocycle hc ρ` over `E`,
  `steinbergFieldPushoutMap` is a homomorphism of this kind lying over the
  map induced by `f`, under the centrality hypothesis `hc` for `E`.
  Hypotheses: `hlevel`, that for every root generator the image under `g i`
  lies in the lifted level for almost all `i`; `hf`, that `g i x` lies over
  the image under `f i` of the projection of `x` to
  `SpecialLinearGroup (Fin (r + 1)) F`; `hTor`, that
  `typeATorusQuotientProjection r F` is injective (the presentation of
  assertion (i) of row B6, which has no declaration and occurs in the
  directory only as a hypothesis); and `hrec`, that for every root `α` and all `a, b : Fˣ` the
  product over `i` of the coefficients of `g i` at the torus defect of
  `(α, a, b)` is one (the reciprocity law, as a hypothesis). Under these,
  `steinbergAdelicRationalLift`, the `diagonalLift` of the restricted lift
  `steinbergAdelicRestrictedLift` along the surjective Steinberg projection,
  is a homomorphism from `SpecialLinearGroup (Fin (r + 1)) F` to the
  extension of the product cocycle whose component at `i` lies over the map
  induced by `f i` (`steinbergAdelicRationalLift_right_apply`). In the source
  an actual adelic cover is constructed and its splitting over `G(F)` is
  deduced from the reciprocity law of the Hilbert symbols, quoted there in
  Moore's form (Brylinski–Deligne §10.4, (10.4.1)–(10.4.3), p. 70, with the
  construction of §§10.5–10.7, pp. 70–72); the conditional algebraic lift
  compares with part of that construction: reciprocity enters as the
  hypothesis `hrec`, the presentation as `hTor`, the local lifts `g i` are
  inputs, and no topology is involved.

None of these is stated for a split reductive group with data `(Q, 𝓔, φ)`
(`AdelicCocycle`, `AdelicTopology` and `AdelicRationalSplitting` take
arbitrary groups and local cocycles). Rows C8, D3 and D3′ (ii) have no
declaration, and no declaration identifies a cover of this directory with
one of them. Rows D3′ (i) and D4 have declarations only for an abstract
pairing and abstract local extensions (`TorusCoverCentre`, `AdelicCover`),
and no declaration relates those to the covers of this directory.

## What the rows do not say

A row of status D or P names declarations whose module was read; it does not
assert that the declaration is the source's theorem in full generality beyond
the description in the row. A row of status G reports a search of the modules
listed above and of `Langlands/KTheory/`, `Langlands/Covering/BrylinskiDeligne/`,
`Langlands/Covering/Dual/` and `Langlands/Covering/AdelicCover` at the commit
read; for the claims of rows A4 and A4′ about theorems of the Library, all of
`Langlands/` was searched. Elsewhere a declaration under another name is not
excluded.
