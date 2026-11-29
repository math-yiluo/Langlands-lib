# Spectral expansion of `tr R(f)` on `L²([GL_n])` for a test function cuspidal at one place (statement)

The module defines the proposition
`Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionStatement`. It does not prove
it.

Let `E` be a number field, `G = GL_n` over `E`, and `L²([G])` the Library's canonical space of
square-integrable functions on `[G] = A_G G(E) \ G(𝔸_E)`. The proposition says that there is a
family `P j`, `j : J`, of irreducible closed invariant subspaces of the cuspidal subspace of
`L²([G])` with two properties.

- *Expansion.* Let `f` be a test function on `G(𝔸_E)` and `u` a finite place such that every
  two-sided translate of `f`, read as a function of the component at `u`, has vanishing constant
  terms. If `R(f)` is trace class on `L²([G])`, then its compression to every `P j` is trace
  class, and the traces of the compressions have sum `tr R(f)`.
- *Strong multiplicity one.* If at every finite place `p` outside a finite set the subspaces
  `P j` and `P k` both contain nonzero vectors fixed by `GL_n(O_p)`, and the Hecke algebra of
  `GL_n(O_p)` acts on these fixed vectors of both subspaces by one character, then `j = k`.

The first property is the spectral side of the simple trace formula for a test function with a
cuspidal local factor (Deligne–Kazhdan–Vignéras, §B.1.a–b; Getz–Hahn, Lemma 16.4.2). The second
is the combination of the strong multiplicity one theorem and the multiplicity one theorem for
`GL_n`. The two are stated for one family `P`, so that a term of the expansion is identified by
its Hecke characters at almost all places.

## Notation from the Library

- `E : Type` is a number field and `n : ℕ`. `GLₙ` is a local notation for
  `GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)`. The module installs local
  instances `IsAffine` and `Smooth` for it. `hG : IsConnectedReductive GLₙ` is a hypothesis of
  the statement. The statement also assumes, as an instance argument, that `G(E_v)` is totally
  disconnected for every finite place `v`; the Library's smooth representations and Hecke
  algebras of `G(E_v)` need it.
- `AdelicGroupPoints E GLₙ` is `G(𝔸_E)` and `PlaceGroupPoints E GLₙ (.inr v)` is `G(E_v)` for a
  finite place `v`. `ofPlace E GLₙ (.inr v) : G(E_v) →* G(𝔸_E)` is the inclusion at the place
  `v`, written `ι_v` below. `FiniteCompletion E v` is `E_v`.
- `localGLEquiv E n (.inr v) : G(E_v) ≃* GL_n(E_v)` identifies the points of `GLₙ` with
  invertible matrices, `GL_n(E_v) = GeneralLinear n (FiniteCompletion E v)`.
  `glIntegralSubgroup E n v` is the subgroup `GL_n(O_v)` of `G(E_v)`.
- `RestrictionSplitCentre.canonicalMeasure E GLₙ` is the measure of the canonical quotient
  `[G] = A_G G(E) \ G(𝔸_E)`, where `A_G` is the group of positive real points of the chosen
  split component of the Weil restriction of `G` to `ℚ`. `L²([G])` is
  `Lp ℂ 2 (canonicalMeasure E GLₙ)`.
- `R = RestrictionSplitCentre.canonicalL2RightAction E GLₙ centralSplitTorusCharacter hG` is the
  right regular representation of `G(𝔸_E)` on `L²([G])`. `Rloc v = R.comp (ofPlace E GLₙ (.inr v))`
  is its restriction to `G(E_v)`.
- `RestrictionSplitCentre.canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter
  parabolicDynamic hG` is the cuspidal subspace `L²_cusp([G])`: the classes whose constant terms
  along every proper rational parabolic subgroup vanish almost everywhere
  (`Langlands/Automorphic/GroupSchemeRestrictionCanonicalCuspidalL2.lean`). The arguments
  `centralSplitTorusCharacter` and `parabolicDynamic` are theorems of the Library that the
  constructions take as parameters.
- `Langlands.Analysis.IsIrreducibleSubrepresentation R V` says that `V` is a nonzero closed
  `R`-invariant subspace whose only closed `R`-invariant subspaces are `0` and `V`.
- `IsAdelicTestFunction E GLₙ f` is the Library's notion of a smooth compactly supported test
  function on `G(𝔸_E)`.
- `HasVanishingConstantTerms φ` (`Langlands/BaseChange/CuspForm.lean`), for a function `φ` on
  `GL_n(F)`, concerns every proper standard block parabolic subgroup `P = M U` of `GL_n(F)`
  (block shape with at least two blocks) and every Haar measure on `U`. For each such pair,
  every function `u ↦ φ(x u y)` on `U` is integrable with integral `0`.
- `canonicalIntegratedAction E GLₙ hG f hf`
  (`Langlands/TraceFormula/DivisionAlgebraSimpleTraceComparisonStatement.lean`) is the operator
  `R(f) = ∫ f(g) R(g) dg` on `L²([G])`, for `Measure.haar` on `G(𝔸_E)` and an integrable `f`.
- `IsTraceClass` and `operatorTrace` are the Library's trace-class predicate and trace. For a
  complete subspace `W`, the compression of an operator `B` to `W` is
  `W.orthogonalProjectionOnto ∘L B ∘L W.subtypeL`.
- `smoothPart (Rloc p)` is the representation of `G(E_p)` on the smooth vectors of `Rloc p`,
  the vectors of `L²([G])` fixed by an open subgroup of `G(E_p)`.
  `fixedVectors (smoothPart (Rloc p)) K` is its subspace of `K`-fixed vectors.
- For a Haar measure `μ` on `G(E_p)` and a compact open subgroup `K`,
  `Hecke.HeckeAlgebra.Corner μ K hK` is the Hecke algebra of `K`-bi-invariant functions with
  convolution for `μ`, and `Hecke.cornerAction μ ρ hρ K hK` is its action on the `K`-fixed
  vectors of a smooth representation `ρ`.

## Statement

For every number field `E`, every `n`, and every `hG`, there are a type `J : Type`, a family
`P : J → Submodule ℂ L²([G])` and proofs that every `P j` is complete, such that the following
four conclusions hold.

1. *Irreducibility.* Every `P j` is an irreducible subrepresentation of `R`
   (`IsIrreducibleSubrepresentation R (P j)`).
2. *Cuspidality.* Every `P j` is contained in `L²_cusp([G])`.
3. *Expansion.* Let `f : G(𝔸_E) → ℂ` satisfy `IsAdelicTestFunction E GLₙ f`, and let `u` be a
   finite place such that for all `x, y ∈ G(𝔸_E)` the function

   `g ↦ f (x · ι_u(g) · y)`, `g ∈ GL_n(E_u)`,

   has vanishing constant terms. Here `g` is read in `G(E_u)` through `(localGLEquiv E n
   (.inr u)).symm`. Let `hf` be a proof that `f` is integrable for `Measure.haar`, and assume
   that `R(f) = canonicalIntegratedAction E GLₙ hG f hf` is trace class. Then:
   - for every `j`, the compression `RPf j` of `R(f)` to `P j` is trace class;
   - `HasSum (fun j => operatorTrace (RPf j)) (operatorTrace R(f))`.
4. *Strong multiplicity one.* Let `U v` be open subgroups of the `G(E_v)`, compact, with
   `(U v).toSubgroup = glIntegralSubgroup E n v` for every finite place `v`. Let `μp v` be Haar
   measures on the `G(E_v)`, let `j k : J`, and let `T` be a finite set of finite places.
   Suppose that for every `p ∉ T` there is an algebra homomorphism
   `χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ` such that:
   - some nonzero `U p`-fixed smooth vector of `Rloc p` lies in `P j`;
   - some nonzero `U p`-fixed smooth vector of `Rloc p` lies in `P k`;
   - for every `h` in the Hecke algebra and every `U p`-fixed smooth vector `x` of `Rloc p`
     that lies in `P j` or in `P k`, `cornerAction h x = χ h • x`.

   Then `j = k`.

Mathlib's `HasSum` is the unconditional sum over the index type `J`, which is not assumed
countable or finite. In conclusion 4 the character `χ` may depend on `p`, and nothing is assumed
at the places of `T` or at the infinite places.

### Remarks on the formulation

- *The family.* The statement does not say that the `P j` span `L²_cusp([G])`. Conclusion 3 is
  the only consequence of the decomposition of the cuspidal spectrum that it records.
  Conclusion 4, applied to `j` and `k` with `P j = P k`, shows that such indices are equal when
  the common subspace satisfies the unramified hypotheses; the statement does not assert
  injectivity of `P` in general.
- *The cuspidal hypothesis on `f`.* It is a condition on all two-sided adelic translates of `f`
  at the single place `u`. For a product function `f = f_u ⊗ f^u` it holds when `f_u` has
  vanishing constant terms, because that condition is stable under translation on both sides.
- *The trace-class hypothesis.* The statement does not assert that `R(f)` is trace class. It is
  a hypothesis of conclusion 3.
- *The Hecke algebra.* The Hecke algebra `Corner (μp p) (U p)` and its action depend on the Haar
  measure `μp p` through the convolution. Changing the measure rescales the functions and
  preserves the hypothesis of conclusion 4, with a correspondingly changed `χ`.
- *Rank one.* For `n = 1` there is no block shape with at least two blocks, so the hypothesis
  on `f` at `u` is empty, and `G` has no proper parabolic subgroup, so the cuspidality
  condition is empty as well. The quotient `[G]` is compact, the irreducible closed invariant
  subspaces are the lines of the characters of `A_G Eˣ \ 𝔸_Eˣ`, and conclusion 4 says that such
  a character is determined by its values at the uniformizers of almost all places.

## Why it is true

Write `S = L²_cusp([G])`.

1. *Decomposition of the cuspidal spectrum.* By the theorem of Gelfand and Piatetski-Shapiro
   (Getz–Hahn, Theorem 9.1.2 and Corollary 9.1.3), `S` is a closed invariant subspace and is the
   Hilbert sum of irreducible closed invariant subspaces. Take `J` to be the set of the
   summands of one such decomposition and `P j` the summand `j`. Conclusions 1 and 2 hold by
   construction, and the family `P` is injective.
2. *Cuspidal image.* Let `f` and `u` be as in conclusion 3, and let `Q` be a proper parabolic
   subgroup of `G` over `E` with unipotent radical `N`. Then `Q` is conjugate under `G(E)` to a
   standard block parabolic subgroup, so it is enough to consider standard `Q`. The radical
   factors as `N(𝔸_E) = N(E_u) × N(𝔸_E^u)`, with product Haar measure. For `x, y ∈ G(𝔸_E)`,

   `∫_{N(𝔸_E)} f(x n y) dn = ∫_{N(𝔸_E^u)} ( ∫_{N(E_u)} f(x · ι_u(n_u) · n^u y) dn_u ) dn^u = 0`,

   because the inner integral is a constant term of the function `g ↦ f(x · ι_u(g) · n^u y)`.
   The function `f` is continuous with compact support, so Fubini's theorem applies. By the
   unfolding of Getz–Hahn, Lemma 16.4.2, this vanishing implies that `R(f)` maps `L²([G])` into
   `S`.
3. *Reduction to `S`.* The operator `R(f)` is trace class with range in the closed subspace
   `S`. Hence its compression `B` to `S` is trace class and `tr B = tr R(f)`.
4. *Sum over the summands.* Since `S` is the Hilbert sum of the `P j`, the compressions of `B`
   to the `P j` are trace class and their traces have sum `tr B`. As `P j ≤ S`, the compression
   of `B` to `P j` is the compression of `R(f)` to `P j`. This gives conclusion 3.
5. *Strong multiplicity one.* Let `j`, `k`, `T` and the characters `χ` be as in conclusion 4.
   The irreducible unitary representations `P j` and `P k` of `G(𝔸_E)` factor as restricted
   tensor products of irreducible unitary representations of the local groups, because these
   groups are of type I (Getz–Hahn, Theorem 3.10.2 and Theorems 5.7.1, 5.7.2). For `p ∉ T`, the
   hypothesis says that the local components at `p` of `P j` and `P k` have nonzero
   `GL_n(O_p)`-fixed vectors, on which the Hecke algebra acts by the same character. An
   irreducible unramified representation is determined by this character (Getz–Hahn,
   Proposition 7.1.2), so the local components at `p` are isomorphic. The subspaces `P j` and
   `P k` are the closures of the spaces of two cuspidal automorphic representations
   (Getz–Hahn, Theorem 9.7.3), whose local components are isomorphic at every finite place
   outside `T`. By the strong multiplicity one theorem (Jacquet–Shalika; Getz–Hahn,
   Theorem 11.7.2) the two representations are isomorphic. By the multiplicity one theorem
   (Shalika; Getz–Hahn, Theorem 11.4.3), `P j = P k`. Since `P` is injective, `j = k`.

### Relation to results in the Library

The Library contains the following results that correspond to steps of this argument. Except
for the last three, they are stated in a different model of `L²([G])`: the quotient
`PositiveRationalQuotient F G T i` by `G(F)` and the positive real points of a central split
torus `T`, with cuspidal subspace `fullAEL2CuspidalSubmodule`. The Library's
`RestrictionSplitCentre.canonicalL2Equiv` compares that model with the canonical one, and
`mem_canonicalFullAEL2CuspidalSubmodule_iff` matches the two cuspidal subspaces.

- Step 1: `groupSchemeFullAEL2CuspidalCompactness` proves that `R(f)` is compact on the cuspidal
  subspace for continuous compactly supported `f`, and `groupSchemeFullAEL2CuspidalDecomposition`
  derives the Hilbert sum decomposition into irreducible closed invariant subspaces.
- Step 2: `groupSchemeCuspidalImage` proves `GroupSchemeCuspidalImageStatement`: if
  `∫_{N_Q(𝔸)} f(x n y) dn = 0` for all proper rational parabolic subgroups `Q` and all `x, y`,
  then `R(f)` maps `L²([G])` into the cuspidal subspace.
- Step 5: `generalLinearCuspidalMultiplicityOne` proves
  `GeneralLinearCuspidalMultiplicityOneStatement`: isometrically equivalent irreducible closed
  invariant subspaces of the cuspidal subspace of `L²([GL_n])` coincide.
  `CuspidalStrongMultiplicityOneStatement` (`Langlands/Global/Factors`) states strong
  multiplicity one for cuspidal realizations.
- Steps 3 and 4, model-free: `hilbertSumTrace` (`Langlands/Analysis/HilbertSumTraceProof.lean`)
  proves `HilbertSumTraceStatement`, whose first part is step 3 and whose second part is step 4.
- Step 5, in the canonical model: `GeneralLinearCanonicalCuspidalSummandRealizationStatement`
  states that an irreducible closed invariant subspace of the canonical cuspidal subspace is the
  closure of the classes of the forms of a cuspidal realization.
  `GeneralLinearDiscreteCuspidalHeckeIsolationStatement` states, with the same Hecke form of
  the local condition as conclusion 4, that an irreducible closed invariant subspace of
  `L²([G])` with the Hecke characters of a cuspidal realization at almost all places is the
  closure of the classes of its forms. Its page
  `Langlands/Automorphic/GeneralLinearDiscreteCuspidalHeckeIsolationStatement.md` explains the
  equivalence between the Hecke form and the isomorphism of local components.

## Sources and provenance

- Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, in
  Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur un corps local*
  (1984), registered `bdkv-1984-representations-local-field` (printed page = PDF page − 4),
  §B.1.a–c, printed pp. 78–79 (PDF pp. 82–83). In §B.1.a the simple version of the trace
  formula is applied to `trace ρ(φ)` for a function `φ` with a supercuspidal component at one
  place. In §B.1.b the traces are written as sums over automorphic representations, with
  multiplicities. In §B.1.c the strong multiplicity one theorem for `GL(n, F)` is used: the sum
  has at most one term, of multiplicity `1`.
- Getz–Hahn, *An introduction to automorphic representations, with a view toward trace
  formulae*, Graduate Texts in Mathematics 300 (2024), registered
  `getz-hahn-2024-automorphic-representations`. Printed pages, with PDF pages:
  - Theorem 3.10.2, p. 97 (PDF p. 113), and Theorems 5.7.1, 5.7.2, p. 152 (PDF p. 167): type I
    property of the local groups and factorization of irreducible representations;
  - Proposition 7.1.2, p. 184 (PDF p. 197): an unramified representation is determined by its
    Hecke character;
  - Theorem 9.1.2 (Gelfand and Piatetski-Shapiro) and Corollary 9.1.3, p. 241 (PDF p. 253):
    `L²_cusp([G])` is closed, `R_cusp(f)` is of trace class for `f ∈ C_c^∞(A_G \ G(𝔸_F))`, and
    `L²_cusp([G])` is a Hilbert space direct sum of irreducible representations, each with
    finite multiplicity;
  - Theorem 9.7.3, pp. 265–266 (PDF pp. 277–278): cuspidal automorphic representations and the
    irreducible summands of `L²_cusp([G])`;
  - Theorem 11.4.3 (multiplicity one), p. 303 (PDF p. 314): an irreducible admissible
    representation of `GL_n(𝔸_F)` occurs with multiplicity at most one in `L²_cusp([GL_n])`;
  - Theorem 11.7.2 (strong multiplicity one), p. 309 (PDF p. 320): cuspidal automorphic
    representations `π`, `π'` of `GL_n(𝔸_F)` with `π^S ≅ π'^S` for a finite set `S` of places
    are isomorphic;
  - Definition 16.4.1 and Lemma 16.4.2, p. 430 (PDF p. 438): for `f = f_v ⊗ f^v` with `f_v`
    supercuspidal, `R(f)` has cuspidal image.
- Shalika, *The multiplicity one theorem for `GL_n`*, Ann. of Math. (2) 100 (1974), 171–193,
  registered `shalika-1974-multiplicity-one`, Theorem 5.5, p. 187: the multiplicity one theorem
  that Getz–Hahn cite for Theorem 11.4.3.

This is derived content. The proposition combines the results above in one statement about the
Library's canonical `L²([G])`. It differs from the sources in the following points.

- *Test functions.* Getz–Hahn take `f = f_v ⊗ f^v` on `A_G \ G(𝔸_F)` with `f_v` supercuspidal.
  Here `f` is any test function on `G(𝔸_E)`, not necessarily a product, and the cuspidality is
  the vanishing of the constant terms of all its translates at the place `u`, for the standard
  block parabolic subgroups of `GL_n(E_u)`. This is the condition that the unfolding in the
  proof of Lemma 16.4.2 uses.
- *Trace class.* In the sources the trace-class property is a conclusion, from Theorem 9.1.2 and
  the cuspidal image. Here it is a hypothesis of conclusion 3, for the operator on the whole of
  `L²([G])`.
- *The sum.* Deligne–Kazhdan–Vignéras write the trace as a sum over automorphic
  representations with their multiplicities. Here the sum is over the summands `P j` of a
  decomposition, and no multiplicity appears; by multiplicity one the two agree for `GL_n`.
- *Local condition.* Getz–Hahn's Theorem 11.7.2 assumes isomorphic local components outside a
  finite set of places. Conclusion 4 assumes equal Hecke characters on the vectors fixed by
  `GL_n(O_p)` at the finite places outside a finite set, and concludes the equality of the
  indices, which uses multiplicity one in addition.
