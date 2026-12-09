# The integral coset condition on a unitary group

The module `Langlands.TraceFormula.UnitaryIntegralCoset` carries the integral coset
condition from `GL_n` to the unitary group of a `k`-linear algebra anti-involution of `M_n(F)`
squaring to the identity. The intended application is to involutions of the second kind, but
nothing in the file uses how `σ` acts on the centre: matrix transpose over `k = F`, which fixes
the centre, is also allowed.

## Setting

`k` and `F` are commutative rings with `F` a `k`-algebra, `σ` is an
`AlgebraInvolution k (Matrix (Fin n) (Fin n) F)` (a `k`-linear algebra anti-involution squaring
to the identity), `U = σ.unitary` is its unitary group, the units `x` with `x = σ(x)⁻¹`, and
`O` is a subring of `F`. `σ.units` is the map `x ↦ σ(x)` on units; it reverses products.

- `unitaryIntegralSubgroup σ O` is the subgroup `U ∩ GL_n(O)` of `U`: the preimage of the
  Library subgroup `integralSubgroup (Fin n) O` (the matrices with entries in `O` whose
  inverse has entries in `O`) under the inclusion `U → GL_n(F)`.
  `mem_unitaryIntegralSubgroup` unfolds membership.
- `units_eq_inv_of_mem_unitary` and `mem_unitary_of_units_eq_inv` say that a unit `x` lies
  in `U` exactly when `σ(x) = x⁻¹`.
- `units_mem_twistedCentralizer`: for `γ ∈ U`, `σ` maps the centralizer `Z(γ)` of `γ` in
  `GL_n(F)` (the Library's `twistedCentralizer (MonoidHom.id _) γ`) into itself. Applying `σ`
  to `c⁻¹ γ c = γ` gives `σ(c) γ⁻¹ σ(c)⁻¹ = γ⁻¹`, and inverting gives
  `σ(c)⁻¹ γ σ(c) = γ`.

## The theorem

`isTwistedCosetCondition_unitaryIntegral` assumes that `O` is a local ring and that `γ ∈ U`
satisfies:

- `hγ`: `γ ∈ GL_n(O)`;
- `hs`: the characteristic polynomial of `γ`, as a matrix over `O`, is separable;
- `hσ`: `σ` maps `GL_n(O)` into itself;
- `hnorm`: every `u ∈ Z(γ) ∩ GL_n(O)` with `σ(u) = u` equals `σ(w) w` for some
  `w ∈ Z(γ) ∩ GL_n(O)`.

It concludes `IsTwistedCosetCondition (MonoidHom.id U) γ (U ∩ GL_n(O))`: every `x ∈ U` with
`x⁻¹ γ x ∈ U ∩ GL_n(O)` is `c k` with `c ∈ U` centralizing `γ` and `k ∈ U ∩ GL_n(O)`. This is
the statement `{x ∈ U : x⁻¹ γ x ∈ K_U} = U_γ K_U` used when the orbital integral of the unit
element of the Hecke algebra of `U` is computed at a place where `γ` is integral with unit
discriminant.

## Proof

The proof starts from the Library theorem `isTwistedCosetCondition_integral`, the same
statement for `GL_n(F)` and `GL_n(O)` under `hγ` and `hs`, and corrects the `GL_n` coset
decomposition into a unitary one.

1. Seen in `GL_n(F)`, `x⁻¹ γ x ∈ GL_n(O)`, so `isTwistedCosetCondition_integral` writes
   `x = c k₀` with `c ∈ Z(γ)` and `k₀ ∈ GL_n(O)`.
2. Since `x ∈ U`, `σ(k₀) σ(c) = σ(x) = x⁻¹ = k₀⁻¹ c⁻¹`, hence
   `u := σ(c) c = σ(k₀)⁻¹ k₀⁻¹`. By `hσ` the element `u` lies in `GL_n(O)`; by
   `units_mem_twistedCentralizer` it lies in `Z(γ)`; and `σ(u) = σ(c) σ(σ(c)) = u`.
3. By `hnorm`, `u = σ(w) w` with `w ∈ Z(γ) ∩ GL_n(O)`.
4. The element `c' = c w⁻¹` centralizes `γ`, and it is unitary:
   `σ(c w⁻¹) = σ(w)⁻¹ σ(c) = σ(w)⁻¹ u c⁻¹ = w c⁻¹ = (c w⁻¹)⁻¹`.
5. Then `x = c' (c'⁻¹ x)`, where `c'⁻¹ x = w c⁻¹ c k₀ = w k₀` lies in `GL_n(O)` and in `U`,
   so in `U ∩ GL_n(O)`.

## The norm hypothesis

Beyond the hypotheses `hγ` and `hs` of the `GL_n` statement, the theorem uses two further
hypotheses: `hσ`, that `σ` preserves `GL_n(O)`, and `hnorm`, the integral norm condition on
the centralizer. This file assumes both and proves them in no case. Step 2 shows where `hnorm`
comes from: the defect `σ(c) c` of the `GL_n` decomposition is a `σ`-fixed integral unit of
the centralizer, and the decomposition can be made unitary when that defect is a norm
`σ(w) w` of an integral unit of the centralizer.

`hnorm` quantifies over `Z(γ) ∩ GL_n(O)` for the given subring `O`, and it can fail for a
local subring `O` that is not the valuation ring of `F`, even when the centralizer algebra is
unramified over its fixed part. Take `k = ℚ₃`, `F = ℚ₃(i)` with `i² = -1`, `O = ℤ₃`, `σ` the
conjugate transpose and `γ = diag(1, -1)`: then `Z(γ) ∩ GL₂(O)` is the diagonal group
`(ℤ₃^×)²`, on which `σ` acts trivially, so `hnorm` asks that `diag(-1, 1)` be a square of a
diagonal `ℤ₃`-unit, and `-1` is not a square modulo `3`.

The following specialization is the one used at good places. Let `F` be a nonarchimedean
local field with valuation ring `O`, let `σ` restrict to an automorphism `c` of order two of
`F` with `F` unramified over the fixed field `F₀` (an involution of the second kind for an
unramified quadratic extension `F/F₀`), and let `γ ∈ U ∩ GL_n(O)` have characteristic
polynomial `χ` separable over `O`, so that its discriminant is a unit of `O`.

1. The eigenvalues of `γ` are distinct, so its centralizer in `M_n(F)` is the commutative
   algebra `L = F[γ] ≅ F[X]/(χ)`, a product of fields `L_i`. It is stable under `σ` because
   `σ(γ) = γ⁻¹`, and `σ` acts on it as a ring automorphism of order two extending `c`.
2. The ring `O[γ] ≅ O[X]/(χ)` is finite étale over `O` because the discriminant of `χ` is a
   unit, so it is a product of the rings of integers `O_{L_i}` and each `L_i` is unramified
   over `F`. The ring `L ∩ M_n(O)` is finite over `O` and contains `O[γ]`, so it is integral
   over `O[γ]` and equals it, `O[γ]` being integrally closed in `L`. Hence
   `Z(γ) ∩ GL_n(O) = (∏ O_{L_i})^× = ∏ O_{L_i}^×`.
3. `σ` permutes the factors `L_i`. For a pair `L_i, L_j` exchanged by `σ`, the `σ`-fixed units
   of `O_{L_i} × O_{L_j}` are the pairs `(a, σ(a))`, and `(a, σ(a)) = σ(w) w` for `w = (a, 1)`.
4. A factor `L_i` stable under `σ` contains `F`, on which `σ` is `c`, so `σ` is an automorphism
   of order two of `L_i`. Since `L_i/F` and `F/F₀` are unramified, so is `L_i` over its fixed
   field `L_i^σ`. For an unramified Galois extension of local fields with finite residue
   fields the norm maps the units onto the units: the cokernel on units is the cokernel of the
   norm of the residue field extension, and the norm of an extension of finite fields is
   surjective (Serre, *Local Fields*, Chapter V, §2, Proposition 3 b), its Corollary and
   Remark 1, `serre-1979-local-fields`, printed p. 82). So every `σ`-fixed unit of `O_{L_i}`,
   a unit of `O_{L_i^σ}`, is `σ(w) w` with `w ∈ O_{L_i}^×`.

Together, every `σ`-fixed element of `Z(γ) ∩ GL_n(O)` is a norm `σ(w) w` with
`w ∈ Z(γ) ∩ GL_n(O)`, which is `hnorm`. If `σ` also preserves `M_n(O)`, as the adjoint
involution `x ↦ J⁻¹ c(x)ᵀ J` of a hermitian form with matrix `J ∈ GL_n(O)` does, then `hσ`
holds as well, since `σ(x⁻¹) = σ(x)⁻¹`.

## Origin

The equality `{x : x⁻¹ γ x ∈ K} = G_γ K` for integral `γ` with unit discriminant is the
standard input for computing orbital integrals of unit elements of unramified Hecke algebras
at good places in comparisons of trace formulas. The unitary statement here is derived for
the Library from the `GL_n` theorem `isTwistedCosetCondition_integral` by the correction
argument above; the norm hypothesis is stated explicitly instead of being deduced from
ramification conditions.

See [the `GL_n` coset condition](IntegralCentralizerCoset.md) and
[the coset condition](UnitTwistedOrbitalCoset.md).
