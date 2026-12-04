# Orbital integrals concentrated on one double coset

This module evaluates orbital integrals under a rigidity hypothesis: every
conjugator `x` with `x⁻¹ γ x` in the support set `S` lies in one double coset
`T g₀ K` of the centralizer `T` of `γ` and a compact open subgroup `K`. The
rigidity is an assumption of the theorems (`hrigid`) and is not proved here.
Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.2 (printed
p. 187), compute the orbital integrals of their tests in this way from their
Lemma 2 (proved in A.5, p. 189). In the Library the hypothesis is verified
for the scalar-congruence window `ζ Fˣ K_a` of the auxiliary construction
(`rigid_supportSet` in `Langlands.BaseChange.AuxiliaryLocalRigidity`, used
through `Langlands.BaseChange.AuxiliaryMatchingAssembly`), not for the set
printed in A.2. The page of `AuxiliaryMatchingAssembly` compares the two. The
argument is internal: it combines the Library's quotient mass formula for
compact-open double cosets with the definition of the (weighted) orbital
integral as a Bochner integral over the left quotient.

Let `G` be a second-countable, locally compact, Hausdorff topological group
with left Haar measure `μG`, let `H` be a closed subgroup with left and right
invariant Haar measure `μH`, and let `ν` be a quotient measure on `H \ G`
compatible with `μG / μH` (`IsCompatible`). Let `K` be a compact open
subgroup and `g ∈ G`.

## Statements

* `mk_mem_compactOpenDoubleCoset_iff`: the coset of `x` lies in the part of
  `H \ G` attached to the double coset `H g K` exactly when
  `x = h g k` with `h ∈ H` and `k ∈ K`.
* `integral_doubleCoset_indicator`: if `Φ : H \ G → ℂ` equals a constant `c`
  on the cosets of `H g K` and zero elsewhere, then `Φ` is `ν`-integrable and
  its integral is `c · μG(K) / μH({h ∈ H | g⁻¹ h g ∈ K})`, the quotient being
  taken in extended nonnegative reals and converted with `toReal`.
* `weightedOrbitalIntegral_eq_of_rigid`: let `T` be the centralizer of `γ`,
  let `ω : G → Circle` be a character trivial on `T` and on `K`, and let
  `φ` vanish off a set `S`. Suppose `g₀⁻¹ γ g₀` is a point at which `φ` is
  unchanged under conjugation by `K`, and every `x` with `x⁻¹ γ x ∈ S` has the
  form `t g₀ k` with `t ∈ T` and `k ∈ K`. Then the weighted orbital integral
  of `φ` at `γ` equals
  `ω(g₀) φ(g₀⁻¹ γ g₀) μG(K) / μT({t ∈ T | g₀⁻¹ t g₀ ∈ K})`.
  The hypothesis `g₀⁻¹ γ g₀ ∈ S` is not needed.
* `orbitalIntegral_eq_of_rigid`: the same evaluation without weight for the
  ordinary orbital integral, together with integrability of the orbit
  integrand on `T \ G`.
* `weightedOrbitalIntegral_eq_zero_of_forall` and
  `orbitalIntegral_eq_zero_of_forall`: both integrals vanish when `φ`
  vanishes at every conjugate `x⁻¹ γ x`.

## Proof

For the double coset, membership of the coset of `x` in
`compactOpenDoubleCoset H K (H g K)` is translated through
`leftQuotientMap_mem_compactOpenDoubleCoset` and `DoubleCoset.eq`. The
function `Φ` is then the indicator of this open set with value `c`. Its mass
is `μG(K) / μH({h | g⁻¹ h g ∈ K})` by
`IsCompatible.measure_compactOpenDoubleCoset`. The numerator is finite since
`K` is compact, and the denominator is positive since the set is an open
neighbourhood of `1` in `H` and `μH` is a Haar measure. So the indicator is
integrable, and `integral_indicator_const` gives the value.

In the rigid case, for `t ∈ T` and `k ∈ K` the conjugate
`(t g₀ k)⁻¹ γ (t g₀ k)` equals `k⁻¹ (g₀⁻¹ γ g₀) k`, at which `φ` takes the
value `φ(g₀⁻¹ γ g₀)`, and `ω(t g₀ k) = ω(g₀)`. Outside `T g₀ K` the
conjugate is not in `S` by the rigidity hypothesis, so `φ` vanishes there.
Hence the orbit integrand (`weightedOrbitFunction_mk`,
`twistedOrbitFunction_mk`) is the indicator of the image of `T g₀ K` with the
constant value above, and the first statement applies with `H = T`, which is
closed by `isClosed_twistedCentralizer`. The vanishing statements hold because
the orbit integrand is identically zero.
