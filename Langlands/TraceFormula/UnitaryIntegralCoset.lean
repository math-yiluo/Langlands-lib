import Langlands.TraceFormula.IntegralCentralizerCoset
import Langlands.Shimura.Unitary.Similitude

/-!
# The integral coset condition on a unitary group

Let `F` be a commutative ring, `O` a local subring of `F`, and `σ` a `k`-linear algebra
anti-involution of `M_n(F)` squaring to the identity, over a commutative ring `k`, with unitary
group `U` (the application is to involutions of the second kind). For `γ ∈ U ∩ GL_n(O)`
whose characteristic polynomial over `O` is separable, every `x ∈ U` with `x⁻¹ γ x` in
`U ∩ GL_n(O)` lies in `U_γ (U ∩ GL_n(O))`, provided that `σ` preserves `GL_n(O)` and that every
`σ`-fixed element of `Z(γ) ∩ GL_n(O)` is a norm `σ(w) w` with `w ∈ Z(γ) ∩ GL_n(O)`.
See `UnitaryIntegralCoset.md`.
-/

namespace Langlands.TraceFormula

open Langlands.Shimura Langlands.GeneralLinearGroup

variable {k F : Type*} [CommRing k] [CommRing F] [Algebra k F] {n : ℕ}
variable (σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) F)) (O : Subring F)

/-- The integral points `U ∩ GL_n(O)` of the unitary group `U` of `σ`, as a subgroup of `U`. -/
def unitaryIntegralSubgroup : Subgroup σ.unitary :=
  (integralSubgroup (Fin n) O).comap σ.unitary.subtype

theorem mem_unitaryIntegralSubgroup (x : σ.unitary) :
    x ∈ unitaryIntegralSubgroup σ O ↔
      (x : Matrix.GeneralLinearGroup (Fin n) F) ∈ integralSubgroup (Fin n) O :=
  Iff.rfl

variable {σ}

/-- A unitary unit satisfies `σ(x) = x⁻¹`. -/
theorem units_eq_inv_of_mem_unitary {x : (Matrix (Fin n) (Fin n) F)ˣ} (hx : x ∈ σ.unitary) :
    σ.units x = x⁻¹ := by
  have h : x = σ.inverseUnits x := hx
  have h' : σ.inverseUnits x = (σ.units x)⁻¹ := by
    change σ.units x⁻¹ = (σ.units x)⁻¹
    exact σ.units_inv x
  rw [h'] at h
  nth_rewrite 2 [h]
  rw [inv_inv]

/-- A unit with `σ(x) = x⁻¹` is unitary. -/
theorem mem_unitary_of_units_eq_inv {x : (Matrix (Fin n) (Fin n) F)ˣ}
    (hx : σ.units x = x⁻¹) : x ∈ σ.unitary := by
  change x = σ.inverseUnits x
  change x = σ.units x⁻¹
  rw [σ.units_inv, hx, inv_inv]

/-- If `γ` is unitary, `σ` maps the centralizer of `γ` in `GL_n(F)` to itself. -/
theorem units_mem_twistedCentralizer {γ c : (Matrix (Fin n) (Fin n) F)ˣ} (hγ : γ ∈ σ.unitary)
    (hc : c ∈ twistedCentralizer (MonoidHom.id _) γ) :
    σ.units c ∈ twistedCentralizer (MonoidHom.id _) γ := by
  rw [mem_twistedCentralizer, MonoidHom.id_apply] at hc ⊢
  have h := congrArg σ.units hc
  rw [σ.units_mul, σ.units_mul, σ.units_inv, units_eq_inv_of_mem_unitary hγ] at h
  -- `h : σ c * γ⁻¹ * (σ c)⁻¹ = γ⁻¹`
  have h' := congrArg (·⁻¹) h
  simp only [mul_inv_rev, inv_inv] at h'
  -- `h' : σ c * γ * (σ c)⁻¹ = γ`
  calc (σ.units c)⁻¹ * γ * σ.units c
      = (σ.units c)⁻¹ * (σ.units c * γ * (σ.units c)⁻¹) * σ.units c := by
        rw [mul_assoc (σ.units c)] at h'; rw [mul_assoc (σ.units c), h']
    _ = γ := by group

variable [IsLocalRing O]

/-- **The integral coset condition on a unitary group.** Let `γ ∈ U ∩ GL_n(O)` have separable
characteristic polynomial over `O`. Suppose `σ` maps `GL_n(O)` to itself and every `σ`-fixed
`u ∈ Z(γ) ∩ GL_n(O)` is `σ(w) w` for some `w ∈ Z(γ) ∩ GL_n(O)`. Then every `x ∈ U` with
`x⁻¹ γ x ∈ U ∩ GL_n(O)` is `c k` with `c ∈ U_γ` and `k ∈ U ∩ GL_n(O)`. -/
theorem isTwistedCosetCondition_unitaryIntegral {γ : σ.unitary}
    (hγ : (γ : Matrix.GeneralLinearGroup (Fin n) F) ∈ integralSubgroup (Fin n) O)
    (hs : (integralMatrixOf O ((γ : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) hγ.1).charpoly.Separable)
    (hσ : ∀ g ∈ integralSubgroup (Fin n) O, σ.units g ∈ integralSubgroup (Fin n) O)
    (hnorm : ∀ u ∈ twistedCentralizer (MonoidHom.id _) (γ : Matrix.GeneralLinearGroup (Fin n) F),
      u ∈ integralSubgroup (Fin n) O → σ.units u = u →
      ∃ w ∈ twistedCentralizer (MonoidHom.id _) (γ : Matrix.GeneralLinearGroup (Fin n) F),
        w ∈ integralSubgroup (Fin n) O ∧ u = σ.units w * w) :
    IsTwistedCosetCondition (MonoidHom.id σ.unitary) γ
      (unitaryIntegralSubgroup σ O : Set σ.unitary) := by
  intro x hx
  set K := integralSubgroup (Fin n) O
  set Z := twistedCentralizer (MonoidHom.id (Matrix.GeneralLinearGroup (Fin n) F))
    (γ : Matrix.GeneralLinearGroup (Fin n) F)
  have hxK : (x : Matrix.GeneralLinearGroup (Fin n) F)⁻¹ * γ *
      (MonoidHom.id _ (x : Matrix.GeneralLinearGroup (Fin n) F)) ∈ K := hx
  obtain ⟨c, hcZ, k₀, hk₀, hxck⟩ := isTwistedCosetCondition_integral O hγ hs _ hxK
  have hxU := units_eq_inv_of_mem_unitary x.property
  -- `σ(c) c = σ(k₀)⁻¹ k₀⁻¹`
  have hu : σ.units c * c = (σ.units k₀)⁻¹ * k₀⁻¹ := by
    rw [hxck, σ.units_mul, mul_inv_rev] at hxU
    calc σ.units c * c = (σ.units k₀)⁻¹ * (σ.units k₀ * σ.units c) * c := by group
      _ = (σ.units k₀)⁻¹ * (k₀⁻¹ * c⁻¹) * c := by rw [hxU]
      _ = (σ.units k₀)⁻¹ * k₀⁻¹ := by group
  have huK : σ.units c * c ∈ K := by
    rw [hu]; exact K.mul_mem (K.inv_mem (hσ k₀ hk₀)) (K.inv_mem hk₀)
  have huZ : σ.units c * c ∈ Z :=
    Z.mul_mem (units_mem_twistedCentralizer γ.property hcZ) hcZ
  have hufix : σ.units (σ.units c * c) = σ.units c * c := by
    rw [σ.units_mul, σ.units_units]
  obtain ⟨w, hwZ, hwK, hw⟩ := hnorm _ huZ huK hufix
  -- `c' = c w⁻¹` is unitary and centralizes `γ`
  have hc'Z : c * w⁻¹ ∈ Z := Z.mul_mem hcZ (Z.inv_mem hwZ)
  have hc'U : c * w⁻¹ ∈ σ.unitary := by
    apply mem_unitary_of_units_eq_inv
    rw [σ.units_mul, σ.units_inv, mul_inv_rev, inv_inv]
    calc (σ.units w)⁻¹ * σ.units c
        = (σ.units w)⁻¹ * (σ.units c * c) * c⁻¹ := by group
      _ = (σ.units w)⁻¹ * (σ.units w * w) * c⁻¹ := by rw [hw]
      _ = w * c⁻¹ := by group
  let c' : σ.unitary := ⟨c * w⁻¹, hc'U⟩
  have hc'mem : c' ∈ twistedCentralizer (MonoidHom.id σ.unitary) γ := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply]
    apply Subtype.ext
    have h := hc'Z
    rw [mem_twistedCentralizer, MonoidHom.id_apply] at h
    simpa [c'] using h
  refine ⟨c', hc'mem, c'⁻¹ * x, ?_, by group⟩
  change ((c'⁻¹ * x : σ.unitary) : Matrix.GeneralLinearGroup (Fin n) F) ∈ K
  have hval : ((c'⁻¹ * x : σ.unitary) : Matrix.GeneralLinearGroup (Fin n) F) = w * k₀ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, c']
    rw [hxck]
    group
  rw [hval]
  exact K.mul_mem hwK hk₀

end Langlands.TraceFormula
