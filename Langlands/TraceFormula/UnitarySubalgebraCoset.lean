import Langlands.Algebra.ModuleFiniteUnitNorm
import Langlands.TraceFormula.UnitTwistedOrbitalCoset
import Langlands.Shimura.Unitary.Similitude

/-!
# The integral coset condition for the unitary group of an algebra with involution

Let `A` be a `k`-algebra with an involution `σ` (reversing products) and unitary group
`U = σ.unitary`, and let `R` be an `O`-subalgebra of `A` preserved by `σ`. For `γ ∈ U`, the
coset condition in `Aˣ` (every `x ∈ Aˣ` with `x⁻¹ γ x ∈ R^×` lies in `Z(γ) R^×`) descends to
`U` (every `x ∈ U` with `x⁻¹ γ x ∈ U ∩ R^×` lies in `U_γ (U ∩ R^×)`) when every `σ`-fixed
element of `Z(γ) ∩ R^×` is a norm `σ(w) w` from `Z(γ) ∩ R^×`
(`isTwistedCosetCondition_unitary_of_units`, stated for any `σ`-stable subgroup of `Aˣ`). Both
conditions are one inclusion, not an equality of sets. When `R` is preserved by `σ`, `O` is a
complete noetherian local ring with finite residue field, `R` is a finite `O`-module,
`R ∩ Z(γ)` is commutative, `σ` acts on the scalars through a ring automorphism `c` of `O` and
some `τ ∈ R ∩ Z(γ)` has `τ - σ(τ)` invertible in `R`, the norm condition holds
(`exists_norm_of_mem_subalgebraUnits`). Together with the coset condition in `Aˣ`, which
remains a hypothesis, this gives the unitary coset condition
(`isTwistedCosetCondition_unitary_subalgebraUnits`).
See `UnitarySubalgebraCoset.md`.
-/

namespace Langlands.Shimura.AlgebraInvolution

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (σ : AlgebraInvolution k A)

/-- A unitary unit satisfies `σ(x) = x⁻¹`. -/
theorem units_eq_inv_of_mem_unitary {x : Aˣ} (hx : x ∈ σ.unitary) : σ.units x = x⁻¹ := by
  have h : x = σ.inverseUnits x := hx
  have h' : σ.inverseUnits x = (σ.units x)⁻¹ := by
    change σ.units x⁻¹ = (σ.units x)⁻¹
    exact σ.units_inv x
  rw [h'] at h
  nth_rewrite 2 [h]
  rw [inv_inv]

/-- A unit with `σ(x) = x⁻¹` is unitary. -/
theorem mem_unitary_of_units_eq_inv {x : Aˣ} (hx : σ.units x = x⁻¹) : x ∈ σ.unitary := by
  change x = σ.inverseUnits x
  change x = σ.units x⁻¹
  rw [σ.units_inv, hx, inv_inv]

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.TraceFormula

open Langlands.Shimura Langlands.Algebra IsLocalRing

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {σ : AlgebraInvolution k A}

section Correction

/-- A unit centralizing `γ` commutes with `γ` in `A`. -/
theorem val_mul_eq_of_mem_twistedCentralizer {γ v : Aˣ}
    (hv : v ∈ twistedCentralizer (MonoidHom.id _) γ) : (γ : A) * v = v * γ := by
  rw [mem_twistedCentralizer, MonoidHom.id_apply] at hv
  have h : γ * v = v * γ := by
    calc γ * v = v * (v⁻¹ * γ * v) := by group
      _ = v * γ := by rw [hv]
  exact congrArg Units.val h

/-- If `γ` is unitary, `σ` maps the centralizer of `γ` in `Aˣ` to itself. -/
theorem units_mem_twistedCentralizer_of_mem_unitary {γ c : Aˣ} (hγ : γ ∈ σ.unitary)
    (hc : c ∈ twistedCentralizer (MonoidHom.id _) γ) :
    σ.units c ∈ twistedCentralizer (MonoidHom.id _) γ := by
  rw [mem_twistedCentralizer, MonoidHom.id_apply] at hc ⊢
  have h := congrArg σ.units hc
  rw [σ.units_mul, σ.units_mul, σ.units_inv, σ.units_eq_inv_of_mem_unitary hγ] at h
  have h' := congrArg (·⁻¹) h
  simp only [mul_inv_rev, inv_inv] at h'
  calc (σ.units c)⁻¹ * γ * σ.units c
      = (σ.units c)⁻¹ * (σ.units c * γ * (σ.units c)⁻¹) * σ.units c := by
        rw [mul_assoc (σ.units c)] at h'; rw [mul_assoc (σ.units c), h']
    _ = γ := by group

/-- **The unitary coset condition from the coset condition in `Aˣ`.** Let `K` be a subgroup of
`Aˣ` stable under `σ` and `γ ∈ U`. If every `x ∈ Aˣ` with `x⁻¹ γ x ∈ K` lies in `Z(γ) K`, and
every `σ`-fixed `u ∈ Z(γ) ∩ K` is `σ(w) w` for some `w ∈ Z(γ) ∩ K`, then every `x ∈ U` with
`x⁻¹ γ x ∈ U ∩ K` is `c k` with `c ∈ U_γ` and `k ∈ U ∩ K`. -/
theorem isTwistedCosetCondition_unitary_of_units {K : Subgroup Aˣ} {γ : σ.unitary}
    (hK : IsTwistedCosetCondition (MonoidHom.id Aˣ) (γ : Aˣ) (K : Set Aˣ))
    (hσ : ∀ g ∈ K, σ.units g ∈ K)
    (hnorm : ∀ u ∈ twistedCentralizer (MonoidHom.id Aˣ) (γ : Aˣ), u ∈ K → σ.units u = u →
      ∃ w ∈ twistedCentralizer (MonoidHom.id Aˣ) (γ : Aˣ), w ∈ K ∧ u = σ.units w * w) :
    IsTwistedCosetCondition (MonoidHom.id σ.unitary) γ
      ((K.comap σ.unitary.subtype : Subgroup σ.unitary) : Set σ.unitary) := by
  intro x hx
  set Z := twistedCentralizer (MonoidHom.id Aˣ) (γ : Aˣ)
  have hxK : (x : Aˣ)⁻¹ * γ * (MonoidHom.id _ (x : Aˣ)) ∈ K := hx
  obtain ⟨c, hcZ, k₀, hk₀, hxck⟩ := hK _ hxK
  have hxU := σ.units_eq_inv_of_mem_unitary x.property
  -- `σ(c) c = σ(k₀)⁻¹ k₀⁻¹`
  have hu : σ.units c * c = (σ.units k₀)⁻¹ * k₀⁻¹ := by
    rw [hxck, σ.units_mul, mul_inv_rev] at hxU
    calc σ.units c * c = (σ.units k₀)⁻¹ * (σ.units k₀ * σ.units c) * c := by group
      _ = (σ.units k₀)⁻¹ * (k₀⁻¹ * c⁻¹) * c := by rw [hxU]
      _ = (σ.units k₀)⁻¹ * k₀⁻¹ := by group
  have huK : σ.units c * c ∈ K := by
    rw [hu]; exact K.mul_mem (K.inv_mem (hσ k₀ hk₀)) (K.inv_mem hk₀)
  have huZ : σ.units c * c ∈ Z :=
    Z.mul_mem (units_mem_twistedCentralizer_of_mem_unitary γ.property hcZ) hcZ
  have hufix : σ.units (σ.units c * c) = σ.units c * c := by
    rw [σ.units_mul, σ.units_units]
  obtain ⟨w, hwZ, hwK, hw⟩ := hnorm _ huZ huK hufix
  -- `c' = c w⁻¹` is unitary and centralizes `γ`
  have hc'Z : c * w⁻¹ ∈ Z := Z.mul_mem hcZ (Z.inv_mem hwZ)
  have hc'U : c * w⁻¹ ∈ σ.unitary := by
    apply σ.mem_unitary_of_units_eq_inv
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
  change ((c'⁻¹ * x : σ.unitary) : Aˣ) ∈ K
  have hval : ((c'⁻¹ * x : σ.unitary) : Aˣ) = w * k₀ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, c']
    rw [hxck]
    group
  rw [hval]
  exact K.mul_mem hwK hk₀

end Correction

section Norm

variable {O : Type*} [CommRing O] [Algebra O A]

/-- The units `u` of `A` with `u` and `u⁻¹` in the subalgebra `R`. -/
def subalgebraUnits (R : Subalgebra O A) : Subgroup Aˣ :=
  R.toSubmonoid.units

theorem mem_subalgebraUnits {R : Subalgebra O A} {u : Aˣ} :
    u ∈ subalgebraUnits R ↔ (u : A) ∈ R ∧ ((u⁻¹ : Aˣ) : A) ∈ R :=
  Iff.rfl

/-- The integral centralizer `R ∩ Z(γ)`, as an `O`-subalgebra of `A`. -/
def subalgebraCentralizer (R : Subalgebra O A) (γ : A) : Subalgebra O A :=
  R ⊓ Subalgebra.centralizer O {γ}

variable {R : Subalgebra O A}

theorem mem_subalgebraCentralizer {γ x : A} :
    x ∈ subalgebraCentralizer R γ ↔ x ∈ R ∧ γ * x = x * γ := by
  change x ∈ R ∧ x ∈ Subalgebra.centralizer O {γ} ↔ _
  rw [Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]

variable (R) in
/-- The commutative ring structure on `R ∩ Z(γ)` when elements of `R` commuting with `γ`
commute with each other. -/
abbrev subalgebraCentralizerCommRing (γ : A)
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute γ x → Commute γ y → Commute x y) :
    CommRing (subalgebraCentralizer R γ) :=
  { (inferInstance : Ring (subalgebraCentralizer R γ)) with
    mul_comm := fun x y => Subtype.ext
      (hcomm _ (mem_subalgebraCentralizer.1 x.2).1 _ (mem_subalgebraCentralizer.1 y.2).1
        (mem_subalgebraCentralizer.1 x.2).2 (mem_subalgebraCentralizer.1 y.2).2).eq }

/-- Over a noetherian ring `O`, the integral centralizer of a finite `O`-subalgebra is a finite
`O`-module. -/
theorem moduleFinite_subalgebraCentralizer [IsNoetherianRing O] [Module.Finite O R] (γ : A) :
    Module.Finite O (subalgebraCentralizer R γ) :=
  have hle : subalgebraCentralizer R γ ≤ R := inf_le_left
  Module.Finite.of_injective (Subalgebra.inclusion hle).toLinearMap
    (Subalgebra.inclusion_injective hle)

variable {γ : Aˣ}

/-- If `σ` preserves `R` and `γ` is unitary, `σ` maps `R ∩ Z(γ)` to itself. -/
theorem map_mem_subalgebraCentralizer (hσR : ∀ x ∈ R, σ x ∈ R) (hγ : γ ∈ σ.unitary) {x : A}
    (hx : x ∈ subalgebraCentralizer R (γ : A)) : σ x ∈ subalgebraCentralizer R (γ : A) := by
  obtain ⟨hxR, hxγ⟩ := mem_subalgebraCentralizer.1 hx
  refine mem_subalgebraCentralizer.2 ⟨hσR x hxR, ?_⟩
  have hσγ : σ (γ : A) = ((γ⁻¹ : Aˣ) : A) := congrArg Units.val (σ.units_eq_inv_of_mem_unitary hγ)
  have h := congrArg σ hxγ
  rw [σ.apply_mul, σ.apply_mul, hσγ] at h
  calc (γ : A) * σ x = γ * (σ x * ((γ⁻¹ : Aˣ) : A)) * γ := by
        simp only [mul_assoc, Units.inv_mul, mul_one]
    _ = γ * (((γ⁻¹ : Aˣ) : A) * σ x) * γ := by rw [h]
    _ = σ x * γ := by rw [← mul_assoc, Units.mul_inv, one_mul]

/-- `σ` restricted to `R ∩ Z(γ)` for unitary `γ`, a ring automorphism when `R ∩ Z(γ)` is
commutative. -/
def subalgebraCentralizerInvolution
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute (γ : A) x → Commute (γ : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (hγ : γ ∈ σ.unitary) :
    subalgebraCentralizer R (γ : A) ≃+* subalgebraCentralizer R (γ : A) where
  toFun x := ⟨σ x, map_mem_subalgebraCentralizer hσR hγ x.2⟩
  invFun x := ⟨σ x, map_mem_subalgebraCentralizer hσR hγ x.2⟩
  left_inv x := Subtype.ext (σ.apply_apply _)
  right_inv x := Subtype.ext (σ.apply_apply _)
  map_mul' x y := Subtype.ext <| by
    change σ ((x : A) * y) = σ x * σ y
    rw [σ.apply_mul]
    have hx := mem_subalgebraCentralizer.1 (map_mem_subalgebraCentralizer hσR hγ x.2)
    have hy := mem_subalgebraCentralizer.1 (map_mem_subalgebraCentralizer hσR hγ y.2)
    exact (hcomm _ hy.1 _ hx.1 hy.2 hx.2).eq
  map_add' x y := Subtype.ext (σ.apply_add _ _)

theorem subalgebraCentralizerInvolution_apply
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute (γ : A) x → Commute (γ : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (hγ : γ ∈ σ.unitary) (x : subalgebraCentralizer R (γ : A)) :
    (subalgebraCentralizerInvolution hcomm hσR hγ x : A) = σ x :=
  rfl

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
  [Finite (ResidueField O)] [Module.Finite O R]

/-- **Norms in the integral centralizer.** Let `O` be a complete noetherian local ring with finite
residue field, `R` a finite `O`-subalgebra of `A` preserved by `σ`, `γ ∈ U` such that elements
of `R` commuting with `γ` commute with each other, `c` a ring automorphism of `O` with
`σ(a · 1) = c(a) · 1`, and `τ ∈ R ∩ Z(γ)` with `τ - σ(τ)` invertible in `R`. Then every
`σ`-fixed unit of `R ∩ Z(γ)` is `σ(w) w` for a unit `w` of `R ∩ Z(γ)`. -/
theorem isUnitNormSurjective_subalgebraCentralizer (hγ : γ ∈ σ.unitary)
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute (γ : A) x → Commute (γ : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (c : O ≃+* O)
    (hc : ∀ a : O, σ (algebraMap O A a) = algebraMap O A (c a))
    {τ d : A} (hτ : τ ∈ subalgebraCentralizer R (γ : A)) (hd : d ∈ R)
    (hτd : (τ - σ τ) * d = 1) (hdτ : d * (τ - σ τ) = 1) :
    letI := subalgebraCentralizerCommRing R (γ : A) hcomm
    IsUnitNormSurjective (subalgebraCentralizerInvolution hcomm hσR hγ) := by
  let _ := subalgebraCentralizerCommRing R (γ : A) hcomm
  have := moduleFinite_subalgebraCentralizer (R := R) (γ : A)
  set s := subalgebraCentralizerInvolution hcomm hσR hγ
  have hsc : ∀ a : O, s (algebraMap O _ a) = algebraMap O _ (c a) := fun a =>
    Subtype.ext (hc a)
  -- `d` commutes with `γ`
  have hστ := mem_subalgebraCentralizer.1 (map_mem_subalgebraCentralizer hσR hγ hτ)
  have ha : (γ : A) * (τ - σ τ) = (τ - σ τ) * γ := by
    rw [mul_sub, sub_mul, (mem_subalgebraCentralizer.1 hτ).2, hστ.2]
  have hdγ : (γ : A) * d = d * γ := by
    calc (γ : A) * d = d * (τ - σ τ) * γ * d := by rw [hdτ, one_mul]
      _ = d * ((τ - σ τ) * γ) * d := by simp only [mul_assoc]
      _ = d * (γ * (τ - σ τ)) * d := by rw [ha]
      _ = d * γ * ((τ - σ τ) * d) := by simp only [mul_assoc]
      _ = d * γ := by rw [hτd, mul_one]
  let τB : subalgebraCentralizer R (γ : A) := ⟨τ, hτ⟩
  let dB : subalgebraCentralizer R (γ : A) := ⟨d, mem_subalgebraCentralizer.2 ⟨hd, hdγ⟩⟩
  refine isUnitNormSurjective_of_moduleFinite (O := O) s
    (fun x => Subtype.ext (σ.apply_apply _)) ?_ (τ := τB) ?_
  · refine map_mem_map_of_map_algebraMap_mem s fun a ha => ?_
    rw [hsc]
    apply algebraMap_mem_extendedMaximalIdeal
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    rwa [isUnit_map_iff]
  · exact ⟨⟨τB - s τB, dB, Subtype.ext hτd, Subtype.ext hdτ⟩, rfl⟩

/-- **The norm condition on `Z(γ) ∩ R^×`.** Under the hypotheses of
`isUnitNormSurjective_subalgebraCentralizer`, every `σ`-fixed `u ∈ Z(γ)` with `u, u⁻¹ ∈ R` is
`σ(w) w` for some `w ∈ Z(γ)` with `w, w⁻¹ ∈ R`. -/
theorem exists_norm_of_mem_subalgebraUnits (hγ : γ ∈ σ.unitary)
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute (γ : A) x → Commute (γ : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (c : O ≃+* O)
    (hc : ∀ a : O, σ (algebraMap O A a) = algebraMap O A (c a))
    {τ d : A} (hτ : τ ∈ subalgebraCentralizer R (γ : A)) (hd : d ∈ R)
    (hτd : (τ - σ τ) * d = 1) (hdτ : d * (τ - σ τ) = 1) :
    ∀ u ∈ twistedCentralizer (MonoidHom.id Aˣ) γ, u ∈ subalgebraUnits R → σ.units u = u →
      ∃ w ∈ twistedCentralizer (MonoidHom.id Aˣ) γ, w ∈ subalgebraUnits R ∧
        u = σ.units w * w := by
  intro u huZ huK hfix
  let _ := subalgebraCentralizerCommRing R (γ : A) hcomm
  have huB : (u : A) ∈ subalgebraCentralizer R (γ : A) :=
    mem_subalgebraCentralizer.2 ⟨huK.1, val_mul_eq_of_mem_twistedCentralizer huZ⟩
  have huB' : ((u⁻¹ : Aˣ) : A) ∈ subalgebraCentralizer R (γ : A) :=
    mem_subalgebraCentralizer.2 ⟨huK.2, val_mul_eq_of_mem_twistedCentralizer (inv_mem huZ)⟩
  let uB : (subalgebraCentralizer R (γ : A))ˣ :=
    ⟨⟨u, huB⟩, ⟨_, huB'⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩
  obtain ⟨w, hw⟩ := isUnitNormSurjective_subalgebraCentralizer hγ hcomm hσR c hc hτ hd hτd hdτ
    uB (Subtype.ext (congrArg Units.val hfix))
  let w' : Aˣ :=
    ⟨((w : subalgebraCentralizer R (γ : A)) : A),
      (((w⁻¹ : (subalgebraCentralizer R (γ : A))ˣ) : subalgebraCentralizer R (γ : A)) : A),
      congrArg Subtype.val w.mul_inv, congrArg Subtype.val w.inv_mul⟩
  have hwγ : γ * w' = w' * γ :=
    Units.ext (mem_subalgebraCentralizer.1 (w : subalgebraCentralizer R (γ : A)).2).2
  refine ⟨w', ?_, ⟨(mem_subalgebraCentralizer.1 (w : subalgebraCentralizer R (γ : A)).2).1,
    (mem_subalgebraCentralizer.1 ((w⁻¹ : (subalgebraCentralizer R (γ : A))ˣ) :
      subalgebraCentralizer R (γ : A)).2).1⟩, Units.ext (congrArg Subtype.val hw)⟩
  rw [mem_twistedCentralizer, MonoidHom.id_apply, mul_assoc, hwγ, ← mul_assoc, inv_mul_cancel,
    one_mul]

/-- **The integral coset condition on the unitary group.** Let `O` be a complete noetherian
local ring with finite residue field, `R` a finite `O`-subalgebra of `A` preserved by `σ`, and
`γ ∈ U` such that elements of `R` commuting with `γ` commute with each other. Suppose that
every `x ∈ Aˣ` with `x⁻¹ γ x ∈ R^×` lies in `Z(γ) R^×`, that `σ(a · 1) = c(a) · 1` for a ring
automorphism `c` of `O`, and that some `τ ∈ R ∩ Z(γ)` has `τ - σ(τ)` invertible in `R`. Then
every `x ∈ U` with `x⁻¹ γ x ∈ U ∩ R^×` is `c' k` with `c' ∈ U_γ` and `k ∈ U ∩ R^×`. -/
theorem isTwistedCosetCondition_unitary_subalgebraUnits {γ : σ.unitary}
    (hK : IsTwistedCosetCondition (MonoidHom.id Aˣ) (γ : Aˣ) (subalgebraUnits R : Set Aˣ))
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute ((γ : Aˣ) : A) x → Commute ((γ : Aˣ) : A) y →
      Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (c : O ≃+* O)
    (hc : ∀ a : O, σ (algebraMap O A a) = algebraMap O A (c a))
    {τ d : A} (hτ : τ ∈ subalgebraCentralizer R ((γ : Aˣ) : A)) (hd : d ∈ R)
    (hτd : (τ - σ τ) * d = 1) (hdτ : d * (τ - σ τ) = 1) :
    IsTwistedCosetCondition (MonoidHom.id σ.unitary) γ
      (((subalgebraUnits R).comap σ.unitary.subtype : Subgroup σ.unitary) : Set σ.unitary) := by
  refine isTwistedCosetCondition_unitary_of_units hK (fun g hg => ?_)
    (exists_norm_of_mem_subalgebraUnits γ.2 hcomm hσR c hc hτ hd hτd hdτ)
  rw [mem_subalgebraUnits] at hg ⊢
  refine ⟨hσR _ hg.1, ?_⟩
  rw [← σ.units_inv]
  exact hσR _ hg.2

end Norm

end Langlands.TraceFormula
