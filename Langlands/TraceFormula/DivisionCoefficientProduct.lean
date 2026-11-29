import Langlands.TraceFormula.DivisionComplementCharacter
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.Representation.CompactCoefficient.SemisimplicityProof
import Langlands.Representation.MatrixCoefficient.LawsProof

/-! # Scalar-equivariant products of prescribed local coefficients -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Topology
open scoped CategoryTheory.MonObj BigOperators Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

variable (K A : Type) [Field K] [NumberField K] [DivisionRing A] [Algebra K A]
  [FiniteDimensional K A]
  (S : Finset (Langlands.Global.FinitePlace K))

local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis K A)
local notation "G𝔸" => AdelicGroupPoints K Gₐ
local notation "R𝔸" => CommAlgCat.of K (Adeles K)
local notation "Z" => algebraUnitsScalar K A R𝔸
local notation "j" => finitePlaceSelection K S
local notation "H" => finiteFactorComplement K Gₐ j
local notation "Zₕ" => complementScalarSubgroup K A S

private abbrev prescribedLocalGroup (v : Langlands.Global.FinitePlace K) : Type :=
  PlaceGroupPoints K Gₐ (.inr v)

private abbrev prescribedFactorComplement : Subgroup G𝔸 :=
  finiteFactorComplement K Gₐ (finitePlaceSelection K S)

variable {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  (ρ : ∀ v : S, Representation ℂ (prescribedLocalGroup K A v.val) (V v))

include A
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Smooth dual separation at a prescribed place, normalized at the identity. -/
theorem exists_normalized_divisionCoefficient (v : S) (hirr : (ρ v).IsIrreducible)
    (hsmooth : IsSmooth (ρ v)) :
    ∃ (x : V v) (ℓ : Module.Dual ℂ (V v)), IsSmoothVector (ρ v).dual ℓ ∧ ℓ x = 1 := by
  let : TotallyDisconnectedSpace (placeCompletion K (.inr v.val)) :=
    inferInstanceAs (TotallyDisconnectedSpace (FiniteCompletion K v.val))
  have hE := (Gₐ).isEmbedding_affinePointEvaluation (placeCompletion K (.inr v.val))
  let : TotallyDisconnectedSpace (prescribedLocalGroup K A v.val) :=
    hE.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : (ρ v).IsIrreducible := hirr
  let : Nontrivial (V v) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (prescribedLocalGroup K A v.val)) (ρ v).asModule
  obtain ⟨y, hy⟩ := exists_ne (0 : V v)
  obtain ⟨ℓ, hℓ, _, hℓy⟩ := CompactCoefficientSemisimplicity.exists_smooth_dual_separating
    (ρ v) hsmooth ⊥ (a := y) (by
      change y ∉ (⊥ : Submodule ℂ (V v))
      simpa only [Submodule.mem_bot] using hy)
  exact ⟨(ℓ y)⁻¹ • y, ℓ, hℓ, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓy]⟩

variable (ℓ : ∀ v : S, Module.Dual ℂ (V v))
  (b : C(prescribedFactorComplement K A S, ℂ))

/-- Multiply the local matrix coefficients with the function on the complement. -/
def divisionCoefficientProduct (x : ∀ v, V v) (g : G𝔸) : ℂ :=
  b (dropFiniteFactors K Gₐ j g) *
    ∏ v : S, matrixCoefficient (ρ v) (ℓ v) (x v) (atPlace K Gₐ (.inr v.val) g)

theorem continuous_divisionCoefficientProduct (hρ : ∀ v, IsSmooth (ρ v)) (x : ∀ v, V v) :
    Continuous (divisionCoefficientProduct K A S ρ ℓ b x) :=
  (b.continuous.comp (dropFiniteFactors K Gₐ j).continuous).mul
    (continuous_finsetProd _ fun v _ =>
      (matrixCoefficient_isLocallyConstant (ρ v) (ℓ v) (x v) (hρ v (x v))).continuous.comp
        (atPlace K Gₐ (.inr v.val)).continuous)

theorem divisionCoefficientProduct_one (hb : b 1 = 1) (x : ∀ v, V v)
    (hx : ∀ v, ℓ v (x v) = 1) : divisionCoefficientProduct K A S ρ ℓ b x 1 = 1 := by
  simp [divisionCoefficientProduct, matrixCoefficient, hb, hx]

theorem divisionCoefficientProduct_mul_scalar (ω : HeckeCharacter K)
    (hρZ : ∀ (v : S) (t : (FiniteCompletion K v.val)ˣ),
      ρ v (algebraUnitsScalar K A (placeCompletion K (.inr v.val)) t) =
        (ω.finiteComponent v.val t : ℂ) • 1)
    (hb : ∀ (g : H) (t : Zₕ), b (g * t.val) = (complementScalarCharacter K A S ω t : ℂ) * b g)
    (x : ∀ v, V v) (g : G𝔸) (t : Ideles K) :
    divisionCoefficientProduct K A S ρ ℓ b x (g * Z t) =
      (ω.onIdeles t : ℂ) * divisionCoefficientProduct K A S ρ ℓ b x g := by
  let d := dropFiniteFactors K Gₐ j
  let z := dropScalarFactors K A S t
  have hz : z.val = d (Z t) := rfl
  have hlocal (v : S) :
      matrixCoefficient (ρ v) (ℓ v) (x v) (atPlace K Gₐ (.inr v.val) (g * Z t)) =
        (ω.finiteComponent v.val (finiteIdeleProjection K v.val t) : ℂ) *
          matrixCoefficient (ρ v) (ℓ v) (x v) (atPlace K Gₐ (.inr v.val) g) := by
    rw [map_mul, atFinite_algebraUnitsScalar, matrixCoefficient_mul, hρZ]
    simp [matrixCoefficient, smul_eq_mul]
  have hω := congrArg (Units.coeHom ℂ) (complementScalarCharacter_mul_finiteComponents K A S ω t)
  rw [map_mul, map_prod] at hω
  change (complementScalarCharacter K A S ω z : ℂ) *
    (∏ v : S, (ω.finiteComponent v.val (finiteIdeleProjection K v.val t) : ℂ)) =
      (ω.onIdeles t : ℂ) at hω
  unfold divisionCoefficientProduct
  rw [map_mul, ← hz, hb, Finset.prod_congr rfl (fun v _ => hlocal v),
    Finset.prod_mul_distrib, mul_mul_mul_comm, hω]

set_option maxHeartbeats 1200000 in
theorem divisionCoefficientProduct_compact_support
    (hb : ∃ C : Set H, IsCompact C ∧ Function.support b ⊆ C * (Zₕ : Set H))
    (hlocal : ∀ v (x : V v),
      ∃ C : Set (PlaceGroupPoints K Gₐ (.inr v.val)), IsCompact C ∧
        Function.support (matrixCoefficient (ρ v) (ℓ v) x) ⊆
          C * ((algebraUnitsScalar K A (placeCompletion K (.inr v.val))).range :
            Set (PlaceGroupPoints K Gₐ (.inr v.val))))
    (x : ∀ v, V v) :
    ∃ C : Set G𝔸, IsCompact C ∧
      Function.support (divisionCoefficientProduct K A S ρ ℓ b x) ⊆ C * ((Z).range : Set G𝔸) := by
  classical
  obtain ⟨B, hBc, hB⟩ := hb
  choose C hCc hC using fun v : S => hlocal v (x v)
  let a := insertFiniteFactors K Gₐ j
  let p := projectFiniteFactors K Gₐ j
  let d := dropFiniteFactors K Gₐ j
  let m : H × (∀ v : S, PlaceGroupPoints K Gₐ (.inr v.val)) → G𝔸 :=
    fun k => (k.1 : G𝔸) * a k.2
  let E : Set G𝔸 := m '' (B ×ˢ Set.pi Set.univ C)
  have hE : IsCompact E :=
    (hBc.prod (isCompact_univ_pi hCc)).image
      ((continuous_subtype_val.comp continuous_fst).mul (a.continuous.comp continuous_snd))
  refine ⟨E, hE, fun g hg => ?_⟩
  have hbg : b (d g) ≠ 0 := fun h => hg (by
    change b (d g) * _ = 0
    rw [h, zero_mul])
  obtain ⟨c, hc, z, hz, he⟩ := Set.mem_mul.mp (hB hbg)
  obtain ⟨t, ht⟩ := hz
  have hd : (d g : G𝔸) = (c : G𝔸) * Z t := by
    change Z t = (z : G𝔸) at ht
    have hh := congrArg (fun x : H => (x : G𝔸)) he
    rw [Subgroup.coe_mul, ← ht] at hh
    exact hh.symm
  have hl (v : S) : p g v ∈ C v *
      ((algebraUnitsScalar K A (placeCompletion K (.inr v.val))).range :
        Set (PlaceGroupPoints K Gₐ (.inr v.val))) := by
    apply hC v
    intro h
    apply hg
    unfold divisionCoefficientProduct
    rw [Finset.prod_eq_zero (Finset.mem_univ v) h, mul_zero]
  have hl' (v : S) : ∃ (r : PlaceGroupPoints K Gₐ (.inr v.val)) (u : (FiniteCompletion K v.val)ˣ),
      r ∈ C v ∧ p g v = r * algebraUnitsScalar K A (placeCompletion K (.inr v.val)) u := by
    obtain ⟨r, hr, _, ⟨u, rfl⟩, hu⟩ := Set.mem_mul.mp (hl v)
    exact ⟨r, u, hr, hu.symm⟩
  choose r u hr hu using hl'
  have ha : a (p g) = a r * Z (∏ v : S, finiteIdeleInclusion K v.val (u v)) := by
    let r' (v : S) : PlaceGroupPoints K Gₐ (j v) := r v
    let s (v : S) : PlaceGroupPoints K Gₐ (j v) :=
      algebraUnitsScalar K A (placeCompletion K (j v)) (u v)
    have hp : p g = r' * s := funext hu
    have hs : a s = Z (∏ v : S, finiteIdeleInclusion K v.val (u v)) :=
      insertFiniteFactors_algebraUnitsScalar K A S u
    change a (p g) = a r' * Z (∏ v : S, finiteIdeleInclusion K v.val (u v))
    rw [hp, map_mul, hs]
  refine ⟨m (c, r), ⟨(c, r), ⟨hc, fun v _ => hr v⟩, rfl⟩,
    Z (t * ∏ v : S, finiteIdeleInclusion K v.val (u v)), ⟨_, rfl⟩, ?_⟩
  have hfactor := dropFiniteFactors_mul_insertFiniteFactors K Gₐ j g
  change (d g : G𝔸) * a (p g) = g at hfactor
  rw [hd, ha] at hfactor
  dsimp only [m]
  rw [← hfactor, map_mul]
  calc
    _ = (c : G𝔸) * ((a r * Z t) * Z (∏ v : S, finiteIdeleInclusion K v.val (u v))) := by
      simp only [mul_assoc]
    _ = _ := by
      rw [← (algebraUnitsScalar_commute K A R𝔸 t (a r)).eq]
      simp only [mul_assoc]

section Update

variable [DecidableEq S]

/-- The dependence on one coefficient vector is a fixed scalar times its linear evaluation. -/
theorem divisionCoefficientProduct_update (x : ∀ v, V v) (v : S) (y : V v) (g : G𝔸) :
    divisionCoefficientProduct K A S ρ ℓ b (Function.update x v y) g =
      (b (dropFiniteFactors K Gₐ j g) *
        ∏ w ∈ (Finset.univ : Finset S).erase v,
          matrixCoefficient (ρ w) (ℓ w) (x w) (atPlace K Gₐ (.inr w.val) g)) *
        matrixCoefficient (ρ v) (ℓ v) y (atPlace K Gₐ (.inr v.val) g) := by
  unfold divisionCoefficientProduct
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), Function.update_self, ← mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro w hw
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

theorem divisionCoefficientProduct_mul_ofPlace (x : ∀ v, V v) (v : S) (y : V v)
    (g : G𝔸) (h : PlaceGroupPoints K Gₐ (.inr v.val)) :
    divisionCoefficientProduct K A S ρ ℓ b (Function.update x v y)
      (g * ofPlace K Gₐ (.inr v.val) h) =
    divisionCoefficientProduct K A S ρ ℓ b (Function.update x v (ρ v h y)) g := by
  simp only [divisionCoefficientProduct_update, map_mul]
  have hd : dropFiniteFactors K Gₐ j (ofPlace K Gₐ (.inr v.val) h) = 1 :=
    dropFiniteFactors_ofPlace K Gₐ j v h
  rw [hd, mul_one]
  have hprod :
      (∏ w ∈ (Finset.univ : Finset S).erase v,
          matrixCoefficient (ρ w) (ℓ w) (x w)
            (atPlace K Gₐ (.inr w.val) g * atPlace K Gₐ (.inr w.val)
              (ofPlace K Gₐ (.inr v.val) h))) =
      ∏ w ∈ (Finset.univ : Finset S).erase v,
          matrixCoefficient (ρ w) (ℓ w) (x w) (atPlace K Gₐ (.inr w.val) g) := by
    apply Finset.prod_congr rfl
    intro w hw
    rw [atPlace_ofPlace_of_ne K Gₐ _ _
      (fun hh => Finset.ne_of_mem_erase hw (Subtype.ext (Sum.inr_injective hh))), mul_one]
  rw [hprod, atPlace_ofPlace_same, matrixCoefficient_mul]

end Update

end Langlands.TraceFormula
