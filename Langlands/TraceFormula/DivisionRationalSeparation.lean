import Langlands.Global.AdelicGroupRationalTopology
import Langlands.TraceFormula.DivisionScalarPoints
import Langlands.Analysis.CosetSpaceShift

/-! # Separation of rational division units modulo scalars -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Topology
open scoped CategoryTheory.MonObj Pointwise TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

variable (K A : Type) [Field K] [NumberField K] [DivisionRing A] [Algebra K A]
  [FiniteDimensional K A]

local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis K A)
local notation "G𝔸" => AdelicGroupPoints K Gₐ
local notation "Gᴋ" => RationalGroupPoints K Gₐ
local notation "R𝔸" => CommAlgCat.of K (Adeles K)
local notation "Zᴋ" => MonoidHom.range (algebraUnitsScalar K A (CommAlgCat.of K K))
local notation "Z𝔸" => MonoidHom.range (algebraUnitsScalar K A R𝔸)

omit [NumberField K] in
private theorem conjugation_mul_algebraUnitsScalar (R : CommAlgCat (CommRingCat.of K))
    (x y : (Gₐ).affinePoints R) (t : Rˣ) :
    (x * algebraUnitsScalar K A R t) * y * (x * algebraUnitsScalar K A R t)⁻¹ =
      x * y * x⁻¹ := by
  let z := algebraUnitsScalar K A R t
  have hz : z * y = y * z := by
    let E := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis K A) R
    apply E.injective
    simp only [map_mul]
    have ht : E z = Units.map (algebraMap R (R ⊗[K] A)) t := E.apply_symm_apply _
    rw [ht]
    apply Units.ext
    exact Algebra.commutes (↑t : R) (E y : R ⊗[K] A)
  change (x * z) * y * (x * z)⁻¹ = x * y * x⁻¹
  calc
    _ = x * (z * y) * z⁻¹ * x⁻¹ := by simp [mul_assoc]
    _ = _ := by rw [hz]; simp [mul_assoc]

private def rationalUnitEquiv : Gᴋ ≃* Aˣ :=
  (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis K A) (CommAlgCat.of K K)).trans
    (Units.mapEquiv (Algebra.TensorProduct.lid K A).toMulEquiv)

private def rationalBasisUnit (i : Fin (Module.finrank K A)) : Gᴋ :=
  (rationalUnitEquiv K A).symm
    (Units.mk0 ((Module.finBasis K A) i) ((Module.finBasis K A).ne_zero i))

omit [NumberField K] in
private theorem rational_scalar_of_commutes_basis [Algebra.IsCentral K A] (q : Gᴋ)
    (hq : ∀ i, q * rationalBasisUnit K A i = rationalBasisUnit K A i * q) :
    ∃ t : Kˣ, q = algebraUnitsScalar K A (CommAlgCat.of K K) t := by
  let E := rationalUnitEquiv K A
  let u : A := ↑(E q)
  let b := Module.finBasis K A
  have hb (i) : u * b i = b i * u := by
    have hi := congrArg (fun x => ((E x : Aˣ) : A)) (hq i)
    simpa [E, u, b, rationalBasisUnit] using hi
  have hc : u ∈ Subalgebra.center K A := by
    rw [Subalgebra.mem_center_iff]
    intro a
    rw [← b.sum_repr a, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, hb]
  obtain ⟨t, ht⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hc)
  have ht₀ : t ≠ 0 := by
    intro h
    apply (E q).ne_zero
    change u = 0
    rw [← ht, h, map_zero]
  refine ⟨Units.mk0 t ht₀, E.injective ?_⟩
  apply Units.ext
  change u = ((E (algebraUnitsScalar K A (CommAlgCat.of K K) (Units.mk0 t ht₀)) : Aˣ) : A)
  rw [← ht]
  dsimp only [E, rationalUnitEquiv, algebraUnitsScalar]
  rw [MulEquiv.trans_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  exact ((Algebra.TensorProduct.lid K A).commutes t).symm

private theorem atPlace_injective_on_rational (v : Langlands.Global.FinitePlace K) :
    Function.Injective ((atPlace K Gₐ (.inr v)).toMonoidHom.comp (rational K Gₐ)) := by
  intro q r h
  apply (Gₐ).affinePointEvaluation_injective (CommAlgCat.of K K)
  funext a
  have he := congrArg (fun x => (Gₐ).affinePointEvaluation (placeCompletion K (.inr v)) x a) h
  change (Gₐ).affinePointEvaluation (placeCompletion K (.inr v))
    ((Gₐ).affinePointMap (CommAlgCat.ofHom (adeleProjection K (.inr v)))
      ((Gₐ).affinePointMap (CommAlgCat.ofHom (Algebra.ofId K (Adeles K))) q)) a =
    (Gₐ).affinePointEvaluation (placeCompletion K (.inr v))
    ((Gₐ).affinePointMap (CommAlgCat.ofHom (adeleProjection K (.inr v)))
      ((Gₐ).affinePointMap (CommAlgCat.ofHom (Algebra.ofId K (Adeles K))) r)) a at he
  apply (algebraMap K (FiniteCompletion K v)).injective
  simp only [(Gₐ).affinePointEvaluation_map] at he
  exact he

set_option maxHeartbeats 1600000 in
/-- A scalar-saturated open neighbourhood at one finite completion separates the
rational scalar class from all other rational points in a prescribed compact
adelic set times the scalar ideles. -/
theorem exists_divisionScalarPeriodizationCutoff [Algebra.IsCentral K A]
    (v : Langlands.Global.FinitePlace K) {C : Set G𝔸} (hC : IsCompact C) :
    ∃ U : Set (PlaceGroupPoints K Gₐ (.inr v)),
      IsOpen U ∧ 1 ∈ U ∧
      (∀ y (t : (placeCompletion K (.inr v))ˣ),
        y * algebraUnitsScalar K A (placeCompletion K (.inr v)) t ∈ U ↔ y ∈ U) ∧
      ∀ q : Gᴋ, rational K Gₐ q ∈ C * (algebraUnitsScalar K A R𝔸).range →
        atPlace K Gₐ (.inr v) (rational K Gₐ q) ∈ U →
        ∃ t : Kˣ, q = algebraUnitsScalar K A (CommAlgCat.of K K) t := by
  classical
  let I := Fin (Module.finrank K A)
  let Γ := rationalSubgroup K Gₐ
  let B (i : I) := rational K Gₐ (rationalBasisUnit K A i)
  let τ := atPlace K Gₐ (.inr v)
  let Φ (g : G𝔸) (i : I) := g * B i * g⁻¹
  let Ψ (g : PlaceGroupPoints K Gₐ (.inr v)) (i : I) := g * τ (B i) * g⁻¹
  let incl : (I → Γ) → (I → G𝔸) := Pi.map (fun _ => Subtype.val)
  let loc (x : I → Γ) (i : I) := τ (x i : G𝔸)
  let bad : Set (I → Γ) := {x | incl x ∈ Φ '' C ∧ incl x ≠ B}
  have hΦ : Continuous Φ := continuous_pi fun _ => (continuous_id.mul continuous_const).mul
    continuous_inv
  have hΨ : Continuous Ψ := continuous_pi fun _ => (continuous_id.mul continuous_const).mul
    continuous_inv
  have hincl : IsClosedEmbedding incl :=
    .piMap (fun _ => (rationalSubgroup_isClosed K Gₐ).isClosedEmbedding_subtypeVal)
  have hfinite : bad.Finite := (hincl.isCompact_preimage (hC.image hΦ)).finite_of_discrete.subset
    (fun _ h => h.1)
  refine ⟨Ψ ⁻¹' (loc '' bad)ᶜ, (hfinite.image loc).isClosed.isOpen_compl.preimage hΨ,
    ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hxeq⟩
    apply hx.2
    funext i
    obtain ⟨q, hq⟩ := (x i).property
    have hi : τ (rational K Gₐ q) = τ (B i) := by
      have := congrFun hxeq i
      simpa [loc, hq, Ψ] using this
    exact hq.symm.trans (congrArg (rational K Gₐ)
      (atPlace_injective_on_rational K A v hi))
  · intro y t
    have h : Ψ (y * algebraUnitsScalar K A (placeCompletion K (.inr v)) t) = Ψ y := by
      funext i
      exact conjugation_mul_algebraUnitsScalar K A _ _ _ _
    change Ψ (y * algebraUnitsScalar K A (placeCompletion K (.inr v)) t) ∉ loc '' bad ↔
      Ψ y ∉ loc '' bad
    rw [h]
  · intro q hq hU
    let x (i : I) : Γ := ⟨Φ (rational K Gₐ q) i, q * rationalBasisUnit K A i * q⁻¹,
      by simp [Φ, B]⟩
    have he : incl x = Φ (rational K Gₐ q) := rfl
    have hmem : incl x ∈ Φ '' C := by
      obtain ⟨c, hc, z, ⟨t, rfl⟩, hcz⟩ := Set.mem_mul.mp hq
      rw [he, ← hcz]
      refine ⟨c, hc, ?_⟩
      funext i
      exact (conjugation_mul_algebraUnitsScalar K A _ _ _ _).symm
    have hx : incl x = B := by
      by_contra h
      apply hU
      exact ⟨x, ⟨hmem, h⟩, by funext i; simp [loc, x, Φ, Ψ, τ]⟩
    apply rational_scalar_of_commutes_basis K A q
    intro i
    apply rational_injective K Gₐ
    have hi := congrFun hx i
    change rational K Gₐ q * B i * (rational K Gₐ q)⁻¹ = B i at hi
    simpa [B, map_mul] using (mul_inv_eq_iff_eq_mul.mp hi)

/-- Only finitely many rational classes modulo rational scalars can meet a
compact adelic set times the adelic scalars. -/
theorem finite_rationalScalarCosets_of_compact_mul [Algebra.IsCentral K A]
    {C : Set G𝔸} (hC : IsCompact C) :
    {q : LeftCosetSpace Zᴋ | rational K Gₐ q.out ∈ C * Z𝔸}.Finite := by
  classical
  let I := Fin (Module.finrank K A)
  let Γ := rationalSubgroup K Gₐ
  let B (i : I) := rational K Gₐ (rationalBasisUnit K A i)
  let Φ (g : G𝔸) (i : I) := g * B i * g⁻¹
  let incl : (I → Γ) → (I → G𝔸) := Pi.map (fun _ => Subtype.val)
  let f (q : LeftCosetSpace Zᴋ) (i : I) : Γ :=
    ⟨Φ (rational K Gₐ q.out) i, q.out * rationalBasisUnit K A i * q.out⁻¹,
      by simp [Φ, B]⟩
  have hΦ : Continuous Φ := continuous_pi fun _ => (continuous_id.mul continuous_const).mul
    continuous_inv
  have hincl : IsClosedEmbedding incl :=
    .piMap (fun _ => (rationalSubgroup_isClosed K Gₐ).isClosedEmbedding_subtypeVal)
  have hfinite : (incl ⁻¹' (Φ '' C)).Finite :=
    (hincl.isCompact_preimage (hC.image hΦ)).finite_of_discrete
  have hf : Function.Injective f := by
    intro q r h
    have hconj (i : I) : q.out * rationalBasisUnit K A i * q.out⁻¹ =
        r.out * rationalBasisUnit K A i * r.out⁻¹ := by
      apply rational_injective K Gₐ
      simp only [map_mul, map_inv]
      have hi := congrArg (fun x : I → Γ => (x i : G𝔸)) h
      simp only [f, Φ, B] at hi
      exact hi
    have hcomm (i : I) : (r.out⁻¹ * q.out) * rationalBasisUnit K A i =
        rationalBasisUnit K A i * (r.out⁻¹ * q.out) := by
      apply mul_inv_eq_iff_eq_mul.mp
      calc
        _ = r.out⁻¹ * (q.out * rationalBasisUnit K A i * q.out⁻¹) * r.out := by group
        _ = _ := by rw [hconj i]; group
    obtain ⟨t, ht⟩ := rational_scalar_of_commutes_basis K A _ hcomm
    have heq : q.out = r.out * algebraUnitsScalar K A (CommAlgCat.of K K) t := by
      rw [← ht]
      group
    have hqr : q.out * r.out⁻¹ ∈ Zᴋ := by
      refine ⟨t, ?_⟩
      rw [heq, ← (algebraUnitsScalar_commute K A (CommAlgCat.of K K) t r.out).eq, mul_assoc,
        mul_inv_cancel, mul_one]
    exact (Quotient.out_eq q).symm.trans
      (((LeftCosetSpace.mk_eq_mk_iff Zᴋ r.out q.out).mpr hqr).symm.trans (Quotient.out_eq r))
  apply hfinite.of_injOn _ hf.injOn
  intro q hq
  obtain ⟨c, hc, z, ⟨t, rfl⟩, hcz⟩ := Set.mem_mul.mp hq
  refine ⟨c, hc, ?_⟩
  funext i
  change Φ c i = Φ (rational K Gₐ q.out) i
  rw [← hcz]
  exact (conjugation_mul_algebraUnitsScalar K A R𝔸 c (B i) t).symm

end Langlands.TraceFormula
