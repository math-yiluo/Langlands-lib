import Langlands.Representation.Hecke.IntegralCornerCommutative
import Langlands.Representation.Hecke.CornerTransport
import Langlands.Representation.Hecke.CommutativeCornerFixedLine
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.Global.AdelicLocalCharacterNorm

/-!
# Commutativity of the spherical Hecke algebra of `GL_n` over the completions of a number field

For a finite place `p` of a number field `E`, the Hecke algebra of `GL_n(E_p)` relative to
`GL_n(O_p)` is commutative, both for the matrix group `GL_n(E_p)` and for the points
`PlaceGroupPoints E GL_n p` of the group scheme. Consequently the space of `GL_n(O_p)`-fixed
vectors of an irreducible admissible representation has dimension `0` or `1`. The module also
contains the transport of commutativity of a Hecke algebra along an isomorphism of topological
groups. See the paired Markdown.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Hecke

universe uG uH uV

section Abstract

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- Commutativity of the Hecke algebra of `L ≤ H` passes to the Hecke algebra of the preimage
`K ≤ G` of `L` under a measure-preserving isomorphism of topological groups. -/
theorem HeckeAlgebra.Corner.mul_comm_of_pullback (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (L : OpenSubgroup H) (hL : IsCompact (L : Set H))
    (he : MeasurePreserving e μ ν) (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L)
    (hcomm : ∀ f g : HeckeAlgebra.Corner ν L hL, f * g = g * f)
    (f g : HeckeAlgebra.Corner μ K hK) : f * g = g * f := by
  obtain ⟨f', rfl⟩ := HeckeAlgebra.Corner.pullback_surjective e μ ν K hK L hL he hKL f
  obtain ⟨g', rfl⟩ := HeckeAlgebra.Corner.pullback_surjective e μ ν K hK L hL he hKL g
  rw [← map_mul, ← map_mul, hcomm]

/-- If the Hecke algebra of a compact open subgroup `N` is commutative, the space of `N`-fixed
vectors of an irreducible smooth representation with finite-dimensional `N`-fixed space has
dimension `0` or `1`. -/
theorem finrank_fixedVectors_eq_zero_or_one_of_corner_comm (μ : Measure G) [μ.IsHaarMeasure]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (N : OpenSubgroup G) (hN : IsCompact (N : Set G))
    (hcomm : ∀ f g : HeckeAlgebra.Corner μ N hN, f * g = g * f)
    (hirr : ρ.IsIrreducible) (hfin : Module.Finite ℂ (fixedVectors ρ N.toSubgroup)) :
    Module.finrank ℂ (fixedVectors ρ N.toSubgroup) = 0 ∨
      Module.finrank ℂ (fixedVectors ρ N.toSubgroup) = 1 := by
  by_cases h0 : fixedVectors ρ N.toSubgroup = ⊥
  · left
    rw [h0]
    exact finrank_bot ℂ V
  · right
    exact finrank_fixedVectors_eq_one_of_corner_comm μ ρ hρ N hN hcomm hirr hfin h0

end Abstract

end Langlands.Hecke

namespace Langlands.GeneralLinear.Iwasawa

open Matrix

/-- The integral invertible matrices of a valued field are the invertible matrices with
entries of the matrix and of its inverse in the valuation ring. -/
theorem integralRange_eq_integralSubgroup {F : Type*} [Field F] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (m : ℕ) :
    integralRange v m = Langlands.GeneralLinearGroup.integralSubgroup (Fin m) v.integer := by
  ext g
  rw [Langlands.GeneralLinearGroup.mem_integralSubgroup]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun i j => (a i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact (a⁻¹ i j).2
  · rintro ⟨h₁, h₂⟩
    let A : Matrix (Fin m) (Fin m) v.integer := fun i j => ⟨g i j, h₁ i j⟩
    let B : Matrix (Fin m) (Fin m) v.integer := fun i j => ⟨g⁻¹ i j, h₂ i j⟩
    have hA : A.map v.integer.subtype = g.val := Matrix.ext fun _ _ => rfl
    have hB : B.map v.integer.subtype = g⁻¹.val := Matrix.ext fun _ _ => rfl
    have hi : Function.Injective
        (fun M : Matrix (Fin m) (Fin m) v.integer => M.map v.integer.subtype) :=
      fun _ _ hm => Matrix.ext fun i j =>
        Subtype.ext (congrArg (fun M : Matrix (Fin m) (Fin m) F => M i j) hm)
    refine ⟨⟨A, B, hi ?_, hi ?_⟩, Units.ext hA⟩
    · change (A * B).map v.integer.subtype = (1 : Matrix _ _ v.integer).map v.integer.subtype
      rw [Matrix.map_mul, hA, hB, Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.val_inv
    · change (B * A).map v.integer.subtype = (1 : Matrix _ _ v.integer).map v.integer.subtype
      rw [Matrix.map_mul, hA, hB, Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.inv_val

end Langlands.GeneralLinear.Iwasawa

namespace Langlands.TraceFormula

open CategoryTheory _root_.AlgebraicGeometry
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.GroupScheme
open Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa
open scoped WithZero CategoryTheory.MonObj

variable (E : Type) [Field E] [NumberField E]

/-- A uniformizer of `E` at the finite place `p` is a uniformizing element of the completion
`E_p` for its valuation. -/
theorem exists_isUniformizingElement_finiteCompletion (p : Langlands.Global.FinitePlace E) :
    ∃ ϖ : (FiniteCompletion E p)ˣ,
      IsUniformizingElement (Valued.v : Valuation (FiniteCompletion E p) ℤᵐ⁰) ϖ := by
  obtain ⟨π, hπ⟩ := p.valuation_exists_uniformizer E
  have hϖv : Valued.v (π : FiniteCompletion E p) = WithZero.exp (-1 : ℤ) := by
    rw [valuedAdicCompletion_eq_valuation', hπ]
  have hϖ0 : (π : FiniteCompletion E p) ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖv
    exact WithZero.exp_ne_zero hϖv.symm
  refine ⟨Units.mk0 _ hϖ0, ?_, fun x hx => ?_⟩
  · rw [Units.val_mk0, hϖv, WithZero.exp_lt_one_iff]
    norm_num
  · have hx' : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    refine ⟨-WithZero.log (Valued.v x), ?_⟩
    rw [Units.val_mk0, hϖv, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one, neg_neg,
      WithZero.exp_log hx']

/-- The Hecke algebra of `GL_n(E_p)` relative to a compact open subgroup whose elements are the
matrices in `GL_n(O_p)` is commutative. -/
theorem corner_mul_comm_generalLinear_finiteCompletion (n : ℕ)
    (p : Langlands.Global.FinitePlace E)
    [MeasurableSpace (GeneralLinear n (FiniteCompletion E p))]
    [BorelSpace (GeneralLinear n (FiniteCompletion E p))]
    [LocallyCompactSpace (GeneralLinear n (FiniteCompletion E p))]
    (μp : Measure (GeneralLinear n (FiniteCompletion E p))) [μp.IsHaarMeasure] [μp.Regular]
    (K : OpenSubgroup (GeneralLinear n (FiniteCompletion E p)))
    (hK : IsCompact (K : Set (GeneralLinear n (FiniteCompletion E p))))
    (hKv : ∀ g, g ∈ K ↔ g ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
      (p.adicCompletionIntegers E).toSubring)
    (f g : Hecke.HeckeAlgebra.Corner μp K hK) : f * g = g * f := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizingElement_finiteCompletion E p
  refine Hecke.HeckeAlgebra.Corner.mul_comm_of_integralRange
    (Valued.v : Valuation (FiniteCompletion E p) ℤᵐ⁰) hϖ n μp K hK (fun g => ?_) f g
  rw [hKv, integralRange_eq_integralSubgroup]
  rfl

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

local instance localHeckeCommutativeIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance localHeckeCommutativeSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Hecke algebra of the points `GL_n(E_p)` of the group scheme `GL_n` over `E` relative to
a compact open subgroup with underlying subgroup `GL_n(O_p)` is commutative. -/
theorem corner_mul_comm_placeGroupPoints_generalLinear (n : ℕ)
    (p : Langlands.Global.FinitePlace E)
    (μp : Measure (PlaceGroupPoints E GLₙ (.inr p))) [μp.IsHaarMeasure] (hreg : μp.Regular)
    (U : OpenSubgroup (PlaceGroupPoints E GLₙ (.inr p)))
    (hU : IsCompact (U : Set (PlaceGroupPoints E GLₙ (.inr p))))
    (hUv : U.toSubgroup = glIntegralSubgroup E n p)
    (f g : Hecke.HeckeAlgebra.Corner μp U hU) : f * g = g * f := by
  let e : PlaceGroupPoints E GLₙ (.inr p) ≃ₜ* GeneralLinear n (FiniteCompletion E p) :=
    localGLHomeomorph E n (.inr p)
  let : MeasurableSpace (GeneralLinear n (FiniteCompletion E p)) := borel _
  have : BorelSpace (GeneralLinear n (FiniteCompletion E p)) := ⟨rfl⟩
  have : LocallyCompactSpace (GeneralLinear n (FiniteCompletion E p)) :=
    e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : (μp.map e).IsHaarMeasure := e.isHaarMeasure_map μp
  have : (μp.map e).Regular := Measure.Regular.map e.toHomeomorph
  have hO : IsOpen ((p.adicCompletionIntegers E).toSubring : Set (FiniteCompletion E p)) :=
    Valued.isOpen_valuationSubring _
  let L : OpenSubgroup (GeneralLinear n (FiniteCompletion E p)) :=
    Langlands.GeneralLinearGroup.integralOpenSubgroup (Fin n)
      (p.adicCompletionIntegers E).toSubring hO
  have hL : IsCompact (L : Set (GeneralLinear n (FiniteCompletion E p))) :=
    Langlands.GeneralLinearGroup.isCompact_integralOpenSubgroup (Fin n)
      (p.adicCompletionIntegers E).toSubring hO
      (Langlands.Global.isCompact_adicCompletionIntegers E p)
  have hKL : ∀ x : PlaceGroupPoints E GLₙ (.inr p), x ∈ U ↔ e x ∈ L := by
    intro x
    change x ∈ U.toSubgroup ↔ _
    rw [hUv]
    rfl
  exact Hecke.HeckeAlgebra.Corner.mul_comm_of_pullback e μp (μp.map e) U hU L hL
    ⟨e.continuous.measurable, rfl⟩ hKL
    (corner_mul_comm_generalLinear_finiteCompletion E n p (μp.map e) L hL fun _ => Iff.rfl) f g

/-- The space of `GL_n(O_p)`-fixed vectors of an irreducible admissible representation of the
points `GL_n(E_p)` of the group scheme `GL_n` over `E` has dimension `0` or `1`. -/
theorem finrank_fixedVectors_glIntegralSubgroup (n : ℕ) (p : Langlands.Global.FinitePlace E)
    (μp : Measure (PlaceGroupPoints E GLₙ (.inr p))) [μp.IsHaarMeasure] (hreg : μp.Regular)
    (U : OpenSubgroup (PlaceGroupPoints E GLₙ (.inr p)))
    (hU : IsCompact (U : Set (PlaceGroupPoints E GLₙ (.inr p))))
    (hUv : U.toSubgroup = glIntegralSubgroup E n p)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints E GLₙ (.inr p)) V) (hρ : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) :
    Module.finrank ℂ (fixedVectors ρ U.toSubgroup) = 0 ∨
      Module.finrank ℂ (fixedVectors ρ U.toSubgroup) = 1 :=
  Hecke.finrank_fixedVectors_eq_zero_or_one_of_corner_comm μp ρ hρ.1 U hU
    (corner_mul_comm_placeGroupPoints_generalLinear E n p μp hreg U hU hUv) hirr (hρ.2 U)

end Langlands.TraceFormula
