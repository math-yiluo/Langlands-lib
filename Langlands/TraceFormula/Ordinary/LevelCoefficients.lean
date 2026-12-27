import Langlands.TraceFormula.Ordinary.RightSections

/-! # Local and adelic matrix coefficients of a level test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CompactlySupported InnerProductSpace CategoryTheory.MonObj Pointwise

namespace Langlands.TraceFormula.Ordinary.CentralDatum.Level

open CentralFibre

universe v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {A : CentralDatum F G} {L : A.Level}

section Local

variable (π : L.Unitary.{v}) (f : L.space) (u v : π.val.model.P.space)

/-- The local test times the matrix coefficient of the selected class. -/
def matrix : LeftQuotient L.centre → ℂ :=
  descend L.centre (fun x => f.val x * ⟪u, π.val.model.act x v⟫_ℂ) (by
    intro z x
    rw [f.property.1.2.1 z x, UnitaryModel.act_mul, π.property z, inner_smul_right]
    have hz : (L.character z : ℂ) ≠ 0 := Circle.coe_ne_zero _
    field_simp)

theorem matrix_mk (x : L.Domain) : matrix π f u v (Quotient.mk _ x) =
    f.val x * ⟪u, π.val.model.act x v⟫_ℂ := rfl

variable [LocallyOfFiniteType G.X.hom] (d : L.Measures)

attribute [local instance] Measures.haar Measures.haarZ Measures.rightZ secondCountableDomain

theorem matrix_integral :
    letI := d.quot
    Integrable (matrix π f u v) d.dq ∧
      ⟪u, action d π f v⟫_ℂ = ∫ q, matrix π f u v q ∂d.dq := by
  let _ := d.quot
  let _ := d.lc
  let M := π.val.model
  let a : continuousTestSubmodule L.centre L.character := ⟨f.val, f.property.1⟩
  let g := CentralLift.compactLift d.dz L.character L.closed_centre L.continuous_character a
  have hg : CentralLift.project d.dz L.character g = f.val :=
    CentralLift.project_compactLift d.dz L.character L.closed_centre L.continuous_character a
  have hm := CentralLift.inner_integrated d.dz L.character d.dg M.continuous M.P.space
    L.centre_le ((M.hasCharacter_iff L.character).mp π.property) d.compat g v u.val
  have he : matrix π f u v = fun q : LeftQuotient L.centre =>
      CentralLift.project d.dz L.character g q.out * ⟪u.val, M.ρ q.out v.val⟫_ℂ := by
    funext q
    conv => lhs; rw [← Quotient.out_eq q, matrix_mk]
    rw [hg]
    rfl
  rw [he, action_eq d π f hg, UnitaryModel.integrated_apply]
  refine ⟨hm.1, ?_⟩
  have hi : (∫ x, g x • M.ρ x v.val ∂d.dg) =
      ((∫ x, g x • M.act x v ∂d.dg : M.P.space) : M.E) :=
    M.P.space.subtypeₗᵢ.integral_comp_comm («μ» := d.dg) (fun x => g x • M.act x v)
  rw [hi] at hm
  exact hm.2

end Local

variable (L)

local notation "H" => normOneSubgroup F G
local notation "Q" => LeftQuotient (kernel A.Z)

/-- The part of the central quotient where a level extension can contribute. -/
def levelSet : Set (Q) := {q | atPlaces F G L.V q.out.val ∈ localDomain L.V A.Z ∧
  awayPart F G L.V q.out.val ∈ (L.K : Set (awaySubgroup F G L.V)) * awayCenter L.V A.Z}

/-- The class of the chosen representative’s `V`-component when it belongs to the
local height domain, and the identity class otherwise. -/
def placeClass (q : Q) : LeftQuotient L.centre :=
  if h : atPlaces F G L.V q.out.val ∈ localDomain L.V A.Z then
    Quotient.mk _ ⟨_, h⟩
  else Quotient.mk _ 1

attribute [local instance] CentralDatum.invariant

theorem project_lift_apply (f : L.space) (x : H) :
    CentralLift.project A.dz A.onKernel (L.lift f).val x =
      extendByZero (localDomain L.V A.Z) f.val (atPlaces F G L.V x.val) *
        awayUnit L.K (awayCenter L.V A.Z) (A.ζ.comp (awayInclusion L.V A.Z))
          (awayPart F G L.V x.val) := by
  change CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) (L.lift f).val x = _
  rw [← project_normOne, ← A.project_apply (L.lift f), L.project_lift]
  rfl

theorem project_lift_zero (f : L.space) {q : Q} (hq : q ∉ L.levelSet) :
    CentralLift.project A.dz A.onKernel (L.lift f).val q.out = 0 := by
  rw [L.project_lift_apply]
  by_cases h : atPlaces F G L.V q.out.val ∈ localDomain L.V A.Z
  · rw [awayUnit_eq_zero (fun e => hq ⟨h, e⟩), mul_zero]
  · rw [extendByZero_of_notMem _ h, zero_mul]

variable {L} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : L.Unitary.{v}) (ρ : Representation ℂ (normOneSubgroup F G) E)
  (i : π.val.model.P.space →ₗᵢ[ℂ] E)

/-- The representation restricted to elements central away from `V`, in the
given isometric copy of the local space. -/
def Localizes : Prop :=
  ∀ (x : H) (y : L.Domain) (z : awayCenter L.V A.Z),
    atPlaces F G L.V x.val = y.val → awayPart F G L.V x.val = z.val →
      ∀ v, ρ x (i v) = (A.ζ (awayInclusion L.V A.Z z) : ℂ) • i (π.val.model.act y v)

variable {π ρ i}

theorem Localizes.mul_outside (h : Localizes π ρ i)
    (hi : ∀ k v, ρ (L.outsideInclusion k) (i v) = i v)
    (x : H) (y : L.Domain) (k : L.K) (z : awayCenter L.V A.Z)
    (hy : atPlaces F G L.V x.val = y.val) (hz : awayPart F G L.V x.val = k.val * z.val)
    (v : π.val.model.P.space) :
    ρ x (i v) = (A.ζ (awayInclusion L.V A.Z z) : ℂ) • i (π.val.model.act y v) := by
  let g := (L.outsideInclusion k)⁻¹ * x
  have hk : atPlaces F G L.V k.val.val = 1 := k.val.property
  have hg : atPlaces F G L.V g.val = y.val := by
    change atPlaces F G L.V (k.val.val⁻¹ * x.val) = _
    rw [map_mul, map_inv, hk, inv_one, one_mul, hy]
  have hw : awayPart F G L.V g.val = z.val := by
    have he : awayPart F G L.V k.val.val = k.val := by
      apply Subtype.ext
      change (ofPlaces F G L.V (atPlaces F G L.V k.val.val))⁻¹ * k.val.val = _
      rw [hk, map_one, inv_one, one_mul]
    have hm := congrArg Prod.snd ((placesDecomposition F G L.V).symm.map_mul k.val.val g.val)
    have he' : k.val.val * g.val = x.val :=
      congrArg Subtype.val (show L.outsideInclusion k * g = x from mul_inv_cancel_left _ _)
    rw [he'] at hm
    change awayPart F G L.V x.val = awayPart F G L.V k.val.val * awayPart F G L.V g.val at hm
    rw [he, hz] at hm
    exact (mul_left_cancel hm).symm
  calc
    _ = ρ (L.outsideInclusion k) (ρ g (i v)) := by
      rw [← Module.End.mul_apply, ← map_mul ρ, show L.outsideInclusion k * g = x from
        mul_inv_cancel_left _ _]
    _ = _ := by rw [h g y z hg hw v, map_smul, hi]

theorem Localizes.matrix_eq (h : Localizes π ρ i)
    (hi : ∀ k v, ρ (L.outsideInclusion k) (i v) = i v)
    (f : L.space) (u v : π.val.model.P.space) {q : Q} (hq : q ∈ L.levelSet) :
    CentralLift.project A.dz A.onKernel (L.lift f).val q.out * ⟪i u, ρ q.out (i v)⟫_ℂ =
      matrix π f u v (L.placeClass q) := by
  obtain ⟨hy, k, hk, z, hz, he⟩ := hq
  let w : awayCenter L.V A.Z := ⟨z, hz⟩
  let y : L.Domain := ⟨_, hy⟩
  have ha := h.mul_outside hi q.out y ⟨k, hk⟩ w rfl he.symm v
  have hu := awayUnit_mul (ζ := A.ζ.comp (awayInclusion L.V A.Z)) L.unramified hk w
  rw [L.project_lift_apply, placeClass, dite_eq_left hy, matrix_mk, extendByZero_of_mem _ hy,
    ha, inner_smul_right, i.inner_map_map, ← he, hu, MonoidHom.comp_apply]
  have hn : (A.ζ (awayInclusion L.V A.Z w) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  field_simp
  rfl

variable [LocallyOfFiniteType G.X.hom] [MeasurableSpace (LeftQuotient (kernel A.Z))]
  (d : L.Measures) (ν : Measure (LeftQuotient (kernel A.Z)))

/-- The global central quotient on the outside level set pushes forward
to the local quotient with no extra volume factor. -/
def AtLevel : Prop :=
  letI := d.quot
  MeasurableSet L.levelSet ∧ MeasurePreserving L.placeClass (ν.restrict L.levelSet) d.dq

theorem Localizes.integral (h : Localizes π ρ i)
    (hi : ∀ k v, ρ (L.outsideInclusion k) (i v) = i v)
    (hd : AtLevel d ν) (f : L.space) (u v : π.val.model.P.space) :
    (∫ q : Q, CentralLift.project A.dz A.onKernel (L.lift f).val q.out *
        ⟪i u, ρ q.out (i v)⟫_ℂ ∂ν) = ⟪u, action d π f v⟫_ℂ := by
  let _ := d.quot
  obtain ⟨hs, hp⟩ := hd
  have hm := matrix_integral π f u v d
  rw [hm.2, ← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact hm.1.aestronglyMeasurable)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L.levelSet) (by
    intro q hq
    rw [L.project_lift_zero f hq, zero_mul])]
  exact setIntegral_congr_fun hs (fun _ hq => h.matrix_eq hi f u v hq)

theorem Localizes.inner_lift [CompleteSpace E] (h : Localizes π ρ i)
    (hi : ∀ k v, ρ (L.outsideInclusion k) (i v) = i v)
    (hd : AtLevel d ν) (dg : Measure (H)) [dg.IsHaarMeasure]
    (hq : IsCompatible (kernel A.Z) dg A.dz ν)
    (hc : ∀ u, Continuous (fun x => ρ x u))
    (hz : ∀ z : kernel A.Z, ∀ v, ρ z.val v = (A.onKernel z : ℂ) • v)
    (f : L.space) (u v : π.val.model.P.space) :
    ⟪i u, ∫ x, (L.lift f).val x • ρ x (i v) ∂dg⟫_ℂ = ⟪u, action d π f v⟫_ℂ := by
  let : LocallyCompactSpace (normOneSubgroup F G) :=
    (isClosed_normOneSubgroup F G).locallyCompactSpace
  let y : (⊤ : Submodule ℂ E) := ⟨i v, trivial⟩
  exact (CentralLift.inner_integrated A.dz A.onKernel dg hc ⊤ A.central_kernel
    (fun z a _ => hz z a) hq (L.lift f).val y (i u)).2.trans (h.integral d ν hi hd f u v)

end Langlands.TraceFormula.Ordinary.CentralDatum.Level
