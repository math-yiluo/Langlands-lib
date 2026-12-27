import Langlands.TraceFormula.Ordinary.LevelCoefficients

/-! # Central quotient comparison for possibly reducible local sections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CompactlySupported InnerProductSpace CategoryTheory.MonObj Pointwise

namespace Langlands.TraceFormula.Ordinary.CentralDatum.Level

open CentralFibre

universe v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)
  (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A strongly continuous action on a local space with the required central character.
No irreducibility is needed for induction to the ambient group. -/
structure SectionAction where
  ρ : Representation ℂ L.Domain V
  continuous : ∀ v, Continuous (fun x => ρ x v)
  central : ∀ z : L.centre, ∀ v, ρ z.val v = (L.character z : ℂ) • v

namespace SectionAction

variable {V L} (P : L.SectionAction V)

/-- Descent of a test times a matrix coefficient to the local central quotient. -/
def matrix (f : L.space) (u v : V) : LeftQuotient L.centre → ℂ :=
  descend L.centre (fun x => f.val x * ⟪u, P.ρ x v⟫_ℂ) (by
    intro z x
    rw [f.property.1.2.1 z x, map_mul, Module.End.mul_apply, P.central, inner_smul_right]
    have hz : (L.character z : ℂ) ≠ 0 := Circle.coe_ne_zero _
    field_simp)

theorem matrix_mk (f : L.space) (u v : V) (x : L.Domain) :
    P.matrix f u v (Quotient.mk _ x) = f.val x * ⟪u, P.ρ x v⟫_ℂ := rfl

local notation "H" => normOneSubgroup F G
local notation "Q" => LeftQuotient (kernel A.Z)

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Representation ℂ (normOneSubgroup F G) E) (i : V →ₗᵢ[ℂ] E)

/-- Intertwining on the norm-one group at elements central outside the level. -/
def Localizes : Prop :=
  ∀ (x : H) (y : L.Domain) (z : awayCenter L.V A.Z),
    atPlaces F G L.V x.val = y.val → awayPart F G L.V x.val = z.val →
      ∀ v, ρ x (i v) = (A.ζ (awayInclusion L.V A.Z z) : ℂ) • i (P.ρ y v)

variable {P ρ i}

theorem Localizes.mul_outside (h : P.Localizes ρ i)
    (hi : ∀ k v, ρ (L.outsideInclusion k) (i v) = i v)
    (x : H) (y : L.Domain) (k : L.K) (z : awayCenter L.V A.Z)
    (hy : atPlaces F G L.V x.val = y.val) (hz : awayPart F G L.V x.val = k.val * z.val)
    (v : V) :
    ρ x (i v) = (A.ζ (awayInclusion L.V A.Z z) : ℂ) • i (P.ρ y v) := by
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

theorem Localizes.matrix_eq (h : P.Localizes ρ i)
    (hi : ∀ k v, ρ (L.outsideInclusion k) (i v) = i v)
    (f : L.space) (u v : V) {q : Q} (hq : q ∈ L.levelSet) :
    CentralLift.project A.dz A.onKernel (L.lift f).val q.out * ⟪i u, ρ q.out (i v)⟫_ℂ =
      P.matrix f u v (L.placeClass q) := by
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

attribute [local instance] Measures.haar Measures.haarZ Measures.rightZ secondCountableDomain
  CentralDatum.invariant

variable [LocallyOfFiniteType G.X.hom] [CompleteSpace V] (d : L.Measures)

theorem matrix_integrable (P : L.SectionAction V) (f : L.space) (u v : V) :
    letI := d.quot
    Integrable (P.matrix f u v) d.dq := by
  let _ := d.quot
  let _ := d.lc
  let a : continuousTestSubmodule L.centre L.character := ⟨f.val, f.property.1⟩
  let g := CentralLift.compactLift d.dz L.character L.closed_centre L.continuous_character a
  have hg : CentralLift.project d.dz L.character g = f.val :=
    CentralLift.project_compactLift d.dz L.character L.closed_centre L.continuous_character a
  let y : (⊤ : Submodule ℂ V) := ⟨v, trivial⟩
  have hm := (CentralLift.inner_integrated d.dz L.character d.dg P.continuous ⊤
    L.centre_le (fun z b _ => P.central z b) d.compat g y u).1
  rw [hg] at hm
  refine hm.congr (Filter.Eventually.of_forall fun q => ?_)
  conv => rhs; rw [← Quotient.out_eq q, matrix_mk]

variable [MeasurableSpace (LeftQuotient (kernel A.Z))] (ν : Measure (LeftQuotient (kernel A.Z)))

theorem Localizes.inner_lift [CompleteSpace E] (h : P.Localizes ρ i)
    (hi : ∀ k v, ρ (L.outsideInclusion k) (i v) = i v)
    (hd : AtLevel d ν) (dg : Measure (H)) [dg.IsHaarMeasure]
    (hq : IsCompatible (kernel A.Z) dg A.dz ν)
    (hc : ∀ u, Continuous (fun x => ρ x u))
    (hz : ∀ z : kernel A.Z, ∀ v, ρ z.val v = (A.onKernel z : ℂ) • v)
    (f : L.space) (u v : V) :
    letI := d.quot
    ⟪i u, ∫ x, (L.lift f).val x • ρ x (i v) ∂dg⟫_ℂ = ∫ q, P.matrix f u v q ∂d.dq := by
  let _ := d.quot
  let : LocallyCompactSpace (normOneSubgroup F G) :=
    (isClosed_normOneSubgroup F G).locallyCompactSpace
  let y : (⊤ : Submodule ℂ E) := ⟨i v, trivial⟩
  refine (CentralLift.inner_integrated A.dz A.onKernel dg hc ⊤ A.central_kernel
    (fun z a _ => hz z a) hq (L.lift f).val y (i u)).2.trans ?_
  obtain ⟨hs, hp⟩ := hd
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact (matrix_integrable d P f u v).aestronglyMeasurable)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L.levelSet) (by
    intro q hq
    rw [L.project_lift_zero f hq, zero_mul])]
  exact setIntegral_congr_fun hs (fun _ hq => h.matrix_eq hi f u v hq)

end SectionAction
end Langlands.TraceFormula.Ordinary.CentralDatum.Level
