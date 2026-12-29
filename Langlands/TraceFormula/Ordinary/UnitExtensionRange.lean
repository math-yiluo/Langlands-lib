import Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete

/-! # Image of the extension by the outside unit at a fixed level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Ordinary.Spectral

namespace Langlands.TraceFormula.Ordinary

open CentralFibre
universe w
variable {F : Type} [Field F] [NumberField F]

namespace CentralDatum.Level

attribute [local instance] CentralDatum.invariant CentralDatum.finite
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {A : CentralDatum F G} (L : A.Level)

local notation "W" => awaySubgroup F G L.V

/-- Support in the product of the outside level with the centre, and invariance
under right translation by that level, both on the projected function. -/
def HasUnitOutside (g : A.project.range) : Prop :=
  (∀ x : domain A.Z, g.val x ≠ 0 → awayPart F G L.V x.val ∈
    (L.K : Set W) * (awayCenter L.V A.Z : Set W)) ∧
  ∀ (x : domain A.Z) (k : W) (hk : k ∈ L.K),
    g.val (x * ofNormOne A.Z ⟨k.val, level_mem_normOne L hk⟩) = g.val x

theorem extend_restrict (g : A.project.range) (h : L.HasUnitOutside g) :
    extend L.V A.Z L.K A.ζ (fun p => g.val (levelInclusion L p)) = g.val := by
  funext x
  rw [extend_apply]
  by_cases hw : awayPart F G L.V x.val ∈ (L.K : Set W) * (awayCenter L.V A.Z : Set W)
  · obtain ⟨k, hk, w, hw, he⟩ := hw
    let z : awayCenter L.V A.Z := ⟨w, hw⟩
    let a := awayInclusion L.V A.Z z
    let y := ofNormOne A.Z ⟨k.val, level_mem_normOne L hk⟩
    have hx : ofPlaces F G L.V (atPlaces F G L.V x.val) * (k.val * w.val) = x.val :=
      (congrArg (fun b : W => ofPlaces F G L.V (atPlaces F G L.V x.val) * b.val) he).trans
        ((placesDecomposition F G L.V).apply_symm_apply x.val)
    have hp : atPlaces F G L.V x.val ∈ localDomain L.V A.Z := by
      have hm := (domain A.Z).mul_mem y.property (ofCentral A.Z a).property
      exact ((domain A.Z).mul_mem_cancel_right hm).mp (hx.symm ▸ x.property)
    let p : localDomain L.V A.Z := ⟨_, hp⟩
    have hx' : ofCentral A.Z a * (levelInclusion L p * y) = x := by
      apply Subtype.ext
      change a.val * (ofPlaces F G L.V p.val * k.val) = x.val
      rw [← Subgroup.mem_center_iff.mp (A.central a.property), mul_assoc]
      exact hx
    have hz : g.val (ofCentral A.Z a * (levelInclusion L p * y)) =
        (A.ζ a : ℂ)⁻¹ * g.val (levelInclusion L p * y) := by
      obtain ⟨f, hf⟩ := g.property
      rw [← hf]
      exact project_mul A.Z A.dz A.ζ f.val a _
    rw [hx', h.2 _ k hk] at hz
    rw [extendByZero_of_mem _ hp, ← he,
      awayUnit_mul (ζ := A.ζ.comp (awayInclusion L.V A.Z)) L.unramified hk z, mul_comm]
    exact hz.symm
  · rw [awayUnit_eq_zero hw, mul_zero]
    exact (not_ne_iff.mp (fun hn => hw (h.1 x hn))).symm

variable [LocallyOfFiniteType G.X.hom]

theorem mem_adelic_range (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G)))
    (g : A.project.range) : g ∈ L.adelic.range ↔ L.HasUnitOutside g := by
  constructor
  · rintro ⟨f, rfl⟩
    have h : Enlarges L L := by
      refine ⟨le_rfl, ?_, fun k hk => ⟨k, hk, rfl⟩⟩
      intro k hk
      have he : awayPart F G L.V k.val = k := by
        apply Subtype.ext
        change (ofPlaces F G L.V (atPlaces F G L.V k.val))⁻¹ * k.val = k.val
        rw [show atPlaces F G L.V k.val = 1 from k.property, map_one, inv_one, one_mul]
      rwa [he]
    exact ⟨fun _ => h.support f, fun x _ hk => h.right_mul f x hk⟩
  · intro h
    obtain ⟨f, hf⟩ := g.property
    have he : A.project f = extend L.V A.Z L.K A.ζ (levelSlice L f) := by
      unfold levelSlice
      rw [hf]
      exact (L.extend_restrict g h).symm
    exact ⟨⟨levelSlice L f, (L.mem_space _).mpr
      ⟨levelSlice_mem_continuous L hd f, f, he⟩⟩, Subtype.ext (he.symm.trans hf)⟩

end CentralDatum.Level

namespace DiscreteSystem.Level

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} (L : D.Level)
attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom

/-- The space of projected adelic Hecke functions with the prescribed outside unit. -/
def unitSpace : Submodule ℂ (AdelicDiscrete.Tests D) :=
  (AdelicDiscrete.extend L).range

theorem mem_unitSpace (g : AdelicDiscrete.Tests D) :
    g ∈ L.unitSpace ↔ ∀ i, (L.test i).HasUnitOutside (g i) := by
  constructor
  · rintro ⟨f, rfl⟩ i
    exact ((L.test i).mem_adelic_range (DiscreteCoverage.closed D i) _).mp ⟨f i, rfl⟩
  · intro h
    choose f hf using fun i =>
      ((L.test i).mem_adelic_range (DiscreteCoverage.closed D i) (g i)).mpr (h i)
    exact ⟨f, funext hf⟩

/-- Extension by the unit is a linear equivalence onto this subspace. -/
def unitEquiv : L.Tests ≃ₗ[ℂ] L.unitSpace :=
  LinearEquiv.ofInjective (AdelicDiscrete.extend L) fun _ _ h =>
    funext fun i => (L.test i).adelic_injective (congrFun h i)

theorem unitEquiv_apply (f : L.Tests) : (L.unitEquiv f).val = AdelicDiscrete.extend L f := rfl

end DiscreteSystem.Level

end Langlands.TraceFormula.Ordinary
