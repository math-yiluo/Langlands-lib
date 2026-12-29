import Langlands.Stabilization.TwistedElliptic.MarkedFixedRestriction
import Langlands.Stabilization.TwistedElliptic.PairTateOrbit

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusDual

open GroupScheme GeometricRoot Elliptic Elliptic.AdelicLocalization
  Elliptic.DualRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {W : Type*} [Group W] [TopologicalSpace W]
  (p : W →* Gal(AlgebraicClosure F/F)) {R S : CommGroupScheme (Spec (CommRingCat.of F))}
  (f : R.toGrp ⟶ S.toGrp)

/-- Continuous Weil cocycles with values in the kernel of the dual map. -/
def residualCycles : Subgroup (cycles p f) :=
  ((MonoidHom.snd (W → Points S) (Points R)).comp (cycles p f).subtype).ker

theorem residual_mem (a : residualCycles p f) (w : W) :
    a.val.val.1 w ∈ (pull f).ker := by
  have h : a.val.val.2 = 1 := a.property
  have e : pull f (a.val.val.1 w) = a.val.val.2⁻¹ * action R (p w) a.val.val.2 :=
    a.val.property.2.2 w
  rw [h, map_one, inv_one (G := Points R), one_mul (1 : Points R)] at e
  exact e

/-- Send a Weil cocycle with trivial vertex to the total class. -/
def residualMap : residualCycles p f →* H1 p f :=
  (classOf p f).comp (residualCycles p f).subtype

/-- A coboundary between equal vertices is already a coboundary in the kernel. -/
theorem classOf_eq_iff_residual (a b : cycles p f) (h : a.val.2 = b.val.2) :
    classOf p f a = classOf p f b ↔ ∃ t ∈ (pull f).ker,
      ∀ w, (a.val.1 w)⁻¹ * b.val.1 w = t⁻¹ * action S (p w) t := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, classOf_eq_one]
  change (∃ t, a.val⁻¹ * b.val = (weilComplex p f).boundary t) ↔ _
  constructor
  · rintro ⟨t,ht⟩
    have ht' : a.val.2⁻¹ * b.val.2 = pull f t := congrArg Prod.snd ht
    rw [h,inv_mul_cancel b.val.2] at ht'
    exact ⟨t,ht'.symm,congrFun (congrArg Prod.fst ht)⟩
  · rintro ⟨t,ht,he⟩
    refine ⟨t,Prod.ext (funext he) ?_⟩
    change a.val.2⁻¹ * b.val.2 = pull f t
    rw [h,inv_mul_cancel b.val.2, MonoidHom.mem_ker.mp ht]

theorem residualMap_eq_one (a : residualCycles p f) :
    residualMap p f a = 1 ↔ ∃ t ∈ (pull f).ker,
      ∀ w, a.val.val.1 w = t⁻¹ * action S (p w) t := by
  have he := classOf_eq_iff_residual p f 1 a.val (Eq.symm a.property)
  rw [map_one,eq_comm] at he
  change classOf p f a.val = 1 ↔ _
  simpa only [Subgroup.coe_one,Prod.fst_one,Pi.one_apply,
    inv_one (G := Points S),one_mul (M := Points S)] using he

variable {L : QuasiSplitChart F} (T : EndoscopicTorus L)
local notation "f₀" => T.R.r ≫ T.R.v

/-- Every total class trivial on the fixed subtorus admits a representative
with trivial vertex, without changing its continuity. -/
theorem residualMap_range [NumberField F] (hp : Continuous p) :
    (residualMap p f₀).range = (fixedRestriction p T).ker := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    change fixedRestriction p T (classOf p f₀ a.val) = 1
    rw [fixedRestriction_classOf, show a.val.val.2 = 1 from a.property,map_one]
  · intro z hz
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
    change fixedRestriction p T (classOf p f₀ a) = 1 at hz
    rw [fixedRestriction_classOf] at hz
    obtain ⟨t,ht⟩ := (pull_fixed_iff T a.val.2).mpr hz
    let b : cycles p f₀ := ⟨(weilComplex p f₀).boundary t,
      boundary_mem p f₀ hp T.R.torusV t⟩
    have hb : classOf p f₀ b = 1 := (classOf_eq_one p f₀ b).mpr ⟨t,rfl⟩
    have hv : a * b⁻¹ ∈ residualCycles p f₀ := by
      change a.val.2 * (pull f₀ t)⁻¹ = 1
      rw [ht,mul_inv_cancel a.val.2]
    refine ⟨⟨a * b⁻¹,hv⟩,?_⟩
    change classOf p f₀ (a * b⁻¹) = classOf p f₀ a
    rw [map_mul,map_inv (classOf p f₀) b,hb,inv_one,mul_one]

/-- The ordinary first cohomology of the dual kernel identifies the ambiguity
of a prescribed fixed restriction. -/
def residualEquiv [NumberField F] (hp : Continuous p) :
    (residualCycles p f₀ ⧸ (residualMap p f₀).ker) ≃* (fixedRestriction p T).ker :=
  (QuotientGroup.quotientKerEquivRange (residualMap p f₀)).trans
    (MulEquiv.subgroupCongr (residualMap_range p T hp))

theorem fixedRestriction_injective [NumberField F] (hp : Continuous p)
    (hs : Function.Surjective (push f₀)) : Function.Injective (fixedRestriction p T) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  have h : a ∈ (residualMap p f₀).range := by rw [residualMap_range p T hp]; exact ha
  obtain ⟨z,rfl⟩ := h
  apply (residualMap_eq_one p f₀ z).mpr
  refine ⟨1, (pull f₀).ker.one_mem, fun w => ?_⟩
  rw [map_one,inv_one (G := Points T.R.V),one_mul (1 : Points T.R.V)]
  refine MonoidHom.ext fun x => ?_
  obtain ⟨y,rfl⟩ := hs x
  exact DFunLike.congr_fun (MonoidHom.mem_ker.mp (residual_mem p f₀ z w)) y

theorem fixedRestriction_injective_of_imageProjection [NumberField F] (hp : Continuous p)
    (ht : IsOfFinOrder T.twistX) (h : ∀ x, T.imageProjection x = 0) :
    Function.Injective (fixedRestriction p T) := by
  apply fixedRestriction_injective p T hp
  intro x
  obtain ⟨u,hu⟩ := (T.imageProjection_eq_zero_iff ht x.toAdd).mp (h x.toAdd)
  exact ⟨ofAdd u,congrArg ofAdd hu⟩

end Langlands.Stabilization.TwistedElliptic.TorusDual
