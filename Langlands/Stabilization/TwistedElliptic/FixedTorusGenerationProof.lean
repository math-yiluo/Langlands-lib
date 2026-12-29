import Langlands.Stabilization.TwistedElliptic.FixedRootDifference
import Langlands.Stabilization.TwistedElliptic.FixedTorusGeneration
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsTwist
import Langlands.Stabilization.TwistedElliptic.CentralRootKernel
import Langlands.Stabilization.TwistedElliptic.WeylComparisonPoints
import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceReduction
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusGeometricProof
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.Representation.CommutatorTwistModel
import Mathlib.Algebra.Category.Grp.Injective

/-! # Lifting fixed torus points modulo the center -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FixedTorusGeneration

/-- First descend through the kernel and then extend from the image by divisibility. -/
theorem extend {M N A : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
    [DivisibleBy A ℤ] (f : M →+ N) (u : M →+ A) (h : f.ker ≤ u.ker) :
    ∃ v : N →+ A, ∀ x, v (f x) = u x := by
  let g : f.range →+ A := (QuotientAddGroup.lift f.ker u h).comp
    (QuotientAddGroup.quotientKerEquivRange f).symm.toAddMonoidHom
  obtain ⟨v, hv⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    f.range.subtype Subtype.val_injective g
  refine ⟨v, fun x => ?_⟩
  have he : (QuotientAddGroup.quotientKerEquivRange f).symm ⟨f x, x, rfl⟩ =
      (x : M ⧸ f.ker) := (AddEquiv.symm_apply_eq _).mpr rfl
  simpa only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, g,
    AddEquiv.coe_toAddMonoidHom, he, QuotientAddGroup.lift_mk] using
    DFunLike.congr_fun hv ⟨f x, x, rfl⟩

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L}

local notation "F̄" => AlgebraicClosure F

open EndoscopicTorus in
/-- Evaluation at a fixed point kills the kernel of restriction on the root lattice. -/
theorem eval_kernel [CharZero F] (g : T.Geom) (t : T.Points) (ht : onPoints T.twistT.inv t = t)
    (χ : Ch T.R.T) (hx : χ ∈ g.P.rootSpan ℤ) (hr : resCh (T := T) χ = resCh (T := T) 0) :
    evAdd t χ = 0 := by
  have := g.reduced
  have hn (i : g.J) : g.P.toLinearMap χ (g.twist.Nc i) = 0 := by
    rw [g.pairing_Nc χ 0 hr i, map_zero, LinearMap.zero_apply]
  obtain ⟨z, _, hz⟩ := g.twist.root_difference χ hx hn
  have he : evAdd t (g.twist.θ z) = evAdd t z := by
    change Additive.ofMul (value (T.twistCh z) t) = Additive.ofMul (value z t)
    rw [T.twistCh_apply, value_comp, ht]
  rw [← hz, map_sub, he, sub_self]

/-- The extension of the prescribed character values is represented by a point of the
fixed torus in the simply connected cover. -/
theorem realize (v : Ch T.Usc →+ Additive F̄ˣ) :
    ∃ y : Adelic.Points T.Usc F̄, ∀ χ, value χ y = (v χ).toMul := by
  have hs : IsSplitTorus (geometric T.Usc).toGrp :=
    toriAreSplit_of_isSepClosed F̄ _ T.torusUsc.baseChange
  obtain ⟨z, hz⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq
    (k := F) (L := F̄) (T := T.Usc) hs v
  refine ⟨Lie.affineBaseChangeEquiv F F̄ T.Usc.toGrp F̄ z, fun χ => ?_⟩
  rw [value, MulEquiv.symm_apply_apply]
  exact hz χ

open EndoscopicTorus in
/-- Every fixed point has the same root values as an image from the fixed cover torus. -/
theorem match_roots [CharZero F] (g : T.Geom) (t : T.Points) (ht : onPoints T.twistT.inv t = t) :
    ∃ y : Adelic.Points T.Usc F̄, ∀ i, value (g.P.root i) (onPoints T.R.r (onPoints T.j y)) =
      value (g.P.root i) t := by
  let R := g.P.rootSpan ℤ
  let f : R →+ Ch T.Usc := AddMonoidHom.mk' (fun x => resCh (T := T) x.val)
    (fun x y => resCh_add (T := T) x.val y.val)
  let u : R →+ Additive F̄ˣ := (evAdd t).comp R.subtype.toAddMonoidHom
  have h : f.ker ≤ u.ker := by
    intro x hx
    apply eval_kernel g t ht x.val x.property
    exact (AddMonoidHom.mem_ker.mp hx).trans (map_zero f).symm
  let : DivisibleBy (Additive F̄ˣ) ℤ := CommutatorTwistModel.divisibleBy_additive_units
  obtain ⟨v, hv⟩ := extend f u h
  obtain ⟨y, hy⟩ := realize (T := T) v
  refine ⟨y, fun i => ?_⟩
  let x : R := ⟨g.P.root i, Submodule.subset_span ⟨i, rfl⟩⟩
  have he := (hy (f x)).trans (congrArg Additive.toMul (hv x))
  change value (resCh (T := T) (g.P.root i)) y = value (g.P.root i) t at he
  rwa [resCh, value_comp, value_comp] at he

/-- Read a point of the fixed group as a torus point fixed by the inverse twist. -/
theorem fixed_point (T : EndoscopicTorus L) (x : Geom T.I) :
    ∃ t : T.Points, T.incl t = onPoints T.i x ∧ onPoints T.twistT.inv t = t := by
  obtain ⟨⟨t, ht⟩, he⟩ := (T.fixed _ (x ≫ T.i.hom.hom)).mp ⟨x, rfl⟩
  refine ⟨t, ht, T.incl_injective ?_⟩
  change T.incl t = onPoints T.i x at ht
  rw [EndoscopicSpaceReduction.incl_onPoints_twist_inv, ht]
  change (x ≫ T.i.hom.hom) ≫ L.twist.inv.hom.hom = x ≫ T.i.hom.hom
  exact (congrArg (fun a => a ≫ L.twist.inv.hom.hom) he).symm.trans (by
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id])

end FixedTorusGeneration

/-- Agreement of all root values puts the discrepancy in the center. -/
theorem fixedTorusGeneration : FixedTorusGenerationStatement.{u} := by
  intro F _ _ L T x
  obtain ⟨t, he, ht⟩ := FixedTorusGeneration.fixed_point T x
  obtain ⟨g⟩ := T.nonempty_geom
  obtain ⟨y, hy⟩ := FixedTorusGeneration.match_roots g t ht
  refine ⟨y, ?_⟩
  rw [← he, StableIndexCount.onPoints_comp, StableIndexCount.onPoints_comp,
    EndoscopicTorus.incl, ← div_eq_mul_inv, ← map_div]
  apply (centralRootKernel L.quasiSplit.isConnectedReductive T.R.t T.R.maxT _).mpr
  rw [g.pairs_eq]
  rintro _ ⟨i, rfl⟩
  exact (ev_div (g.P.root i) _ _).trans (div_eq_one.mpr (hy i).symm)

end Langlands.Stabilization.TwistedElliptic
