import Langlands.Stabilization.TwistedElliptic.ResolutionImage
import Langlands.Stabilization.TwistedElliptic.MovingPairInput
import Langlands.Stabilization.TwistedElliptic.TransportBijective

/-! # Projecting the relative complex by an anisotropic subtorus -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme Adelic


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

namespace MovingPair

variable {R} (P : R.MovingPair)

local instance pairC : Subsingleton P.pair.C := inferInstanceAs (Subsingleton PUnit.{u+1})
local instance shiftedC : Subsingleton R.shiftedPair.C := inferInstanceAs (Subsingleton PUnit.{u+1})
local instance ambientC : Subsingleton R.shiftedAmbient.C := inferInstanceAs (Subsingleton PUnit.{u+1})

/-- Vanishing in degree two for a cocycle valued in the kernel of `q`. -/
theorem boundary_of_kernel (a : Gal F × Gal F → Classes R.Tsc) (hl : IsLocallyConstant a)
    (hc : ∀ σ τ υ, classAction R.Tsc σ (a (τ,υ)) * a (σ,τ*υ) = a (σ*τ,υ) * a (σ,τ))
    (ha : ∀ p, classMap P.q (a p) = 1) :
    ∃ u : LocallyConstant (Gal F) (Classes P.K),
      ∀ σ τ, classAction R.Tsc σ (classMap P.k (u τ)) * classMap P.k (u σ) /
        classMap P.k (u (σ*τ)) = a (σ,τ) := by
  let b := Function.invFun (classMap P.k) ∘ a
  have hb (p) : classMap P.k (b p) = a p :=
    Function.invFun_eq (MonoidHom.mem_range.mp ((P.kernel _).mp (ha p)))
  have hbc (σ τ υ : Gal F) : classAction P.K σ (b (τ,υ)) * b (σ,τ*υ) =
      b (σ*τ,υ) * b (σ,τ) := by
    apply P.inj
    rw [map_mul, map_mul, classMap_action, hb, hb, hb, hb, hc]
  obtain ⟨u,hu⟩ := vanishesTwo_classes P.K P.torusK P.anisotropic b (hl.comp _) hbc
  refine ⟨u, fun σ τ => ?_⟩
  have e : classAction P.K σ (u τ) * u σ / u (σ*τ) = b (σ,τ) := hu σ τ
  rw [← classMap_action, ← map_mul, ← map_div, e, hb]

private theorem pair_discrete : R.shiftedPair.DiscreteAction := by
  refine ⟨AdelicCoefficient.isLocallyConstant_classes R.Tsc R.maxTsc.1,
    AdelicCoefficient.isLocallyConstant_classes R.V R.torusV, fun x => ?_⟩
  exact IsLocallyConstant.const x

/-- A boundary in `[Q → V]` lifts to a boundary in `[Tsc → V]` for a cycle
coming from the ambient group. -/
theorem lift_boundary (x : R.shiftedAmbient.cycles)
    (hx : P.projection.onH0 (R.shiftedAmbient.classOf x) = 1) :
    R.ambientToPair.onH0 (R.shiftedAmbient.classOf x) = 1 := by
  have hb := (QuotientGroup.eq_one_iff (P.projection.cycles x)).mp hx
  change ∃ z, P.pair.boundary z = P.projection.triples x.val at hb
  obtain ⟨⟨u,c⟩,he⟩ := hb
  change LocallyConstant (Gal F) (Classes P.Q) at u
  change Classes R.V at c
  let w : LocallyConstant (Gal F) (Classes R.Tsc) :=
    ⟨Function.surjInv P.surj ∘ u, u.isLocallyConstant.comp _⟩
  have hw (σ) : classMap P.q (w σ) = u σ := Function.surjInv_eq P.surj (u σ)
  let z := R.shiftedPair.toCycles pair_discrete (w,c)
  let y := R.ambientToPair.cycles x / z
  have hy (p) : classMap P.q (y.val.1 p) = 1 := by
    change classMap P.q ((show Classes R.Tsc from x.val.1 p) /
      (classAction R.Tsc p.1 (w p.2) * w p.1 / w (p.1 * p.2))) = 1
    rw [map_div, map_div, map_mul, classMap_action, hw, hw, hw, div_eq_one]
    exact (congrFun (congrArg Prod.fst he) p).symm
  have hy' (σ) : y.val.2.1 σ = 1 := by
    change classMap R.v (x.val.2.1 σ) /
      (classMap (R.r ≫ R.v) (w σ) * classAction R.V σ c / c) = 1
    rw [P.factor, ← classMap_comp, hw, div_eq_one]
    exact (congrFun (congrArg (fun p => p.2.1) he) σ).symm
  obtain ⟨t,ht⟩ := P.boundary_of_kernel y.val.1 y.property.1 y.property.2.2.1 hy
  have ht' (σ) : classMap P.q (classMap P.k (t σ)) = 1 :=
    (P.kernel _).mpr ⟨_,rfl⟩
  have hyb : R.shiftedPair.classOf y = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    change ∃ z, R.shiftedPair.boundary z = y.val
    refine ⟨(t.map (classMap P.k), 1), Prod.ext (funext fun p => ht p.1 p.2)
      (Prod.ext (funext fun σ => ?_) (Subsingleton.elim _ _))⟩
    change classMap (R.r ≫ R.v) (classMap P.k (t σ)) * classAction R.V σ 1 / 1 = y.val.2.1 σ
    rw [P.factor, ← classMap_comp, ht', map_one, map_one, mul_one, div_one, hy']
  have hz : R.shiftedPair.classOf z = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨(w,c),rfl⟩
  change R.shiftedPair.classOf (R.ambientToPair.cycles x) = 1
  change R.shiftedPair.classOf (R.ambientToPair.cycles x / z) = 1 at hyb
  rwa [map_div, hz, div_one] at hyb

/-- The quotient by the anisotropic torus retains the full obstruction. -/
theorem ker_projection (h : IsAnisotropic R.Ssc.toGrp) :
    P.projection.onH0.ker = R.shiftedInclusion.onH0.range := by
  apply le_antisymm
  · intro z hz
    rw [← R.degreeOneMap_ker, MonoidHom.mem_ker]
    induction z using QuotientGroup.induction_on with
    | _ x =>
      change QuotientGroup.mk' R.coverToPair.onH0.range
        (R.ambientToPair.onH0 (R.shiftedAmbient.classOf x)) = 1
      rw [P.lift_boundary x hz, map_one]
  · rw [R.range_eq_toralImage h]
    rintro _ ⟨x,hx,rfl⟩
    change P.pair.classOf (P.projection.cycles (R.shiftedInclusion.cycles x)) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    change ∃ y, P.pair.boundary y = P.projection.triples (R.shiftedInclusion.triples x.val)
    refine ⟨(1,x.val.2.2), Prod.ext (funext fun p => ?_)
      (Prod.ext (funext fun σ => ?_) (Subsingleton.elim _ _))⟩
    · change classAction P.Q p.1 1 * 1 / 1 = classMap P.q (classMap R.f (x.val.1 p))
      rw [show x.val.1 = 1 from hx, Pi.one_apply, map_one, map_one, map_one, mul_one, div_one]
    · change classMap P.d 1 * classAction R.V σ x.val.2.2 / (show Classes R.V from x.val.2.2) =
        classMap R.v (x.val.2.1 σ)
      rw [map_one, one_mul, div_eq_iff_eq_mul]
      exact x.property.2.2.2.2 σ

variable {I' G' : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I'.X.hom] [IsAffineHom I'.X.hom] {i' : I' ⟶ G'} {S : TorusResolution i'}

namespace Comparison

variable {P} {P' : S.MovingPair} (e : P.Comparison P')

private theorem bijective_of_trivial {A B : Type*} [Subsingleton A] [Subsingleton B]
    [One A] (f : A → B) : Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩

/-- The two transports intertwine the projections on total classes. -/
theorem commutes (z : R.AmbientClassH1) :
    P'.projection.onH0 (e.ambient.onH0 z) = e.target.onH0 (P.projection.onH0 z) := by
  induction z using QuotientGroup.induction_on with
  | _ x =>
    change P'.pair.classOf (P'.projection.cycles (e.ambient.cycles x)) =
      P'.pair.classOf (e.target.cycles (P.projection.cycles x))
    apply congrArg P'.pair.classOf
    apply Subtype.ext
    refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun σ => ?_) (Subsingleton.elim _ _))
    · change P'.projection.a (e.ambient.a (x.val.1 p) * e.ambient.U p.1 (x.val.2.1 p.2) *
          e.ambient.W p.1 p.2 x.val.2.2) = e.target.a (P.projection.a (x.val.1 p)) *
          e.target.U p.1 (P.projection.b (x.val.2.1 p.2)) *
          e.target.W p.1 p.2 (P.projection.c x.val.2.2)
      rw [show P.projection.c x.val.2.2 = 1 from Subsingleton.elim _ _,
        show x.val.2.2 = 1 from Subsingleton.elim _ _, map_one, map_one, mul_one, mul_one,
        map_mul, e.first, e.correction]
    · change P'.projection.b (e.ambient.b (x.val.2.1 σ) * e.ambient.V σ x.val.2.2) =
          e.target.b (P.projection.b (x.val.2.1 σ)) * e.target.V σ (P.projection.c x.val.2.2)
      rw [show P.projection.c x.val.2.2 = 1 from Subsingleton.elim _ _,
        show x.val.2.2 = 1 from Subsingleton.elim _ _, map_one, map_one, mul_one, mul_one,
        e.second]

include e in
/-- The obstruction has equal order in both resolutions. -/
theorem d_eq (hR : IsAnisotropic R.Ssc.toGrp) (hS : IsAnisotropic S.Ssc.toGrp) :
    R.d = S.d := by
  let a := MulEquiv.ofBijective e.ambient.onH0
    (e.ambient.onH0_bijective e.bijTsc e.bijT (bijective_of_trivial e.ambient.c))
  have ht := (e.target.onH0_bijective e.bijQ e.bijV (bijective_of_trivial e.target.c)).1
  have he : R.shiftedInclusion.onH0.range.map a.toMonoidHom =
      S.shiftedInclusion.onH0.range := by
    rw [← P.ker_projection hR, ← P'.ker_projection hS]
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change P'.projection.onH0 (e.ambient.onH0 x) = 1
      rw [e.commutes, MonoidHom.mem_ker.mp hx, map_one]
    · intro y hy
      obtain ⟨x,rfl⟩ := a.surjective y
      refine ⟨x, MonoidHom.mem_ker.mpr (ht ?_), rfl⟩
      rw [← e.commutes, map_one]
      exact hy
  exact Nat.card_congr (QuotientGroup.congr _ _ a he).toEquiv

end Comparison

end MovingPair

end Langlands.Stabilization.TwistedElliptic.TorusResolution

namespace Langlands.Stabilization.TwistedElliptic

/-- Compare cokernel orders through compatible projections. -/
theorem movingPairComparison : MovingPairComparisonStatement.{u} := by
  intro F _ _ I G J H _ _ _ _ i j R S P P' e hR hS
  exact e.d_eq hR hS

end Langlands.Stabilization.TwistedElliptic
