import Langlands.Stabilization.TwistedElliptic.PairTateInflate
import Langlands.Endoscopy.Rigid.KottwitzFinite

/-! # The degree-two cocharacter map for a torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

section Tensor

universe u

open Tate

variable {G : Type u} [Group G] [Fintype G]
  (A D : Rep.{u} IntegralScalar.{u} G) [Module.Free IntegralScalar.{u} D]

/-- In degree two every tensor cocycle is cohomologous to the
fundamental cocycle tensored with an invariant. -/
theorem tensor_surj (a : cocycles₂ A) (ha : IsTateClass A (H2π A a)) (z : cocycles₂ (A ⊗ D)) :
    ∃ (m : D.ρ.invariants) (b : G → A ⊗[IntegralScalar.{u}] D), ∀ g h,
      a (g,h) ⊗ₜ[IntegralScalar.{u}] m.val + b (g * h) =
        b g + (A ⊗ D).ρ g (b h) + z (g,h) := by
  let e := ((TateCohomology.isoGroupCohomology 2).app (A ⊗ D)).toLinearEquiv
  let i := tateDegreeIso (A ⊗ D) (show (2 : ℤ) = 2 + 0 by decide)
  obtain ⟨v, hv⟩ := (freeTensorCup G A D _ ha 0).2 (i.hom (e.symm (H2π _ z)))
  obtain ⟨m, rfl⟩ := zeroClass_surjective D v
  rw [tensorH2Cup, tensorCup_invariantRight] at hv
  let f := tensorInvariantRight A D m
  have hc : groupCohomology.map (MonoidHom.id G) f 2 (H2π A a) = H2π _ z := by
    apply e.symm.injective
    apply i.toLinearEquiv.injective
    have he := ConcreteCategory.congr_hom (ordinaryToTate_naturality f 2) (H2π A a)
    exact (congrArg (fun t => i.hom t) he).trans hv
  exact ⟨m, (map_H2π_eq_H2π_iff (MonoidHom.id G) f a z).mp hc⟩

end Tensor

namespace AtLevel

attribute [local instance] level_numberField levelFintype singleB singleC

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (a : cocycles₂ (classRep F E))

/-- Insert the degree-two cochain of an invariant cocharacter in the
complex with just the source torus. -/
def singleCycle (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s) : (single S).cycles :=
  ⟨(two E hs a s, 1, 1), two_lc E hs a s, IsLocallyConstant.one, two_cocycle E hs a s hi,
    fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

def twoClass (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s) : (single S).H0 :=
  (single S).classOf (singleCycle E hs a s hi)

theorem project_total (s : latRep F S E) (x : latRep F T E)
    (hi : ∀ g, (latRep F S E).ρ g s = s) (hn : post f E s = norm E x) :
    (project f).onH0 ((pair f).classOf (total f E hs ht a s x hi hn)) = twoClass E hs a s hi := by
  change (single S).classOf ((project f).cycles _) = _
  exact congrArg (single S).classOf (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)))

theorem singleMap_twoClass (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s)
    (hj : ∀ g, (latRep F T E).ρ g (post f E s) = post f E s) :
    (singleMap f).onH0 (twoClass E hs a s hi) = twoClass E ht a (post f E s) hj := by
  change (single T).classOf ((singleMap f).cycles (singleCycle E hs a s hi)) = _
  exact congrArg (single T).classOf (Subtype.ext (Prod.ext (funext (two_map f E hs ht a s))
    (Subsingleton.elim _ _)))

theorem twoClass_norm (x : latRep F S E) :
    twoClass E hs a (norm E x) (norm_invariant E x) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨(⟨one E hs a x, one_lc E hs a x⟩, 1), Prod.ext ?_ (Subsingleton.elim _ _)⟩
  exact funext fun p => div_eq_iff_eq_mul.mpr (one_boundary E hs a x p.1 p.2)

variable (c : RelativeIdeleCocycle F E) (hc : c.cohomologyClass = arithmeticClasses F E)

include hc in
/-- A cycle with a finite-level tensor representative has a cocharacter
representative at the same level. -/
theorem twoClass_of_tensor (y : (single S).cycles) (z : cocycles₂ (tensorRep F S E))
    (hz : ∀ σ τ : Gal F, y.val.1 (σ,τ) =
      (evalTensor F S E hs (z (resE F E σ,resE F E τ))).toMul) :
    ∃ (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s),
      twoClass E hs c.toCocycle₂ s hi = (single S).classOf y := by
  let _ : Module.Free Tate.IntegralScalar.{0} (latRep F S E) :=
    TorusPointsTensorGalois.latticeRepresentation_free F E S hs
  have ha : Tate.IsTateClass (classRep F E) (H2π _ c.toCocycle₂) := by
    change Tate.IsTateClass _ c.cohomologyClass
    rw [hc]
    exact arithmetic_isTateClass F E
  obtain ⟨m, b, hb⟩ := tensor_surj (classRep F E) (latRep F S E) c.toCocycle₂ ha z
  refine ⟨m.val, m.property, QuotientGroup.eq_iff_div_mem.mpr ?_⟩
  let u (σ : Gal F) := (evalTensor F S E hs (b (resE F E σ))).toMul
  have hu : IsLocallyConstant u :=
    (resE_isLocallyConstant F E).comp fun g => (evalTensor F S E hs (b g)).toMul
  refine ⟨(⟨u, hu⟩, 1), Prod.ext ?_ (Subsingleton.elim _ _)⟩
  funext p
  change p.1 • u p.2 * u p.1 / u (p.1 * p.2) = two E hs c.toCocycle₂ m.val (p.1,p.2) /
    (show TorusAdeleQuotient F S from y.val.1 (p.1,p.2))
  rw [hz, div_eq_div_iff_mul_eq_mul, mul_comm (p.1 • _)]
  simp only [u, two, map_mul]
  apply Additive.ofMul.injective
  rw [ofMul_mul, ofMul_mul, ofMul_mul, ← evalTensor_equivariant,
    ofMul_toMul, ofMul_toMul, ofMul_toMul, ofMul_toMul, ← map_add, ← map_add, ← map_add, hb]

include hc in
/-- A boundary witness evaluated at the same splitting level forces
the invariant cocharacter to be a norm. -/
theorem norm_of_tensorBoundary (hS : IsTorus S.toGrp)
    (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s)
    (b : Gal(E/F) → tensorRep F S E)
    (hb : ∀ σ τ : Gal F,
      σ • (evalTensor F S E hs (b (resE F E τ))).toMul *
        (evalTensor F S E hs (b (resE F E σ))).toMul /
          (evalTensor F S E hs (b (resE F E (σ * τ)))).toMul = two E hs c.toCocycle₂ s (σ,τ)) :
    ∃ x, norm E x = s := by
  let _ : Module.Free Tate.IntegralScalar.{0} (latRep F S E) :=
    TorusPointsTensorGalois.latticeRepresentation_free F E S hs
  have ha : Tate.IsTateClass (classRep F E) (H2π _ c.toCocycle₂) := by
    change Tate.IsTateClass _ c.cohomologyClass
    rw [hc]
    exact arithmetic_isTateClass F E
  have h : ∀ g h, (tensorRep F S E).ρ g (b h) - b (g * h) + b g =
      c.toCocycle₂ (g,h) ⊗ₜ s := by
    intro g h
    have hsur : Function.Surjective (resE F E) :=
      AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)
    obtain ⟨σ, rfl⟩ := hsur g
    obtain ⟨τ, rfl⟩ := hsur h
    have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hS
    apply evalTensor_injective F S E hs
    rw [sub_add_eq_add_sub, map_sub, map_add, evalTensor_equivariant, ← map_mul]
    exact congrArg Additive.ofMul (hb σ τ)
  obtain ⟨x, hx⟩ := Endoscopy.Rigid.KottwitzFinite.norm_of_boundary
    (classRep F E) (latRep F S E) c.toCocycle₂ ha ⟨s, hi⟩ b h
  exact ⟨x, by simpa only [norm, Representation.norm, LinearMap.sum_apply] using hx⟩

variable (L : Level F) [Algebra E L] [IsScalarTower F E L] [IsScalarTower E L (AlgebraicClosure F)]
  (hsL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
  (d : RelativeIdeleCocycle F L) (hd : d.cohomologyClass = arithmeticClasses F L)

include hc hd in
theorem twoClass_inflate (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s) :
    twoClass L hsL d.toCocycle₂ (Module.finrank E L • latInclusion F S E L s)
      (fun g => by rw [map_nsmul, fixed_lat E hs L s hi]) = twoClass E hs c.toCocycle₂ s hi := by
  obtain ⟨b, hb⟩ := inflation_cochain E L c d hc hd
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨(⟨correction₁ L hsL b (latInclusion F S E L s), correction₁_lc L hsL b _⟩, 1),
    Prod.ext ?_ (Subsingleton.elim _ _)⟩
  exact funext fun p => two_inflate E hs L hsL c d b hb s hi p.1 p.2

end AtLevel

end Langlands.Stabilization.TwistedElliptic.TorusClass
