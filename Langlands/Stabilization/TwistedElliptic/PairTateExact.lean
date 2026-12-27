import Langlands.Stabilization.TwistedElliptic.PairTateExhaust

/-! # Injectivity and exhaustion for the comparison of a pair of tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global Representation Multiplicative
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace AtLevel

attribute [local instance] level_numberField levelFintype pairC

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp) (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (c : RelativeIdeleCocycle F E) (hc : c.cohomologyClass = arithmeticClasses F E)

/-- The torus Tate class on a norm-zero representative at a splitting level. -/
def normZeroClass (x : latRep F T E) (hx : norm E x = 0) : TorusAdeleH1 F T :=
  tate hT (ofAdd (levelTransport F T E ht ⟨_, mk_mem_torsion F T E x hx⟩))

theorem normZeroClass_surj (y : TorusAdeleH1 F T) :
    ∃ (x : latRep F T E) (hx : norm E x = 0), normZeroClass hT E ht x hx = y := by
  obtain ⟨η, rfl⟩ := (tate hT).surjective y
  obtain ⟨ξ, hξ⟩ := (levelTransport F T E ht).surjective η.toAdd
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective _ ξ.val
  obtain ⟨a, ha⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F E)
  choose b hb using fun p => QuotientGroup.mk_surjective (a p)
  have hn : norm E x = 0 := (levelDuality_witness F T E ht a ha b hb ξ x hx).1
  refine ⟨x, hn, congrArg (tate hT) (congrArg ofAdd ?_)⟩
  exact (congrArg (levelTransport F T E ht) (Subtype.ext hx)).trans hξ

theorem normZeroClass_inj (x y : latRep F T E) (hx : norm E x = 0) (hy : norm E y = 0)
    (he : normZeroClass hT E ht x hx = normZeroClass hT E ht y hy) :
    coinv (T := T) E x = coinv (T := T) E y := by
  exact congrArg Subtype.val ((levelTransport F T E ht).injective
    (ofAdd.injective ((tate hT).injective he)))

omit [NumberField F] in
theorem norm_post_zero (x : latRep F S E) (hx : norm E x = 0) : norm E (post f E x) = 0 := by
  rw [← post_norm, hx, map_zero]

theorem normZeroClass_natural (x : latRep F S E) (hx : norm E x = 0) :
    mapOne f (normZeroClass hS E hs x hx) =
      normZeroClass hT E ht (post f E x) (norm_post_zero f E x hx) := by
  unfold normZeroClass
  rw [tate_natural f hS hT]
  apply congrArg (tate hT)
  apply toAdd.injective
  apply Subtype.ext
  let ξ : levelTorsion F S E := ⟨_, mk_mem_torsion F S E x hx⟩
  let η : levelTorsion F T E := ⟨_, mk_mem_torsion F T E (post f E x) (norm_post_zero f E x hx)⟩
  change Coinvariants.map _ _ (cocharacterMap f) (levelTransport F S E hs ξ).val =
    (levelTransport F T E ht η).val
  rw [levelTransport_val F S E hs ξ x rfl, levelTransport_val F T E ht η (post f E x) rfl,
    Coinvariants.map_mk]
  exact congrArg (Coinvariants.mk (geometricAction F T))
    (TorusShaLattice.towerExtension_comp E.1 S (D := T) (Additive.ofMul f) x).symm

include hS hs in
theorem of_edge_eq_one (x : latRep F T E) (hx : norm E x = 0)
    (he : edge f (normZeroClass hT E ht x hx) = 1) :
    ∃ y : latRep F S E, norm E y = 0 ∧ coinv (T := T) E x = coinv (T := T) E (post f E y) := by
  have h : normZeroClass hT E ht x hx ∈ (mapOne f).range := by
    rw [← edge_ker, MonoidHom.mem_ker, he]
  obtain ⟨z, hz⟩ := h
  obtain ⟨y, hy, rfl⟩ := normZeroClass_surj hS E hs z
  rw [normZeroClass_natural f hS hT E hs ht] at hz
  exact ⟨y, hy, normZeroClass_inj hT E ht _ _ hx _ hz.symm⟩

include hS hT hc in
theorem of_total_eq_one (s : latRep F S E) (x : latRep F T E)
    (hi : ∀ g, (latRep F S E).ρ g s = s) (hn : post f E s = norm E x)
    (he : (pair f).classOf (total f E hs ht c.toCocycle₂ s x hi hn) = 1) :
    ∃ u : latRep F S E, s = norm E u ∧ coinv (T := T) E x = coinv (T := T) E (post f E u) := by
  have hh := congrArg (project f).onH0 he
  rw [project_total, map_one, twoClass_eq_one_iff hS E hs c hc] at hh
  obtain ⟨u, rfl⟩ := hh
  let t : latRep F T E := post f E u
  have hy : post f E (norm E u) = norm E t := post_norm f E u
  have hx : norm E (x - t) = 0 := by rw [norm_sub, ← hn, hy, sub_self]
  have hn' : post f E 0 = norm E (x - t) := by rw [map_zero, hx]
  have hadd := congrArg (pair f).classOf
    (total_add f E hs ht c.toCocycle₂ 0 (norm E u) (x - t) t
      (fun _ => map_zero _) hn' (norm_invariant E u) hy)
  rw [map_mul, total_norm, mul_one, total_zero_left f E hs ht hT c hc _ hn'
    ⟨_, mk_mem_torsion F T E _ hx⟩ rfl] at hadd
  have h : edge f (normZeroClass hT E ht (x - t) hx) = 1 := by
    apply hadd.symm.trans
    simpa only [zero_add, sub_add_cancel] using he
  obtain ⟨y, hy₀, hy'⟩ := of_edge_eq_one f hS hT E hs ht _ hx h
  refine ⟨y + u, by rw [norm_add, hy₀, zero_add], ?_⟩
  rw [map_sub] at hy'
  rw [map_add, map_add, ← hy']
  exact (sub_add_cancel (coinv (T := T) E x) (coinv (T := T) E t)).symm

include hS in
/-- No additional relations arise from passing to absolute Galois cochains. -/
theorem compare_injective : Function.Injective (compare f E hs ht c hT hc) := by
  rw [injective_iff_map_eq_one]
  intro q
  induction q using QuotientGroup.induction_on with
  | _ p =>
    intro he
    apply (QuotientGroup.eq_one_iff _).mpr
    exact of_total_eq_one f hS hT E hs ht c hc p.toAdd.val.1 p.toAdd.val.2
      p.toAdd.property.1 p.toAdd.property.2 he

/-- Every class from the target torus is represented at the given level. -/
theorem edge_mem_range (y : TorusAdeleH1 F T) : edge f y ∈ (compare f E hs ht c hT hc).range := by
  obtain ⟨x, hx, rfl⟩ := normZeroClass_surj hT E ht y
  have hn : post f E 0 = norm E x := by rw [map_zero, hx]
  let p : admissible f E := ⟨(0, x), fun _ => map_zero _, hn⟩
  exact ⟨QuotientGroup.mk (ofAdd p), total_zero_left f E hs ht hT c hc _ hn
    ⟨_, mk_mem_torsion F T E x hx⟩ rfl⟩

/-- It suffices to realize the projection of the class at this level. -/
theorem mem_range_of_project (z : (pair f).H0) (s : latRep F S E)
    (hi : ∀ g, (latRep F S E).ρ g s = s)
    (he : twoClass E hs c.toCocycle₂ s hi = (project f).onH0 z) :
    z ∈ (compare f E hs ht c hT hc).range := by
  have hj (g : Gal(E/F)) : (latRep F T E).ρ g (post f E s) = post f E s := by
    exact (cocharacterLattice.galoisRepresentation_postcompose F E
      (G := S) (H := T) (Additive.ofMul f) g s).trans (congrArg (post f E) (hi g))
  have h : twoClass E hs c.toCocycle₂ s hi ∈ (singleMap f).onH0.ker := by
    rw [singleMap_ker, he]
    exact ⟨z, rfl⟩
  rw [MonoidHom.mem_ker, singleMap_twoClass f E hs ht _ s hi hj,
    twoClass_eq_one_iff hT E ht c hc] at h
  obtain ⟨x, hx⟩ := h
  let p : admissible f E := ⟨(s, x), hi, hx.symm⟩
  let v := (pair f).classOf (total f E hs ht c.toCocycle₂ s x hi hx.symm)
  have hv : v ∈ (compare f E hs ht c hT hc).range := ⟨QuotientGroup.mk (ofAdd p), rfl⟩
  have hz : z / v ∈ (edge f).range := by
    rw [← project_ker, MonoidHom.mem_ker, map_div, show (project f).onH0 v = _ from
      project_total f E hs ht c.toCocycle₂ s x hi hx.symm, he, div_self']
  obtain ⟨y, hy⟩ := hz
  have hy' := edge_mem_range f hT E hs ht c hc y
  rw [hy] at hy'
  simpa only [div_mul_cancel] using (compare f E hs ht c hT hc).range.mul_mem hy' hv

include hS in
/-- The threshold is allowed to depend on the adelic class. -/
theorem compare_exhaust (z : (pair f).H0) :
    ∃ D : Level F, ∀ L : Level F, D.1 ≤ L.1 →
      ∀ (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
        (k : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)
        (d : RelativeIdeleCocycle F L) (hd : d.cohomologyClass = arithmeticClasses F L),
        z ∈ (compare f L h k d hT hd).range := by
  obtain ⟨D, hD⟩ := twoClass_exhaust hS ((project f).onH0 z)
  refine ⟨D, fun L hl h k d hd => ?_⟩
  obtain ⟨s, hi, he⟩ := hD L hl h d hd
  exact mem_range_of_project f hT L h k d hd z s hi he

end AtLevel

end Langlands.Stabilization.TwistedElliptic.TorusClass
