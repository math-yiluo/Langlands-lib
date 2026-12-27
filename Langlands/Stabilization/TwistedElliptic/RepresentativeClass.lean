import Langlands.Stabilization.TwistedElliptic.FactorsCycle

/-! # The class of a geometric adelic representative in a connected enlargement -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i} (P : AdelicPair R)

/-- A class computed by some factorization of this specific representative. -/
def RepresentativeClass (x : WidePoints P.H) (z : R.AdelicH0) : Prop :=
  ∃ B : P.Factors x, B.Represents z

theorem ambient_preimage (Y : WidePoints R.CG)
    (h : ∃ t, wideMap P.ambientCover Y = wideMap P.t t) :
    ∃ v, wideMap R.tsc v = Y := by
  obtain ⟨t, ht⟩ := h
  rw [ambientCover, ← Category.assoc, wideMap_comp] at ht
  have hm : wideMap (R.πG ≫ R.dG) Y ∈ ((SubgroupFunctor.range P.t).comap P.j).carrier _ :=
    ⟨t, ht.symm⟩
  rw [P.restrictT] at hm
  obtain ⟨s, hs⟩ := hm
  exact R.exists_tsc_of_toral (s := s) hs.symm

variable (hpre : (SubgroupFunctor.range R.tsc).comap R.lift = SubgroupFunctor.range R.s)

include hpre in
theorem stable_preimage (Y : WidePoints R.CI)
    (h : ∃ t, wideMap P.stableCover Y = wideMap P.t t) :
    ∃ e, wideMap R.s e = Y := by
  rw [stableCover, wideMap_comp] at h
  have hm : Y ∈ ((SubgroupFunctor.range R.tsc).comap R.lift).carrier _ :=
    P.ambient_preimage _ h
  rw [hpre] at hm
  exact hm

variable {P} {x : WidePoints P.H} (ha : LiftedConjugationStatement.{u})

namespace Factors

variable (B : P.Factors x)

include ha hpre in
theorem exists_stable_defect (σ τ : Gal F) :
    ∃ (e : WidePoints R.Ssc.toGrp) (y : WidePoints R.CI),
      LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer
        (B.toral σ) (action R.CI σ (B.k τ)) y ∧
      B.k σ * y * wideMap R.s e = B.k (σ * τ) := by
  obtain ⟨y, hy, _⟩ := (P.stable_action ha).1 _ (B.toral_mem_range σ) (action R.CI σ (B.k τ))
  have hp := P.stable_project _ (B.toral_mem_range σ) _ _ hy
  have hdisc : ∀ σ, x * (action P.H σ x)⁻¹ = wideMap P.stableCover (B.k σ) * B.toral σ :=
    B.discrepancy_eq
  have hd := LiftedCocycle.discrepancy_mul (action P.H) x σ τ
  rw [hdisc, hdisc, hdisc, map_mul, ← wideMap_action] at hd
  have ht : wideMap P.stableCover ((B.k σ * y)⁻¹ * B.k (σ * τ)) =
      B.toral σ * action P.H σ (B.toral τ) * (B.toral (σ * τ))⁻¹ := by
    rw [map_mul, map_inv, map_mul, hp, inv_mul_eq_iff_eq_mul, eq_mul_inv_of_mul_eq hd]
    group
  have hm : ∃ t, wideMap P.stableCover ((B.k σ * y)⁻¹ * B.k (σ * τ)) = wideMap P.t t := by
    rw [ht, B.toral_eq, B.toral_eq, B.toral_eq, ← wideMap_action,
      ← map_inv, ← map_mul, ← map_mul]
    exact ⟨_, rfl⟩
  obtain ⟨e, he⟩ := P.stable_preimage hpre _ hm
  exact ⟨e, y, hy, by rw [he, mul_inv_cancel_left]⟩

include ha in
theorem exists_ambient_defect (σ : Gal F) :
    ∃ (v : WidePoints R.Tsc.toGrp) (y : WidePoints R.CG),
      LiftedConjugation P.ambientCover (center P.H) (B.toral σ) (action R.CG σ B.X) y ∧
      B.X = wideMap R.lift (B.k σ) * y * wideMap R.tsc v := by
  obtain ⟨y, hy, _⟩ := (P.ambient_action ha).1 (B.toral σ) (Subgroup.mem_top _)
    (action R.CG σ B.X)
  have hp := P.ambient_project _ _ _ hy
  have hd : x = wideMap P.stableCover (B.k σ) * B.toral σ * action P.H σ x :=
    eq_mul_of_mul_inv_eq (B.discrepancy_eq σ)
  have hd' := B.point_eq.symm.trans hd
  rw [congrArg (action P.H σ) B.point_eq, map_mul, ← wideMap_action, ← wideMap_action] at hd'
  have ht : wideMap P.ambientCover ((wideMap R.lift (B.k σ) * y)⁻¹ * B.X) =
      B.toral σ * wideMap P.t (action P.T.toGrp σ B.t) * (wideMap P.t B.t)⁻¹ := by
    rw [map_mul, map_inv, map_mul, P.map_lift, hp, inv_mul_eq_iff_eq_mul,
      eq_mul_inv_of_mul_eq hd']
    group
  have hm : ∃ t, wideMap P.ambientCover ((wideMap R.lift (B.k σ) * y)⁻¹ * B.X) =
      wideMap P.t t := by
    rw [ht, B.toral_eq, ← map_inv, ← map_mul, ← map_mul]
    exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := P.ambient_preimage _ hm
  exact ⟨v, y, hy, by rw [hv, mul_inv_cancel_left]⟩

include ha hpre in
theorem exists_defects : ∃ d w, B.Defects d w := by
  choose d hd using B.exists_stable_defect hpre ha
  choose w hw using B.exists_ambient_defect ha
  exact ⟨Function.uncurry d, w, hd, hw⟩

end Factors

variable (hS : ∀ b ∈ (wideMap (P.s ≫ P.t)).range, ∀ e : WidePoints R.Ssc.toGrp,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b
      (wideMap R.s e) (wideMap R.s e))
  (hT : ∀ b ∈ (wideMap P.t).range, ∀ v : WidePoints R.Tsc.toGrp,
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.tsc v) (wideMap R.tsc v))
  (hlift : ∀ b ∈ (wideMap P.a).range, ∀ Y Z : WidePoints R.CI,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b Y Z →
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.lift Y) (wideMap R.lift Z))

namespace Factors

variable (B B' : P.Factors x)

include hpre ha hS hT hlift in
theorem exists_represents : ∃ z, B.Represents z := by
  obtain ⟨d, w, h⟩ := B.exists_defects hpre ha
  exact ⟨_, d, w, h, B.triple_mem_cycles ha hS hT hlift h, rfl⟩

include hpre in
theorem change_cochain : ∃ u : LocallyConstant (Gal F) (WidePoints R.Ssc.toGrp),
    ∀ σ, B.k σ = B'.k σ * wideMap R.s (u σ) := by
  let : Mono R.s.hom.hom := R.maxSsc.2.1.mono_overHom
  choose u hu using LiftedCocycle.stable_change (S := Points R.Ssc (GeomAdeles F))
    (T' := Points P.T (GeomAdeles F)) (tor := B.toral) (tor' := B'.toral)
    (stor := fun σ => wideMap P.s (B.s σ)) (stor' := fun σ => wideMap P.s (B'.s σ))
    (P.stable_preimage hpre) B.discrepancy_eq B'.discrepancy_eq B.toral_eq B'.toral_eq
  have hlc : IsLocallyConstant u := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [B.k_cont.eventually_eq σ, B'.k_cont.eventually_eq σ] with τ h₁ h₂
    rw [hu τ, hu σ, h₂] at h₁
    exact InnerAbCore.wideMap_injective R.s (mul_left_cancel h₁)
  exact ⟨⟨u, hlc⟩, hu⟩

variable {d d' : Gal F × Gal F → WidePoints R.Ssc.toGrp}
  {w w' : Gal F → WidePoints R.Tsc.toGrp} {u : Gal F → WidePoints R.Ssc.toGrp}
  {v : WidePoints R.Tsc.toGrp}

include ha hS in
theorem change_stable (h : B.Defects d w) (h' : B'.Defects d' w')
    (hu : ∀ σ, B.k σ = B'.k σ * wideMap R.s (u σ)) (σ τ : Gal F) :
    action R.Ssc.toGrp σ (u τ) * u σ / u (σ * τ) = (d (σ, τ))⁻¹ * d' (σ, τ) := by
  let : Mono R.s.hom.hom := R.maxSsc.2.1.mono_overHom
  obtain ⟨he, hm, hc, hi, _⟩ := P.stable_action ha
  exact LiftedCocycle.stable_change_defect (S := Points R.Ssc (GeomAdeles F))
    (L := LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer)
    (K := (wideMap P.a).range) (tor := B.toral) (tor' := B'.toral) (d := d) (d' := d') (u := u)
    (fun b hb y => (he b hb y).exists) (fun b hb y _ _ => (he b hb y).unique)
    hm hc hi P.stableCover_mem_range (wideMap_action R.s) (InnerAbCore.wideMap_injective R.s)
    B.discrepancy_eq B'.discrepancy_eq B.toral_mem_range (fun σ => hS _ ⟨B.s σ, rfl⟩)
    h.1 h'.1 hu σ τ

include ha hT in
theorem change_ambient (h : B.Defects d w) (h' : B'.Defects d' w')
    (hu : ∀ σ, B.k σ = B'.k σ * wideMap R.s (u σ)) (hv : B.X = B'.X * wideMap R.tsc v)
    (σ : Gal F) :
    wideMap R.f (u σ) * action R.Tsc.toGrp σ v / v = (w σ)⁻¹ * w' σ := by
  let : Mono R.tsc.hom.hom := R.maxTsc.2.1.mono_overHom
  obtain ⟨he, hm, hc, hi, _⟩ := P.ambient_action ha
  exact LiftedCocycle.ambient_change_defect (S := Points R.Ssc (GeomAdeles F))
    (T := Points R.Tsc (GeomAdeles F)) (M := LiftedConjugation P.ambientCover (center P.H))
    (tor := B.toral) (tor' := B'.toral) (w := w) (w' := w') (X := B.X) (X' := B'.X) (u := u)
    (fun b y => (he b (Subgroup.mem_top _) y).exists)
    (fun b y _ _ => (he b (Subgroup.mem_top _) y).unique)
    (fun b => hm b (Subgroup.mem_top _))
    (fun b c => hc b (Subgroup.mem_top _) c (Subgroup.mem_top _)) hi
    P.map_lift (map_s R) (wideMap_action R.tsc) (InnerAbCore.wideMap_injective R.tsc)
    B.discrepancy_eq B'.discrepancy_eq (fun σ => hT _ ⟨_, (B.toral_eq σ).symm⟩)
    h.2 h'.2 hu hv σ

end Factors

include hpre ha hS hT in
/-- At a fixed representative the choice of factors and defects does not affect the class. -/
theorem RepresentativeClass.unique {z z' : R.AdelicH0} (hz : P.RepresentativeClass x z)
    (hz' : P.RepresentativeClass x z') : z = z' := by
  obtain ⟨B, d, w, h, hc, rfl⟩ := hz
  obtain ⟨B', d', w', h', hc', rfl⟩ := hz'
  let : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  obtain ⟨v, hv, hr⟩ := LiftedCocycle.cover_change (T := Points R.Tsc (GeomAdeles F))
    (T' := Points P.T (GeomAdeles F)) P.ambient_preimage P.map_tsc (InnerAbCore.wideMap_injective P.t)
    B.point_eq B'.point_eq
  obtain ⟨u, hu⟩ := B.change_cochain hpre B'
  apply (QuotientGroup.eq).mpr
  refine ⟨(u, v), ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    exact B.change_stable ha hS B' h h' hu p.1 p.2
  · funext σ
    exact B.change_ambient ha hT B' h h' hu hv σ
  · show wideMap (R.r ≫ R.v) v = (wideMap P.v B.t)⁻¹ * wideMap P.v B'.t
    rw [← P.v_spec, ← Category.assoc, wideMap_comp, hr, map_mul, map_inv, mul_comm]

include hpre ha hS hT hlift in
theorem existsUnique_representativeClass (h : Nonempty (P.Factors x)) :
    ∃! z, P.RepresentativeClass x z := by
  obtain ⟨B⟩ := h
  obtain ⟨z, hz⟩ := B.exists_represents hpre ha hS hT hlift
  exact ⟨z, ⟨B, hz⟩, fun _ hy => RepresentativeClass.unique hpre ha hS hT hy ⟨B, hz⟩⟩

end Langlands.Stabilization.TwistedElliptic.AdelicPair
