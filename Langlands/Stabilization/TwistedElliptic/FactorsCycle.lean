import Langlands.Stabilization.TwistedElliptic.AmbientAbelianization
import Langlands.Stabilization.TwistedElliptic.LiftedCocycle
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationStatement
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Cycles from factorizations in a connected adelic enlargement -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- The relation projects to ordinary conjugation whenever the allowed ambiguity
centralizes the image of the cover on all test schemes. -/
theorem LiftedConjugation.project {C H : GroupScheme (Spec (CommRingCat.of F))}
    {ρ : C ⟶ H} {Z : SubgroupFunctor H} {h : WidePoints H} {x y : WidePoints C}
    (hxy : LiftedConjugation ρ Z h x y)
    (hz : ∀ (U : Over (Spec (CommRingCat.of F))) (z : U ⟶ H.X), z ∈ Z.carrier U →
      ∀ Y : U ⟶ C.X, Commute z (Y ≫ ρ.hom.hom)) :
    wideMap ρ y = h * wideMap ρ x * h⁻¹ := by
  obtain ⟨U, p, k, hf, hs, hl, hZ, hy⟩ := hxy
  have : Epi p := Over.epi_of_epi_left p
  have hc := (hz U _ hZ (p ≫ y)).eq
  have he : (p ≫ y) ≫ ρ.hom.hom =
      (k ≫ ρ.hom.hom) * ((p ≫ x) ≫ ρ.hom.hom) * (k ≫ ρ.hom.hom)⁻¹ := by
    rw [hy, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  rw [wideMap_apply, wideMap_apply]
  apply (cancel_epi p).mp
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, ← Category.assoc]
  let z := (p ≫ h) * (k ≫ ρ.hom.hom)⁻¹
  calc
    _ = z * ((p ≫ y) ≫ ρ.hom.hom) * z⁻¹ := by rw [hc, mul_inv_cancel_right]
    _ = _ := by rw [he]; dsimp [z]; group

variable {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}

namespace AdelicPair

variable (P : AdelicPair R)

omit [NumberField F] in
theorem stableCover_eq : P.stableCover =
    (R.πI ≫ R.dI ≫ identityComponentι I) ≫ i ≫ P.j := by
  unfold stableCover ambientCover
  rw [← Category.assoc R.πG R.dG, ← Category.assoc R.lift, R.square]
  simp only [Category.assoc]

omit [NumberField F] in
theorem stableCover_mem {U : Over (Spec (CommRingCat.of F))} (X : U ⟶ R.CI.X) :
    X ≫ P.stableCover.hom.hom ∈ (SubgroupFunctor.range P.a).carrier U := by
  rw [P.stableCover_eq, ← Category.assoc _ i P.j]
  let m := R.πI ≫ R.dI ≫ identityComponentι I
  change X ≫ (m ≫ i).hom.hom ≫ P.j.hom.hom ∈ _
  rw [← Category.assoc]
  change X ≫ (m ≫ i).hom.hom ∈ ((SubgroupFunctor.range P.a).comap P.j).carrier U
  rw [P.restrict]
  exact ⟨X ≫ m.hom.hom, Category.assoc X m.hom.hom i.hom.hom⟩

theorem stableCover_mem_range (X : WidePoints R.CI) :
    wideMap P.stableCover X ∈ (wideMap P.a).range := P.stableCover_mem X

theorem stable_project (h : WidePoints P.H) (_ : h ∈ (wideMap P.a).range)
    (x y : WidePoints R.CI) (hxy : LiftedConjugation P.stableCover
      (SubgroupFunctor.range P.a).centralizer h x y) :
    wideMap P.stableCover y = h * wideMap P.stableCover x * h⁻¹ := by
  apply hxy.project
  intro U z hz Y
  simpa only [Category.id_comp] using hz U (𝟙 U) _ (P.stableCover_mem Y)

theorem ambient_project (h : WidePoints P.H) (x y : WidePoints R.CG)
    (hxy : LiftedConjugation P.ambientCover (center P.H) h x y) :
    wideMap P.ambientCover y = h * wideMap P.ambientCover x * h⁻¹ := by
  apply hxy.project
  intro U z hz Y
  simpa only [Category.id_comp] using hz U (𝟙 U) (Y ≫ P.ambientCover.hom.hom)

theorem action_mem_range (σ : Gal F) (h : WidePoints P.H) (hh : h ∈ (wideMap P.a).range) :
    action P.H σ h ∈ (wideMap P.a).range := by
  obtain ⟨y, rfl⟩ := hh
  exact ⟨_, wideMap_action P.a σ y⟩

theorem stable_action (ha : LiftedConjugationStatement.{u}) :
    LiftedConjugation.IsAction P.stableCover (SubgroupFunctor.range P.a).centralizer
      (wideMap P.a).range :=
  ha.2.2 i P.j P.z P.a R.dI R.πI R.dG R.πG R.lift R.coverI R.square R.closed P.closedJ
    P.torus P.central P.flat P.surjective P.presentation P.connected P.closedA P.contains
    P.restrict

theorem ambient_action (ha : LiftedConjugationStatement.{u}) :
    LiftedConjugation.IsAction P.ambientCover (center P.H) ⊤ :=
  ha.2.1 P.j P.z R.dG R.πG R.coverG P.closedJ P.central P.flat P.surjective P.presentation

theorem map_lift (X : WidePoints R.CI) :
    wideMap P.ambientCover (wideMap R.lift X) = wideMap P.stableCover X :=
  (wideMap_comp R.lift P.ambientCover X).symm

theorem map_tsc (v : WidePoints R.Tsc.toGrp) :
    wideMap P.ambientCover (wideMap R.tsc v) =
      wideMap P.t (wideMap (R.r ≫ P.incl) v) := by
  rw [← wideMap_comp, ← wideMap_comp, Category.assoc, P.incl_spec,
    ← Category.assoc R.r, R.r_spec, ambientCover]
  simp only [Category.assoc]

theorem map_s (R : TorusResolution i) (e : WidePoints R.Ssc.toGrp) :
    wideMap R.lift (wideMap R.s e) = wideMap R.tsc (wideMap R.f e) := by
  rw [← wideMap_comp, ← wideMap_comp, R.f_spec]

theorem v_s (s : WidePoints P.S.toGrp) : wideMap P.v (wideMap P.s s) = 1 := by
  have h : wideMap P.s s ∈ (SubgroupFunctor.range P.s).carrier _ := ⟨_, rfl⟩
  rw [← P.quotient.2.2.2, mem_range_kernelι_iff] at h
  exact h

variable {P} {x : WidePoints P.H}

namespace Factors

variable (B : P.Factors x)

theorem toral_mem_range (σ : Gal F) : B.toral σ ∈ (wideMap P.a).range := by
  have h : wideMap P.s (B.s σ) ∈ (SubgroupFunctor.range P.s).carrier _ := ⟨_, rfl⟩
  rw [P.intersection] at h
  rw [toral, wideMap_comp]
  exact h

theorem toral_eq (σ : Gal F) : B.toral σ = wideMap P.t (wideMap P.s (B.s σ)) :=
  wideMap_comp P.s P.t _

theorem isLocallyConstant_action_stable (R : TorusResolution i) (X : WidePoints R.CI) :
    IsLocallyConstant fun σ => action R.CI σ X := by
  have hC := R.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom R.CI.X.hom := hC.isAffineHom
  have : Smooth R.CI.X.hom := hC.smooth
  obtain ⟨H, hH, hx⟩ := AdelicCoefficient.exists_open_fix R.CI X
  exact AdelicCoefficient.isLocallyConstant_orbit _ X hH H.one_mem hx

variable {d : Gal F × Gal F → WidePoints R.Ssc.toGrp} {w : Gal F → WidePoints R.Tsc.toGrp}

theorem locallyConstant_d (ha : LiftedConjugationStatement.{u}) (h : B.Defects d w) :
    IsLocallyConstant d := by
  let : Mono R.s.hom.hom := R.maxSsc.2.1.mono_overHom
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  have ht : IsLocallyConstant B.toral := B.s_cont.comp (wideMap (P.s ≫ P.t))
  filter_upwards [(ht.comp_continuous (continuous_fst (Y := Gal F))).eventually_eq p,
    (B.k_cont.comp_continuous (continuous_fst (Y := Gal F))).eventually_eq p,
    (B.k_cont.comp_continuous (continuous_snd (X := Gal F))).eventually_eq p,
    (B.k_cont.comp_continuous continuous_mul).eventually_eq p,
    ((isLocallyConstant_action_stable R (B.k p.2)).comp_continuous
      (continuous_fst (Y := Gal F))).eventually_eq p] with q ht' h₁ h₂ hm hσ
  change B.toral q.1 = B.toral p.1 at ht'
  change B.k q.1 = B.k p.1 at h₁
  change B.k q.2 = B.k p.2 at h₂
  change B.k (q.1 * q.2) = B.k (p.1 * p.2) at hm
  change action R.CI q.1 (B.k p.2) = action R.CI p.1 (B.k p.2) at hσ
  obtain ⟨y, hy, ey⟩ := h.1 p.1 p.2
  obtain ⟨z, hz, ez⟩ := h.1 q.1 q.2
  rw [ht', h₂, hσ] at hz
  have e := ((P.stable_action ha).1 _ (B.toral_mem_range p.1) _).unique hz hy
  rw [e, h₁, hm, ← ey] at ez
  exact InnerAbCore.wideMap_injective R.s (mul_left_cancel ez)

theorem locallyConstant_w (ha : LiftedConjugationStatement.{u}) (h : B.Defects d w) :
    IsLocallyConstant w := by
  let : Mono R.tsc.hom.hom := R.maxTsc.2.1.mono_overHom
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ht : IsLocallyConstant B.toral := B.s_cont.comp (wideMap (P.s ≫ P.t))
  filter_upwards [ht.eventually_eq σ, B.k_cont.eventually_eq σ,
    (R.isLocallyConstant_action_cover B.X).eventually_eq σ] with τ ht' hk hσ
  obtain ⟨y, hy, ey⟩ := h.2 σ
  obtain ⟨z, hz, ez⟩ := h.2 τ
  rw [ht', hσ] at hz
  have e := ((P.ambient_action ha).1 _ (Subgroup.mem_top _) _).unique hz hy
  rw [e, hk, ey] at ez
  exact InnerAbCore.wideMap_injective R.tsc (mul_left_cancel ez.symm)

variable (ha : LiftedConjugationStatement.{u})
  (hS : ∀ b ∈ (wideMap (P.s ≫ P.t)).range, ∀ e : WidePoints R.Ssc.toGrp,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b
      (wideMap R.s e) (wideMap R.s e))
  (hT : ∀ b ∈ (wideMap P.t).range, ∀ v : WidePoints R.Tsc.toGrp,
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.tsc v) (wideMap R.tsc v))
  (hlift : ∀ b ∈ (wideMap P.a).range, ∀ Y Z : WidePoints R.CI,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b Y Z →
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.lift Y) (wideMap R.lift Z))

include ha hS in
theorem stable_cycle (h : B.Defects d w) (σ τ υ : Gal F) :
    action R.Ssc.toGrp σ (d (τ, υ)) * d (σ, τ * υ) = d (σ * τ, υ) * d (σ, τ) := by
  let : Mono R.s.hom.hom := R.maxSsc.2.1.mono_overHom
  obtain ⟨he, hm, hc, hi, hg⟩ := P.stable_action ha
  exact LiftedCocycle.stable_cocycle (S := Points R.Ssc (GeomAdeles F))
    (L := LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer)
    (K := (wideMap P.a).range) (tor := B.toral) (d := d)
    (fun b hb y => (he b hb y).exists) (fun b hb y _ _ => (he b hb y).unique)
    hm hc hi hg P.stable_project P.action_mem_range P.stableCover_mem_range
    (wideMap_action P.stableCover) (wideMap_action R.s) (InnerAbCore.wideMap_injective R.s)
    B.discrepancy_eq B.toral_mem_range (fun σ => hS _ ⟨B.s σ, rfl⟩) h.1 σ τ υ

include ha hT hlift in
theorem ambient_cycle (h : B.Defects d w) (σ τ : Gal F) :
    action R.Tsc.toGrp σ (w τ) * w σ = wideMap R.f (d (σ, τ)) * w (σ * τ) := by
  let : Mono R.tsc.hom.hom := R.maxTsc.2.1.mono_overHom
  obtain ⟨he, hm, hc, hi, hg⟩ := P.ambient_action ha
  exact LiftedCocycle.ambient_cocycle (S := Points R.Ssc (GeomAdeles F))
    (T := Points R.Tsc (GeomAdeles F)) (M := LiftedConjugation P.ambientCover (center P.H))
    (tor := B.toral) (d := d) (w := w) (X := B.X) P.stable_project
    (fun b y => (he b (Subgroup.mem_top _) y).exists)
    (fun b y _ _ => (he b (Subgroup.mem_top _) y).unique)
    (fun b => hm b (Subgroup.mem_top _))
    (fun b c => hc b (Subgroup.mem_top _) c (Subgroup.mem_top _)) hi
    (fun σ b => hg σ b (Subgroup.mem_top _)) (wideMap_action P.stableCover)
    P.map_lift (map_s R) (wideMap_action R.lift) (wideMap_action R.tsc)
    (InnerAbCore.wideMap_injective R.tsc) B.discrepancy_eq B.toral_mem_range
    (fun σ => hlift _ (B.toral_mem_range σ))
    (fun σ => hT _ ⟨_, (B.toral_eq σ).symm⟩) h.1 h.2 σ τ

theorem quotient_cycle (h : B.Defects d w) (σ : Gal F) :
    action R.V.toGrp σ (wideMap P.v B.t) = wideMap (R.r ≫ R.v) (w σ) * wideMap P.v B.t := by
  let : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  have ht := LiftedCocycle.toral_action (T' := Points P.T (GeomAdeles F))
    (T := Points R.Tsc (GeomAdeles F)) (tor := B.toral) (w := w)
    (stor := fun σ => wideMap P.s (B.s σ)) P.ambient_project P.map_lift P.map_tsc
    (wideMap_action P.ambientCover) (wideMap_action P.t) (InnerAbCore.wideMap_injective P.t)
    B.point_eq B.discrepancy_eq B.toral_eq h.2 σ
  rw [← wideMap_action, ht, map_mul, map_mul, map_inv, P.v_s, inv_one, one_mul,
    ← wideMap_comp, Category.assoc, P.v_spec]

include ha hS hT hlift in
/-- Any pair of defects satisfying the cover equations is an adelic cycle. -/
theorem triple_mem_cycles (h : B.Defects d w) : B.triple d w ∈ R.tori.adelic.cycles := by
  exact ⟨B.locallyConstant_d ha h, B.locallyConstant_w ha h, B.stable_cycle ha hS h,
    B.ambient_cycle ha hT hlift h, B.quotient_cycle h⟩

end Factors
end AdelicPair
end Langlands.Stabilization.TwistedElliptic
