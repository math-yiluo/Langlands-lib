import Langlands.Stabilization.TwistedElliptic.AdelicFactors

/-! # Changing a representative in the enlarged group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]

namespace LiftedConjugation.IsAction

variable {C H : GroupScheme (Spec (CommRingCat.of F))} {ρ : C ⟶ H} {Z : SubgroupFunctor H}
  {K : Subgroup (WidePoints H)} (L : LiftedConjugation.IsAction ρ Z K)

/-- The endomorphism specified by lifted conjugation by a point of the acting subgroup. -/
def act (b : WidePoints H) (hb : b ∈ K) : WidePoints C →* WidePoints C :=
  MonoidHom.mk' (fun Y => (L.1 b hb Y).choose) fun X Y =>
    (L.1 b hb _).unique (L.1 b hb _).choose_spec.1
      (L.2.1 b hb X Y _ _ (L.1 b hb X).choose_spec.1 (L.1 b hb Y).choose_spec.1)

theorem spec (b : WidePoints H) (hb : b ∈ K) (Y : WidePoints C) :
    LiftedConjugation ρ Z b Y (L.act b hb Y) := (L.1 b hb Y).choose_spec.1

theorem of_rel {b : WidePoints H} (hb : b ∈ K) {Y W : WidePoints C}
    (h : LiftedConjugation ρ Z b Y W) : L.act b hb Y = W :=
  (L.1 b hb _).unique (L.spec _ hb _) h

theorem congr {b b' : WidePoints H} {hb : b ∈ K} {hb' : b' ∈ K}
    (e : b = b') : L.act b hb = L.act b' hb' := by subst b'; rfl

theorem comp (b b' : WidePoints H) (hb : b ∈ K) (hb' : b' ∈ K) (Y : WidePoints C) :
    L.act b hb (L.act b' hb' Y) = L.act (b * b') (mul_mem hb hb') Y :=
  (L.of_rel _ (L.2.2.1 b hb b' hb' _ _ _ (L.spec b' hb' Y) (L.spec b hb _))).symm

theorem comp_eq {b c b' c' : WidePoints H} (hb : b ∈ K) (hc : c ∈ K) (hb' : b' ∈ K)
    (hc' : c' ∈ K) (e : b * c = b' * c') (Y : WidePoints C) :
    L.act b hb (L.act c hc Y) = L.act b' hb' (L.act c' hc' Y) := by
  rw [L.comp, L.comp, L.congr (hb := mul_mem hb hc) (hb' := mul_mem hb' hc') e]

theorem inner (Y : WidePoints C) (hY : wideMap ρ Y ∈ K) (X : WidePoints C) :
    L.act (wideMap ρ Y) hY X = Y * X * Y⁻¹ := L.of_rel _ (L.2.2.2.1 Y X)

theorem gal (σ : Gal F) (b : WidePoints H) (hb : b ∈ K) (hσ : action H σ b ∈ K)
    (Y : WidePoints C) :
    action C σ (L.act b hb Y) = L.act (action H σ b) hσ (action C σ Y) :=
  (L.of_rel _ (L.2.2.2.2 σ b hb _ _ (L.spec b hb Y))).symm

end LiftedConjugation.IsAction

namespace AdelicPair

variable {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i} {P : AdelicPair R}
  {x : WidePoints P.H} (ha : LiftedConjugationStatement.{u})

namespace Factors

variable (B : P.Factors x) (Y : WidePoints R.CI)

/-- Galois translates of a change of stable lift, conjugated by the toral discrepancy. -/
def correction (σ : Gal F) : WidePoints R.CI :=
  (P.stable_action ha).act _ (B.toral_mem_range σ) (action R.CI σ Y)

theorem correction_cont : IsLocallyConstant (B.correction ha Y) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ht : IsLocallyConstant B.toral := B.s_cont.comp (wideMap (P.s ≫ P.t))
  filter_upwards [ht.eventually_eq σ, (isLocallyConstant_action_stable R Y).eventually_eq σ]
    with τ hb hY
  unfold correction
  rw [(P.stable_action ha).congr (hb := B.toral_mem_range τ) (hb' := B.toral_mem_range σ) hb, hY]

/-- Left multiplication by an element in the stable cover only changes the cover factors. -/
def leftCover : P.Factors (wideMap P.stableCover Y * x) where
  X := wideMap R.lift Y * B.X
  t := B.t
  point_eq := by
    rw [map_mul, P.map_lift, mul_assoc]
    exact congrArg (wideMap P.stableCover Y * ·) B.point_eq
  k σ := Y * B.k σ * (B.correction ha Y σ)⁻¹
  s := B.s
  k_cont := ((IsLocallyConstant.const Y).mul B.k_cont).mul (B.correction_cont ha Y).inv
  s_cont := B.s_cont
  discrepancy_eq σ := by
    have hp := P.stable_project _ (B.toral_mem_range σ) _ _
      ((P.stable_action ha).spec _ (B.toral_mem_range σ) (action R.CI σ Y))
    have hd : x * (action P.H σ x)⁻¹ = wideMap P.stableCover (B.k σ) * B.toral σ :=
      B.discrepancy_eq σ
    change _ = wideMap P.stableCover (Y * B.k σ * (B.correction ha Y σ)⁻¹) * B.toral σ
    rw [correction, map_mul, ← wideMap_action, map_mul, map_mul, map_inv, hp]
    calc
      _ = wideMap P.stableCover Y * (x * (action P.H σ x)⁻¹) *
          (wideMap P.stableCover (action R.CI σ Y))⁻¹ := by group
      _ = _ := by rw [hd]; group

variable {d : Gal F × Gal F → WidePoints R.Ssc.toGrp} {w : Gal F → WidePoints R.Tsc.toGrp}

theorem correction_mul (h : B.Defects d w) (σ τ : Gal F) :
    (P.stable_action ha).act _ (B.toral_mem_range σ) (action R.CI σ (B.correction ha Y τ)) =
      wideMap R.s (d (σ, τ)) * B.correction ha Y (σ * τ) * (wideMap R.s (d (σ, τ)))⁻¹ := by
  have e := LiftedCocycle.toral_mul (S := Points R.Ssc (GeomAdeles F)) (tor := B.toral)
    (d := d) (s := wideMap R.s) P.stable_project (wideMap_action P.stableCover)
    B.discrepancy_eq B.toral_mem_range h.1 σ τ
  have hg := P.action_mem_range σ _ (B.toral_mem_range τ)
  unfold correction
  rw [(P.stable_action ha).gal σ _ _ hg, ← LiftedCocycle.end_mul_apply,
    (P.stable_action ha).comp_eq _ hg (P.stableCover_mem_range _) (B.toral_mem_range _) e,
    (P.stable_action ha).inner]

variable (hlift : ∀ b ∈ (wideMap P.a).range, ∀ Y Z : WidePoints R.CI,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b Y Z →
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.lift Y) (wideMap R.lift Z))

include hlift in
theorem leftCover_defects (h : B.Defects d w) : (B.leftCover ha Y).Defects d w := by
  constructor
  · intro σ τ
    obtain ⟨z, hz, ez⟩ := h.1 σ τ
    refine ⟨_, (P.stable_action ha).spec _ (B.toral_mem_range σ)
      (action R.CI σ ((B.leftCover ha Y).k τ)), ?_⟩
    have hact := (P.stable_action ha).of_rel (B.toral_mem_range σ) hz
    have hcorr : (P.stable_action ha).act _ (B.toral_mem_range σ) (action R.CI σ Y) =
        B.correction ha Y σ := rfl
    dsimp only [leftCover]
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, B.correction_mul ha Y h,
      hact, hcorr, ← ez]
    group
  · intro σ
    obtain ⟨z, hz, ez⟩ := h.2 σ
    have hc := hlift _ (B.toral_mem_range σ) _ _
      ((P.stable_action ha).spec _ (B.toral_mem_range σ) (action R.CI σ Y))
    rw [wideMap_action] at hc
    refine ⟨wideMap R.lift (B.correction ha Y σ) * z, ?_, ?_⟩
    · change LiftedConjugation _ _ (B.toral σ) (action R.CG σ (wideMap R.lift Y * B.X)) _
      rw [map_mul]
      exact (P.ambient_action ha).2.1 _ (Subgroup.mem_top _) _ _ _ _ hc hz
    · dsimp only [leftCover]
      rw [map_mul, map_mul, map_inv, ez]
      group

end Factors

theorem torus_mem (b : WidePoints P.S.toGrp) :
    wideMap (P.s ≫ P.t) b ∈ (wideMap P.a).range := P.stable_torus_range _ ⟨b, rfl⟩

namespace Factors

variable (B : P.Factors x) (b : WidePoints P.S.toGrp)

/-- A toral change of representative conjugates the cover factors and multiplies the
stabilizer cochain by the Galois discrepancy of the toral point. -/
def leftTorus : P.Factors (wideMap (P.s ≫ P.t) b * x) where
  X := (P.ambient_action ha).act (wideMap (P.s ≫ P.t) b) (Subgroup.mem_top _) B.X
  t := wideMap P.s b * B.t
  point_eq := by
    have hp := P.ambient_project _ _ _ ((P.ambient_action ha).spec (wideMap (P.s ≫ P.t) b)
      (Subgroup.mem_top _) B.X)
    rw [hp, map_mul, ← wideMap_comp]
    refine (congrArg (wideMap (P.s ≫ P.t) b * ·) B.point_eq).trans ?_
    group
  k σ := (P.stable_action ha).act _ (torus_mem b) (B.k σ)
  s σ := b * B.s σ * (action P.S.toGrp σ b)⁻¹
  k_cont := B.k_cont.comp _
  s_cont := ((IsLocallyConstant.const b).mul B.s_cont).mul
    (AdelicCoefficient.isLocallyConstant_points P.S P.torusS b).inv
  discrepancy_eq σ := by
    have hp := P.stable_project _ (torus_mem b) _ _
      ((P.stable_action ha).spec _ (torus_mem b) (B.k σ))
    rw [hp, map_mul, map_mul, map_mul, map_inv, wideMap_action]
    calc
      _ = wideMap (P.s ≫ P.t) b * (x * (action P.H σ x)⁻¹) *
          (action P.H σ (wideMap (P.s ≫ P.t) b))⁻¹ := by group
      _ = _ := by rw [B.discrepancy_eq]; group

theorem leftTorus_toral (σ : Gal F) : (B.leftTorus ha b).toral σ *
    action P.H σ (wideMap (P.s ≫ P.t) b) = wideMap (P.s ≫ P.t) b * B.toral σ := by
  dsimp only [toral, leftTorus]
  rw [map_mul, map_mul, map_inv, wideMap_action, inv_mul_cancel_right]

theorem leftTorus_triple (d : Gal F × Gal F → WidePoints R.Ssc.toGrp)
    (w : Gal F → WidePoints R.Tsc.toGrp) :
    (B.leftTorus ha b).triple d w = B.triple d w := by
  dsimp only [triple, leftTorus]
  rw [map_mul, P.v_s, one_mul]

variable (hS : ∀ b ∈ (wideMap (P.s ≫ P.t)).range, ∀ e : WidePoints R.Ssc.toGrp,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b
      (wideMap R.s e) (wideMap R.s e))
  (hT : ∀ b ∈ (wideMap P.t).range, ∀ v : WidePoints R.Tsc.toGrp,
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.tsc v) (wideMap R.tsc v))
  (hlift : ∀ b ∈ (wideMap P.a).range, ∀ Y Z : WidePoints R.CI,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b Y Z →
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.lift Y) (wideMap R.lift Z))

include hS hT hlift in
theorem leftTorus_defects {d : Gal F × Gal F → WidePoints R.Ssc.toGrp}
    {w : Gal F → WidePoints R.Tsc.toGrp} (h : B.Defects d w) :
    (B.leftTorus ha b).Defects d w := by
  let L := P.stable_action ha
  let M := P.ambient_action ha
  let c := wideMap (P.s ≫ P.t) b
  have hc : c ∈ (wideMap P.a).range := torus_mem b
  constructor
  · intro σ τ
    obtain ⟨y, hy, ey⟩ := h.1 σ τ
    refine ⟨L.act c hc y, ?_, ?_⟩
    · have hg := P.action_mem_range σ _ hc
      have hcomp := L.comp_eq ((B.leftTorus ha b).toral_mem_range σ) hg hc
        (B.toral_mem_range σ) (B.leftTorus_toral ha b σ) (action R.CI σ (B.k τ))
      rw [← L.gal, L.of_rel (B.toral_mem_range σ) hy] at hcomp
      rw [← hcomp]
      exact L.spec _ _ _
    · have he := congrArg (L.act c hc) ey
      rw [map_mul, map_mul, L.of_rel hc (hS c ⟨b, rfl⟩ _)] at he
      exact he
  · intro σ
    obtain ⟨y, hy, ey⟩ := h.2 σ
    refine ⟨M.act c (Subgroup.mem_top _) y, ?_, ?_⟩
    · have hcomp := M.comp_eq (Subgroup.mem_top _) (Subgroup.mem_top _)
        (Subgroup.mem_top _) (Subgroup.mem_top _) (B.leftTorus_toral ha b σ)
        (action R.CG σ B.X)
      rw [← M.gal, M.of_rel (Subgroup.mem_top _) hy] at hcomp
      change LiftedConjugation _ _ _ _ (M.act (wideMap (P.s ≫ P.t) b) _ y)
      rw [← hcomp]
      exact M.spec _ _ _
    · have he := congrArg (M.act c (Subgroup.mem_top _)) ey
      have ht : c ∈ (wideMap P.t).range := ⟨_, (wideMap_comp P.s P.t b).symm⟩
      rw [map_mul, map_mul, M.of_rel _ (hT c ht _),
        M.of_rel _ (hlift c hc _ _ (L.spec c hc _))] at he
      exact he

end Factors

/-- The abelianization relation with the enlargement fixed, allowing all representatives. -/
def CosetClass (P : AdelicPair R) (c : AdelicCoset i) (z : R.AdelicH0) : Prop :=
  ∃ x, P.Presents c x ∧ P.RepresentativeClass x z

theorem hasAb_iff (c : AdelicCoset i) (z : R.AdelicH0) :
    R.HasAb c z ↔ ∃ P : AdelicPair R, P.CosetClass c z := Iff.rfl

variable (hd : WideCentralProductCoverTorusStatement.{u})
  (hmax : ∀ (T' : CommGroupScheme (Spec (CommRingCat.of F))) (t' : T'.toGrp ⟶ P.H)
    (f : P.S.toGrp ⟶ T'.toGrp), IsTorus T'.toGrp → IsClosedSubgroup t' →
    SubgroupFunctor.range t' ≤ SubgroupFunctor.range P.a → f ≫ t' = P.s ≫ P.t → IsIso f)
  (hpre : (SubgroupFunctor.range R.tsc).comap R.lift = SubgroupFunctor.range R.s)
  (hS : ∀ b ∈ (wideMap (P.s ≫ P.t)).range, ∀ e : WidePoints R.Ssc.toGrp,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b
      (wideMap R.s e) (wideMap R.s e))
  (hT : ∀ b ∈ (wideMap P.t).range, ∀ v : WidePoints R.Tsc.toGrp,
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.tsc v) (wideMap R.tsc v))
  (hlift : ∀ b ∈ (wideMap P.a).range, ∀ Y Z : WidePoints R.CI,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b Y Z →
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.lift Y) (wideMap R.lift Z))

include ha hlift in
theorem RepresentativeClass.leftCover {z : R.AdelicH0} (h : P.RepresentativeClass x z)
    (Y : WidePoints R.CI) : P.RepresentativeClass (wideMap P.stableCover Y * x) z := by
  obtain ⟨B, d, w, h, hc, rfl⟩ := h
  exact ⟨B.leftCover ha Y, d, w, B.leftCover_defects ha Y hlift h, hc, rfl⟩

include ha hS hT hlift in
theorem RepresentativeClass.leftTorus {z : R.AdelicH0} (h : P.RepresentativeClass x z)
    (b : WidePoints P.S.toGrp) : P.RepresentativeClass (wideMap (P.s ≫ P.t) b * x) z := by
  obtain ⟨B, d, w, h, hc, rfl⟩ := h
  refine ⟨B.leftTorus ha b, d, w, B.leftTorus_defects ha b hS hT hlift h, ?_, ?_⟩
  · rw [B.leftTorus_triple]
    exact hc
  · apply congrArg R.tori.adelic.classOf
    exact Subtype.ext (B.leftTorus_triple ha b d w)

include ha hd hmax hS hT hlift in
theorem RepresentativeClass.of_same_coset {z : R.AdelicH0} (h : P.RepresentativeClass x z)
    {y : WidePoints P.H} (hy : y * x⁻¹ ∈ (wideMap P.a).range) : P.RepresentativeClass y z := by
  obtain ⟨Y, b, he⟩ := P.stable_decomposition hd hmax _ hy
  rw [eq_mul_of_mul_inv_eq he, mul_assoc]
  exact (h.leftTorus ha hS hT hlift b).leftCover ha hlift Y

include ha hd hmax hpre hS hT hlift in
theorem existsUnique_cosetClass (hc : P.Comparison) (c : AdelicCoset i) :
    ∃! z, P.CosetClass c z := by
  obtain ⟨e, he⟩ := hc
  obtain ⟨x, hx⟩ := Quotient.exists_rep (e c).val
  have hpres := (he c x).mp hx.symm
  have hinv := (e c).property x hx
  obtain ⟨z, hz, hu⟩ := existsUnique_representativeClass hpre ha hS hT hlift
    (P.nonempty_factors hd hmax x hinv)
  refine ⟨z, ⟨x, hpres, hz⟩, ?_⟩
  rintro z' ⟨y, hy, hz'⟩
  have hxy := ((he c y).mpr hy).symm.trans hx.symm
  exact hu z' (hz'.of_same_coset ha hd hmax hS hT hlift
    (QuotientGroup.rightRel_apply.mp (Quotient.exact hxy)))

end AdelicPair
end Langlands.Stabilization.TwistedElliptic
