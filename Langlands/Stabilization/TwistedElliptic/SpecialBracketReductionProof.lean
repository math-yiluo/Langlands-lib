import Langlands.Stabilization.TwistedElliptic.SpecialBracketReduction
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.AdelicTranslate
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport

/-! # The inner-form abelianization: algebraic core -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open scoped NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]

namespace InnerAbCore

theorem wideMap_comp {G H K : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H) (g : H ⟶ K)
    (y : WidePoints G) : wideMap (f ≫ g) y = wideMap g (wideMap f y) :=
  (Category.assoc y f.hom.hom g.hom.hom).symm

theorem wideMap_injective {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    [Mono f.hom.hom] : Function.Injective (wideMap f) := by
  intro y y' h
  rw [wideMap_apply, wideMap_apply] at h
  exact (cancel_mono f.hom.hom).mp h

theorem wideMap_diagonal {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (x : Geom G) : wideMap f (diagonal G x) = diagonal H (GaloisH1.onPoints f x) :=
  Category.assoc _ x f.hom.hom

theorem action_diagonal' {G : GroupScheme (Spec (CommRingCat.of F))} (σ : Gal F) (x : Geom G) :
    action G σ (diagonal G x) = diagonal G (σ • x) :=
  action_diagonal G σ x

/-- Cancel a central factor in a group identity of the shape met in the cocycle equations. -/
theorem cancel_central {Γ : Type*} [Group Γ] {A S W C V V' W' : Γ} (hC : ∀ Y, Commute C Y)
    (h : A * S * W * C * V⁻¹ = A * C * S * V'⁻¹ * W') : W' = V' * W * V⁻¹ := by
  have h1 : A * S * W * C * V⁻¹ = (A * C * S) * (W * V⁻¹) := by
    have : S * W * C = C * (S * W) := ((hC (S * W)).eq).symm
    calc A * S * W * C * V⁻¹ = A * (S * W * C) * V⁻¹ := by simp only [mul_assoc]
      _ = A * (C * (S * W)) * V⁻¹ := by rw [this]
      _ = (A * C * S) * (W * V⁻¹) := by simp only [mul_assoc]
  have h2 : A * C * S * V'⁻¹ * W' = (A * C * S) * (V'⁻¹ * W') := by simp only [mul_assoc]
  rw [h1, h2] at h
  have h3 := mul_left_cancel h
  rw [eq_inv_mul_iff_mul_eq] at h3
  rw [← h3]
  simp only [mul_assoc]

/-- The group identity behind the key identity `r σ(p) = W p`: it combines the projected ambient
equation with the discrepancy equation, using a central `c` and `B` commuting with `C`. -/
theorem key_identity {Γ : Type*} [Group Γ] {a p e c sX sp C r W B S : Γ}
    (hc : ∀ Y, Commute c Y) (hBC : Commute B C)
    (h4 : a * (p * e * p⁻¹) = C * (r * sX * r⁻¹) * W)
    (hd : a * p * (e * c) * (sX * sp)⁻¹ = B * C * S) (hr : r = B * S * c⁻¹) :
    r * sp = W * p := by
  have e1 : a * p * e = C * r * sX * r⁻¹ * W * p := by
    calc a * p * e = a * (p * e * p⁻¹) * p := by group
      _ = C * (r * sX * r⁻¹) * W * p := by rw [h4]
      _ = C * r * sX * r⁻¹ * W * p := by group
  have e2 : B * C * S = C * r * c := by
    rw [hBC.eq, hr]
    group
  set Q := sX * r⁻¹ * W * p * sp⁻¹ * sX⁻¹ with hQ
  have e3 : C * r * (Q * c) = C * r * c := by
    rw [← e2, ← hd]
    have hcomm : c * (sp⁻¹ * sX⁻¹) = (sp⁻¹ * sX⁻¹) * c := (hc _).eq
    calc C * r * (Q * c) = C * r * sX * r⁻¹ * W * p * (sp⁻¹ * sX⁻¹) * c := by rw [hQ]; group
      _ = a * p * e * (sp⁻¹ * sX⁻¹) * c := by rw [e1]
      _ = a * p * e * (c * (sp⁻¹ * sX⁻¹)) := by rw [hcomm]; group
      _ = a * p * (e * c) * (sX * sp)⁻¹ := by group
  have hQ1 : Q = 1 := mul_eq_right.mp (mul_left_cancel e3)
  have : r⁻¹ * W * p * sp⁻¹ = 1 := by
    calc r⁻¹ * W * p * sp⁻¹ = sX⁻¹ * Q * sX := by rw [hQ]; group
      _ = 1 := by rw [hQ1]; group
  calc r * sp = r * (r⁻¹ * W * p * sp⁻¹) * sp := by rw [this]; group
    _ = W * p := by group

end InnerAbCore

open InnerAbCore

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q}

namespace TorusResolution

variable (R : TorusResolution M.i) (D : TwistedInnerForm θ L)

variable {R D}

/-- A geometric adelic point of the simply connected cover whose image in `L` is toral comes
from `Tsc`. -/
theorem exists_tsc_of_toral' {X : WidePoints R.CG} {s : WidePoints R.T.toGrp}
    (h : wideMap (R.πG ≫ R.dG) X = wideMap R.t s) :
    ∃ v : WidePoints R.Tsc.toGrp, wideMap R.tsc v = X := by
  have hmem : X ∈ ((SubgroupFunctor.range R.t).comap (R.πG ≫ R.dG)).carrier _ :=
    ⟨s, h.symm⟩
  rw [← R.preimage] at hmem
  exact hmem

theorem wideMap_t_r (v : WidePoints R.Tsc.toGrp) :
    wideMap R.t (wideMap R.r v) = wideMap (R.πG ≫ R.dG) (wideMap R.tsc v) := by
  rw [← wideMap_comp, R.r_spec, wideMap_comp]

variable (R) in
theorem isLocallyConstant_action_cover' (X : WidePoints R.CG) :
    IsLocallyConstant fun σ => action R.CG σ X := by
  have hC := R.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom R.CG.X.hom := hC.isAffineHom
  have : Smooth R.CG.X.hom := hC.smooth
  obtain ⟨H, hH, hx⟩ := AdelicCoefficient.exists_open_fix R.CG X
  exact AdelicCoefficient.isLocallyConstant_orbit _ X hH H.one_mem hx

/-- Two lifts of `u` modulo the centre differ by a central point of the cover. -/
theorem isCentralPoint_ratio (H : R.InnerLaws D) {U U' : Gal F → Geom R.CG}
    (hc : ∀ σ, IsCentralPoint (D.u σ * (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ))⁻¹))
    (hc' : ∀ σ, IsCentralPoint (D.u σ * (GaloisH1.onPoints (R.πG ≫ R.dG) (U' σ))⁻¹))
    (σ : Gal F) : IsCentralPoint ((U σ)⁻¹ * U' σ) := by
  apply H.kernel_central
  set p := GaloisH1.onPoints (R.πG ≫ R.dG) (U σ)
  set p' := GaloisH1.onPoints (R.πG ≫ R.dG) (U' σ)
  set a := D.u σ * p⁻¹
  set a' := D.u σ * p'⁻¹
  have hp : p = a⁻¹ * D.u σ := by simp [a]
  have hp' : p' = a'⁻¹ * D.u σ := by simp [a']
  have hm : IsCentralPoint (a * a'⁻¹) := mul_mem (hc σ) (inv_mem (hc' σ))
  have : GaloisH1.onPoints (R.πG ≫ R.dG) ((U σ)⁻¹ * U' σ) = a * a'⁻¹ := by
    rw [map_mul, map_inv]
    change p⁻¹ * p' = _
    rw [hp, hp', mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc a, ← mul_assoc (D.u σ)⁻¹,
      ← (InnerFormTransport.commute_of_isCentralPoint hm (D.u σ)⁻¹).eq, mul_assoc, inv_mul_cancel, mul_one]
  rw [this]
  exact hm

/-- The ambient abelianization class of a point of the inner form is unique. -/
theorem hasInnerAb_unique (H : R.InnerLaws D) {g : AdelicGroupPoints F G}
    {z z' : R.AmbientH0} (hz : R.HasInnerAb D g z) (hz' : R.HasInnerAb D g z') : z = z' := by
  obtain ⟨X, t, w, U, he, hU, hc, hy, hcyc, rfl⟩ := hz
  obtain ⟨X', t', w', U', he', hU', hc', hy', hcyc', rfl⟩ := hz'
  let : Mono R.tsc.hom.hom := R.maxTsc.2.1.mono_overHom
  let : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  have hsame := he.symm.trans he'
  have htor : wideMap (R.πG ≫ R.dG) (X'⁻¹ * X) = wideMap R.t (t' * t⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hsame,
      mul_inv_cancel_right]
  obtain ⟨v, hv⟩ := exists_tsc_of_toral' htor
  have hX : X' = X * (wideMap R.tsc v)⁻¹ := by rw [hv, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have hr : wideMap R.r v = t' * t⁻¹ := by
    apply wideMap_injective R.t
    rw [wideMap_t_r, hv, htor]
  have hh : wideMap (R.πG ≫ R.dG) (wideMap R.tsc v) * wideMap R.t t = wideMap R.t t' := by
    rw [← wideMap_t_r, hr, ← map_mul, inv_mul_cancel_right]
  have hw'' : ∀ σ, w' σ = w σ * (action R.Tsc.toGrp σ v / v) := by
    intro σ
    obtain ⟨y, hyc, hyeq⟩ := hy σ
    obtain ⟨y', hyc', hyeq'⟩ := hy' σ
    obtain ⟨c, hcdef⟩ : ∃ c, c = (U σ)⁻¹ * U' σ := ⟨_, rfl⟩
    have hcen : IsCentralPoint c := hcdef ▸ isCentralPoint_ratio H hc hc' σ
    have hdc := H.diag_central_C c hcen
    have hU'σ : U' σ = U σ * c := by rw [hcdef, mul_inv_cancel_left]
    have hiv : diagonal R.CG (U' σ) = diagonal R.CG (U σ) * diagonal R.CG c := by
      rw [hU'σ, map_mul]
    have h1 : R.AmbientConj (wideMap R.t t) (diagonal R.CG (U' σ)) (y * diagonal R.CG c) := by
      rw [hiv]
      exact H.mul_conj _ _ _ _ _ hyc (H.central_conj _ _ hcen)
    have h3 := H.comp_conj _ _ _ _ _ h1 (H.conj_cover (wideMap R.tsc v) (y * diagonal R.CG c))
    rw [hh] at h3
    have hyy := H.unique_conj _ _ _ _ hyc' h3
    have hv' : action R.CG σ X' = action R.CG σ X * (wideMap R.tsc (action R.Tsc.toGrp σ v))⁻¹ := by
      rw [hX, map_mul, map_inv, wideMap_action]
    have e : diagonal R.CG (U σ) * action R.CG σ X * wideMap R.tsc (w σ) * diagonal R.CG c *
        (wideMap R.tsc v)⁻¹ = diagonal R.CG (U σ) * diagonal R.CG c * action R.CG σ X *
        (wideMap R.tsc (action R.Tsc.toGrp σ v))⁻¹ * wideMap R.tsc (w' σ) := by
      calc _ = X * y * diagonal R.CG c * (wideMap R.tsc v)⁻¹ := by rw [hyeq]
        _ = X' * y' := by rw [hX, hyy]; group
        _ = diagonal R.CG (U' σ) * action R.CG σ X' * wideMap R.tsc (w' σ) := hyeq'
        _ = _ := by rw [hiv, hv']; group
    have e2 := cancel_central hdc e
    rw [← map_inv, ← map_mul, ← map_mul] at e2
    rw [wideMap_injective R.tsc e2, div_eq_mul_inv, mul_comm (action R.Tsc.toGrp σ v) (w σ),
      mul_assoc]
  apply (QuotientGroup.eq).mpr
  refine ⟨((1 : LocallyConstant (Gal F) PUnit), v), ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    exact Subsingleton.elim (α := PUnit.{u+1}) _ _
  · funext σ
    show 1 * action R.Tsc.toGrp σ v / v = (w σ)⁻¹ * w' σ
    rw [hw'' σ, inv_mul_cancel_left, one_mul]
  · show wideMap R.r v = t⁻¹ * t'
    rw [hr, mul_comm]

variable (R D) in
/-- A lift of the inner twisting cochain `u` to the simply connected cover modulo the centre. -/
def IsInnerLift (U : Gal F → Geom R.CG) : Prop :=
  IsLocallyConstant U ∧
    ∀ σ, IsCentralPoint (D.u σ * (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ))⁻¹)

theorem exists_isInnerLift (H : R.InnerLaws D) : ∃ U, R.IsInnerLift D U := by
  choose ℓ hℓ using H.lift_central
  exact ⟨fun σ => ℓ (D.u σ), D.u_cont.comp ℓ, fun σ => hℓ _⟩

/-- The defect of a lift of `u` is central. -/
theorem isCentralPoint_defect (H : R.InnerLaws D) {U : Gal F → Geom R.CG}
    (hU : R.IsInnerLift D U) (σ τ : Gal F) :
    IsCentralPoint (U σ * (σ • U τ) * (U (σ * τ))⁻¹) := by
  apply H.kernel_central
  set π := GaloisH1.onPoints (R.πG ≫ R.dG)
  have ha : ∀ ρ, π (U ρ) = (D.u ρ * (π (U ρ))⁻¹)⁻¹ * D.u ρ := fun ρ => by group
  have hsa := H.smul_central σ _ (hU.2 τ)
  have hd := D.defect_central σ τ
  have hcomm := InnerFormTransport.commute_of_isCentralPoint hsa
  rw [map_mul, map_mul, map_inv, GaloisH1.onPoints_smul, ha σ, ha τ, ha (σ * τ), smul_mul',
    smul_inv']
  set a := D.u σ * (π (U σ))⁻¹
  set b := σ • (D.u τ * (π (U τ))⁻¹)
  set c := D.u (σ * τ) * (π (U (σ * τ)))⁻¹
  have e : a⁻¹ * D.u σ * (b⁻¹ * σ • D.u τ) * (c⁻¹ * D.u (σ * τ))⁻¹ =
      a⁻¹ * b⁻¹ * (D.u σ * (σ • D.u τ) * (D.u (σ * τ))⁻¹) * c := by
    have : D.u σ * b⁻¹ = b⁻¹ * D.u σ := ((InnerFormTransport.commute_of_isCentralPoint (inv_mem hsa)) _).eq.symm
    calc _ = a⁻¹ * (D.u σ * b⁻¹) * σ • D.u τ * (D.u (σ * τ))⁻¹ * c := by group
      _ = _ := by rw [this]; group
  rw [e]
  exact mul_mem (mul_mem (mul_mem (inv_mem (hU.2 σ)) (inv_mem hsa)) hd) (hU.2 (σ * τ))

/-- A decomposition `ψ(g) = π(X) t` and a lift `U` of `u` give an inner abelianization class
of `g`. -/
theorem exists_cycle_of_lift (H : R.InnerLaws D) {g : AdelicGroupPoints F G}
    {U : Gal F → Geom R.CG} (hU : R.IsInnerLift D U) {X : WidePoints R.CG}
    {t : WidePoints R.T.toGrp}
    (he : D.linearPart g = wideMap (R.πG ≫ R.dG) X * wideMap R.t t) :
    ∃ (w : Gal F → WidePoints R.Tsc.toGrp) (_ : (1, w, t) ∈ R.ambient.cycles),
      ∀ σ, ∃ y, R.AmbientConj (wideMap R.t t) (diagonal R.CG (U σ)) y ∧
        X * y = diagonal R.CG (U σ) * action R.CG σ X * wideMap R.tsc (w σ) := by
  let : Mono R.tsc.hom.hom := R.maxTsc.2.1.mono_overHom
  let : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  choose Y hY using fun a : Geom R.CG => H.exists_conj (wideMap R.t t) (diagonal R.CG a)
  set E : Gal F → WidePoints R.CG := fun σ =>
    (diagonal R.CG (U σ) * action R.CG σ X)⁻¹ * (X * Y (U σ)) with hEdef
  have hd : ∀ σ, wideMap (R.πG ≫ R.dG) X * wideMap R.t t * diagonal L.group (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ)) =
      diagonal L.group (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ)) * action L.group σ (wideMap (R.πG ≫ R.dG) X) *
        action L.group σ (wideMap R.t t) := by
    intro σ
    have h0 := H.descent g σ
    set P := diagonal L.group (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ))
    set a := D.u σ * (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ))⁻¹
    have hu : D.u σ = a * GaloisH1.onPoints (R.πG ≫ R.dG) (U σ) := by simp [a]
    have hda := H.diag_central_L a (hU.2 σ)
    rw [he, map_mul (action L.group σ), hu, map_mul] at h0
    apply mul_left_cancel (a := diagonal L.group a)
    calc diagonal L.group a * (wideMap (R.πG ≫ R.dG) X * wideMap R.t t * P)
        = wideMap (R.πG ≫ R.dG) X * wideMap R.t t * (diagonal L.group a * P) := by
          rw [← mul_assoc, (hda _).eq]; group
      _ = diagonal L.group a * P * (action L.group σ (wideMap (R.πG ≫ R.dG) X) * action L.group σ (wideMap R.t t)) :=
          h0
      _ = _ := by group
  have hE : ∀ σ, wideMap (R.πG ≫ R.dG) (E σ) = wideMap R.t (action R.T.toGrp σ t * t⁻¹) := by
    intro σ
    simp only [hEdef]
    rw [map_mul, map_inv, map_mul, map_mul, H.proj_conj _ _ _ (hY _), wideMap_diagonal,
      wideMap_action, map_mul, map_inv, wideMap_action]
    calc _ = (diagonal L.group (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ)) *
            action L.group σ (wideMap (R.πG ≫ R.dG) X))⁻¹ *
          (wideMap (R.πG ≫ R.dG) X * wideMap R.t t * diagonal L.group (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ))) *
            (wideMap R.t t)⁻¹ := by group
      _ = _ := by rw [hd σ]; group
  choose w hw using fun σ => exists_tsc_of_toral' (hE σ)
  have hX : ∀ σ, X * Y (U σ) = diagonal R.CG (U σ) * action R.CG σ X * wideMap R.tsc (w σ) := by
    intro σ
    rw [hw σ, hEdef, mul_inv_cancel_left]
  have hr : ∀ σ, wideMap R.r (w σ) = action R.T.toGrp σ t * t⁻¹ := by
    intro σ
    apply wideMap_injective R.t
    rw [wideMap_t_r, hw σ, hE σ]
  have hσt : ∀ σ, action L.group σ (wideMap R.t t) =
      wideMap (R.πG ≫ R.dG) (wideMap R.tsc (w σ)) * wideMap R.t t := by
    intro σ
    rw [← wideMap_action, ← wideMap_t_r, hr σ, ← map_mul, inv_mul_cancel_right]
  have hloc : IsLocallyConstant w := by
    have h1 : IsLocallyConstant fun σ => (U σ, action R.CG σ X) :=
      hU.1.prodMk (R.isLocallyConstant_action_cover' X)
    have h2 : IsLocallyConstant (wideMap R.tsc ∘ w) := by
      have : wideMap R.tsc ∘ w = (fun p : Geom R.CG × WidePoints R.CG =>
          (diagonal R.CG p.1 * p.2)⁻¹ * (X * Y p.1)) ∘ fun σ => (U σ, action R.CG σ X) := by
        funext σ
        exact hw σ
      rw [this]
      exact h1.comp _
    exact IsLocallyConstant.desc w (wideMap R.tsc) h2 (wideMap_injective R.tsc)
  have hcoc : ∀ σ τ, action R.Tsc.toGrp σ (w τ) * w σ = w (σ * τ) := by
    intro σ τ
    set e := U σ * (σ • U τ) * (U (σ * τ))⁻¹ with hedef
    have hec : IsCentralPoint e := isCentralPoint_defect H hU σ τ
    have hde := H.diag_central_C e hec
    have hUe : diagonal R.CG (U σ) * diagonal R.CG (σ • U τ) =
        diagonal R.CG e * diagonal R.CG (U (σ * τ)) := by
      rw [← map_mul, ← map_mul, hedef, inv_mul_cancel_right]
    -- the Galois conjugate of `y_τ`
    have hg := H.galois_conj σ _ _ _ (hY (U τ))
    rw [hσt σ, action_diagonal'] at hg
    have hc := H.comp_conj _ _ _ _ _ (hY (σ • U τ)) (H.conj_cover (wideMap R.tsc (w σ)) (Y (σ • U τ)))
    have hsy := H.unique_conj _ _ _ _ hg hc
    -- the product `y_σ z`
    have hp1 := H.mul_conj _ _ _ _ _ (hY (U σ)) (hY (σ • U τ))
    have hp2 := H.mul_conj _ _ _ _ _ (H.central_conj (wideMap R.t t) e hec) (hY (U (σ * τ)))
    rw [hUe] at hp1
    have hyz := H.unique_conj _ _ _ _ hp1 hp2
    -- apply `σ` to the equation for `τ`
    have hτ := congrArg (action R.CG σ) (hX τ)
    rw [map_mul, map_mul, map_mul, action_diagonal', ← wideMap_action, hsy] at hτ
    have hστ : action R.CG σ (action R.CG τ X) = action R.CG (σ * τ) X := by
      rw [map_mul]; rfl
    rw [hστ] at hτ
    have hσX : action R.CG σ X = (diagonal R.CG (U σ))⁻¹ * X * Y (U σ) *
        (wideMap R.tsc (w σ))⁻¹ := by
      rw [mul_assoc (diagonal R.CG (U σ))⁻¹ X, hX σ]; group
    have key : diagonal R.CG (σ • U τ) * action R.CG (σ * τ) X *
        (wideMap R.tsc (w (σ * τ)) * (wideMap R.tsc (w σ))⁻¹) =
        diagonal R.CG (σ • U τ) * action R.CG (σ * τ) X *
          wideMap R.tsc (action R.Tsc.toGrp σ (w τ)) := by
      rw [← hτ, hσX]
      have hds : diagonal R.CG (σ • U τ) =
          (diagonal R.CG (U σ))⁻¹ * diagonal R.CG e * diagonal R.CG (U (σ * τ)) := by
        rw [mul_assoc, ← hUe]; group
      calc _ = (diagonal R.CG (U σ))⁻¹ * diagonal R.CG e * (X * Y (U (σ * τ))) *
            (wideMap R.tsc (w σ))⁻¹ := by
            rw [hX (σ * τ), hds]; group
        _ = (diagonal R.CG (U σ))⁻¹ * X * (diagonal R.CG e * Y (U (σ * τ))) *
            (wideMap R.tsc (w σ))⁻¹ := by
            have hc : diagonal R.CG e * X = X * diagonal R.CG e := (hde X).eq
            calc _ = (diagonal R.CG (U σ))⁻¹ * (diagonal R.CG e * X) * Y (U (σ * τ)) *
                  (wideMap R.tsc (w σ))⁻¹ := by group
              _ = (diagonal R.CG (U σ))⁻¹ * (X * diagonal R.CG e) * Y (U (σ * τ)) *
                  (wideMap R.tsc (w σ))⁻¹ := by rw [hc]
              _ = _ := by group
        _ = _ := by rw [← hyz]; group
    have key2 := mul_left_cancel key
    rw [← map_inv, ← map_mul] at key2
    have := wideMap_injective R.tsc key2
    rw [← this, inv_mul_cancel_right]
  refine ⟨w, ⟨IsLocallyConstant.one, hloc, ?_, ?_, ?_⟩, fun σ => ⟨Y (U σ), hY _, hX σ⟩⟩
  · intro σ τ υ
    exact Subsingleton.elim (α := PUnit.{u+1}) _ _
  · intro σ τ
    show action R.Tsc.toGrp σ (w τ) * w σ = 1 * w (σ * τ)
    rw [one_mul, hcoc]
  · intro σ
    show action R.T.toGrp σ t = wideMap R.r (w σ) * t
    rw [hr σ, inv_mul_cancel_right]

theorem hasInnerAb_of_lift (H : R.InnerLaws D) {g : AdelicGroupPoints F G}
    {U : Gal F → Geom R.CG} (hU : R.IsInnerLift D U) {X : WidePoints R.CG}
    {t : WidePoints R.T.toGrp}
    (he : D.linearPart g = wideMap (R.πG ≫ R.dG) X * wideMap R.t t) :
    ∃ z, R.HasInnerAb D g z := by
  obtain ⟨w, h, hy⟩ := exists_cycle_of_lift H hU he
  exact ⟨_, X, t, w, U, he, hU.1, hU.2, hy, h, rfl⟩

theorem exists_hasInnerAb (H : R.InnerLaws D) (g : AdelicGroupPoints F G) :
    ∃ z, R.HasInnerAb D g z := by
  obtain ⟨U, hU⟩ := exists_isInnerLift H
  obtain ⟨X, t, he⟩ := H.factor (D.linearPart g)
  exact hasInnerAb_of_lift H hU he

/-- The linear part `ψ` is multiplicative. -/
theorem _root_.Langlands.Stabilization.TwistedElliptic.TwistedInnerForm.linearPart_mul
    (D : TwistedInnerForm θ L) (g g' : AdelicGroupPoints F G) :
    D.linearPart (g * g') = D.linearPart g * D.linearPart g' := by
  have h : ∀ g, D.linearPart g =
      Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
        ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm (extend G g) ≫
          D.groupIso.hom.hom.hom) := by
    intro g
    simp only [TwistedInnerForm.linearPart, TwistedInnerForm.phiAdelic, mul_inv_cancel_right]
  rw [h, h, h, map_mul, map_mul]
  rw [MonObj.mul_comp, map_mul]

theorem hasInnerAb_mul (H : R.InnerLaws D) {g g' : AdelicGroupPoints F G} {z z' : R.AmbientH0}
    (hz : R.HasInnerAb D g z) (hz' : R.HasInnerAb D g' z') : R.HasInnerAb D (g * g') (z * z') := by
  have hz'c := hz'
  obtain ⟨X, t, w, U, he, hU, hc, hy, hcyc, rfl⟩ := hz
  obtain ⟨X', t', w', U', he', -, -, -, -, -⟩ := hz'
  have hUl : R.IsInnerLift D U := ⟨hU, hc⟩
  obtain ⟨w₁, hcyc₁, hy₁⟩ := exists_cycle_of_lift H hUl he'
  have hz₁ : R.HasInnerAb D g' (R.ambient.classOf ⟨(1, w₁, t'), hcyc₁⟩) :=
    ⟨X', t', w₁, U, he', hU, hc, hy₁, hcyc₁, rfl⟩
  rw [← hasInnerAb_unique H hz₁ hz'c, ← map_mul R.ambient.classOf]
  choose Q hQ using fun a : WidePoints R.CG => H.exists_conj (wideMap R.t t) a
  have hσt : ∀ σ, action L.group σ (wideMap R.t t) =
      wideMap (R.πG ≫ R.dG) (wideMap R.tsc (w σ)) * wideMap R.t t := by
    intro σ
    have h5 : action R.T.toGrp σ t = wideMap R.r (w σ) * t := hcyc.2.2.2.2 σ
    rw [← wideMap_action, h5, map_mul, wideMap_t_r]
  have hprod : ((⟨(1, w, t), hcyc⟩ : R.ambient.cycles) * ⟨(1, w₁, t'), hcyc₁⟩ :
      R.ambient.cycles).1 = (1, w * w₁, t * t') := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact mul_one _
    · rfl
    · rfl
  refine ⟨X * Q X', t * t', w * w₁, U, ?_, hU, hc, ?_, ?_, ?_⟩
  · rw [TwistedInnerForm.linearPart_mul, he, he', map_mul, map_mul, H.proj_conj _ _ _ (hQ X')]
    group
  rotate_left
  · exact hprod ▸ (_ * _ : R.ambient.cycles).2
  · congr 1
  · intro σ
    obtain ⟨y, hyc, hyeq⟩ := hy σ
    obtain ⟨y', hyc', hyeq'⟩ := hy₁ σ
    refine ⟨Q y', ?_, ?_⟩
    · rw [map_mul]
      exact H.comp_conj _ _ _ _ _ hyc' (hQ y')
    · -- `τ_t(X' y')` computed in two ways
      have h1 := H.mul_conj _ _ _ _ _ (hQ X') (hQ y')
      have h2 := H.mul_conj _ _ _ _ _ (H.mul_conj _ _ _ _ _ hyc (hQ (action R.CG σ X')))
        (H.torus_conj t (w₁ σ))
      rw [← hyeq'] at h2
      have h12 := H.unique_conj _ _ _ _ h1 h2
      -- `σ(τ_t X')`
      have hg := H.galois_conj σ _ _ _ (hQ X')
      rw [hσt σ] at hg
      have hc2 := H.comp_conj _ _ _ _ _ (hQ (action R.CG σ X'))
        (H.conj_cover (wideMap R.tsc (w σ)) (Q (action R.CG σ X')))
      have hsq := H.unique_conj _ _ _ _ hg hc2
      rw [map_mul (action R.CG σ), hsq, Pi.mul_apply, map_mul (wideMap R.tsc)]
      calc X * Q X' * Q y' = X * (Q X' * Q y') := by group
        _ = X * y * Q (action R.CG σ X') * wideMap R.tsc (w₁ σ) := by rw [h12]; group
        _ = _ := by rw [hyeq]; group

/-- The inner abelianization is the graph of a homomorphism `G(𝔸) → H⁰_ab`. -/
theorem exists_hom (H : R.InnerLaws D) :
    ∃ b : AdelicGroupPoints F G →* R.AmbientH0, ∀ g z, R.HasInnerAb D g z ↔ b g = z := by
  choose f hf using exists_hasInnerAb H
  have hmul : ∀ g g', f (g * g') = f g * f g' := fun g g' =>
    hasInnerAb_unique H (hf (g * g')) (hasInnerAb_mul H (hf g) (hf g'))
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := hmul }, fun g z => ⟨fun h => ?_, ?_⟩⟩
  · have h1 := hmul 1 1
    rw [mul_one] at h1
    exact (mul_eq_left.mp h1.symm)
  · exact hasInnerAb_unique H (hf g) h
  · rintro rfl
    exact hf g

theorem exists_continuous_hom (H : R.InnerLaws D) (hsmall : R.SmallNearOne D) :
    ∃ b : AdelicGroupPoints F G →ₜ* R.AmbientH0, ∀ g z, R.HasInnerAb D g z ↔ b g = z := by
  obtain ⟨b, hb⟩ := exists_hom H
  have hE : Continuous R.ambientEdge := GroupTopology.coinduced_continuous _
  have hc : Continuous b := by
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [ContinuousAt, Filter.tendsto_def]
    intro V hV
    have hW : (fun s => b g₀ * R.ambientEdge s) ⁻¹' V ∈ nhds (1 : Points R.T 𝔸[F]) :=
      (continuous_const.mul hE).continuousAt.preimage_mem_nhds (by
        simpa only [Pi.mul_apply, map_one, mul_one] using hV)
    obtain ⟨N, hN, hNW⟩ := hsmall g₀ _ hW
    refine Filter.mem_of_superset hN fun g hg => ?_
    obtain ⟨s, hs, hgs⟩ := hNW g hg
    show b g ∈ V
    have hbg : b g = b g₀ * R.ambientEdge s := by
      rw [← (hb _ _).mp hgs, ← map_mul, mul_inv_cancel_left]
    rw [hbg]
    exact hs
  exact ⟨⟨b, hc⟩, hb⟩

theorem mem_K₁_of_innerMatches (hcov : R.ImageCovers D) {κ : R.K}
    (h : R.InnerMatches D κ 1) : κ ∈ R.K₁ := by
  intro z
  obtain ⟨g, z', hz', he⟩ := hcov z
  rw [← he]
  exact h g z' hz'

end TorusResolution

namespace Enlargement

variable {R : TorusResolution M.i} {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {g : AdelicGroupPoints F G}

/-- Right translation by `j(ψ(g))` leaves the discrepancy unchanged, because `ψ(g)` commutes
with the twisting cochain in the sense `ψ(g) u_σ = u_σ σ(ψ(g))`. -/
theorem discrepancy_translate
    (hdesc : ∀ σ, D.linearPart g * diagonal L.group (D.u σ) =
      diagonal L.group (D.u σ) * action L.group σ (D.linearPart g))
    (x : WidePoints P.H) (σ : Gal F) :
    P.discrepancy D (x * wideMap P.j (D.linearPart g)) σ = P.discrepancy D x σ := by
  unfold Enlargement.discrepancy
  have h2 : wideMap P.j (D.linearPart g) * wideMap P.j (diagonal L.group (D.u σ)) =
      wideMap P.j (diagonal L.group (D.u σ)) * action P.H σ (wideMap P.j (D.linearPart g)) := by
    rw [← map_mul, hdesc σ, map_mul, wideMap_action]
  rw [map_mul (action P.H σ), mul_inv_rev, mul_assoc x, h2]
  group

theorem exists_unique_rightTranslate
    (hdesc : ∀ σ, D.linearPart g * diagonal L.group (D.u σ) =
      diagonal L.group (D.u σ) * action L.group σ (D.linearPart g))
    (hD : P.Descent D) (a : P.Space D) :
    ∃! b, P.RightTranslate D a g b := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  have hadm : P.Admissible D (x * wideMap P.j (D.linearPart g)) := by
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := a.property x hx
    exact ⟨b, hb1, hb2, hb3, fun σ => by rw [discrepancy_translate hdesc]; exact hb4 σ⟩
  obtain ⟨a', ha'⟩ := (hD.1 _).mp hadm
  have key : ∀ b, P.RightTranslate D a g b ↔
      b.val = Quotient.mk _ (x * wideMap P.j (D.linearPart g)) := by
    intro b
    constructor
    · intro h
      exact (h x hx).symm
    · intro h x₀ hx₀
      rw [h]
      apply Quotient.sound
      have h0 := QuotientGroup.rightRel_apply.mp (Quotient.exact (hx₀.trans hx.symm))
      refine QuotientGroup.rightRel_apply.mpr ?_
      simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using h0
  exact ⟨a', (key a').mpr ha'.symm, fun b hb => Subtype.ext (((key b).mp hb).trans ha')⟩

variable {x : WidePoints P.H}

theorem stableCover_eq (k : WidePoints R.CI) :
    wideMap P.stableCover k = wideMap P.ambientCover (wideMap R.lift k) :=
  wideMap_comp _ _ k

theorem ambientCover_diagonal (a : Geom R.CG) :
    wideMap P.ambientCover (diagonal R.CG a) =
      P.constantPoint (GaloisH1.onPoints (R.πG ≫ R.dG) a) := by
  unfold Enlargement.ambientCover
  rw [← Category.assoc, wideMap_comp, wideMap_diagonal]
  rfl

theorem j_diagonal_u (A : P.Factorization D x) (σ : Gal F) :
    wideMap P.j (diagonal L.group (D.u σ)) =
      wideMap P.ambientCover (diagonal R.CG (A.U σ)) * P.constantPoint (A.z σ) := by
  rw [ambientCover_diagonal, ← map_mul]
  change P.constantPoint (D.u σ) = _
  rw [A.twist_eq σ]
  rfl

theorem action_point (A : P.Factorization D x) (σ : Gal F) :
    action P.H σ x =
      wideMap P.ambientCover (action R.CG σ A.X) * action P.H σ (wideMap P.t A.t) := by
  have h := congrArg (action P.H σ) A.point_eq
  rw [map_mul, ← wideMap_action P.ambientCover] at h
  exact h

/-- The residual toral factor moves `t` by the ambient cocycle: `r_σ σ(t) = tsc(w_σ) t`. -/
theorem residual_mul_action (E : P.TranslateLaws) (A : P.Factorization D x)
    {w : Gal F → WidePoints R.Tsc.toGrp} (hA : A.AmbientEquation w) (σ : Gal F) :
    A.residual σ * action P.H σ (wideMap P.t A.t) =
      wideMap P.ambientCover (wideMap R.tsc (w σ)) * wideMap P.t A.t := by
  obtain ⟨y, v, hy, hv, heq⟩ := hA σ
  have h4 := congrArg (wideMap P.ambientCover) heq
  rw [map_mul, map_mul, map_mul, E.proj_conj _ _ _ hy, E.proj_conj _ _ _ hv] at h4
  have hd : wideMap P.ambientCover A.X * wideMap P.t A.t *
      (wideMap P.ambientCover (diagonal R.CG (A.U σ)) * P.constantPoint (A.z σ)) *
      (wideMap P.ambientCover (action R.CG σ A.X) * action P.H σ (wideMap P.t A.t))⁻¹ =
      P.constantPoint (A.b σ) * wideMap P.ambientCover (wideMap R.lift (A.k σ)) *
        wideMap P.stableTorus (A.s σ) := by
    rw [← action_point A σ, ← j_diagonal_u A σ, ← A.point_eq, ← stableCover_eq]
    exact A.discrepancy_eq σ
  have hBC : Commute (P.constantPoint (A.b σ))
      (wideMap P.ambientCover (wideMap R.lift (A.k σ))) := by
    rw [← stableCover_eq]
    exact E.centerJ_commute _ (A.centerJ σ) (A.k σ)
  exact key_identity (E.central_j _ (A.central σ)) hBC h4 hd rfl

/-- The cochain `U` of a factorization lifts `u` modulo the centre. -/
theorem isInnerLift_U (A : P.Factorization D x) : R.IsInnerLift D A.U := by
  refine ⟨A.U_cont, fun σ => ?_⟩
  have hc := (InnerFormTransport.commute_of_isCentralPoint (A.central σ)
    (GaloisH1.onPoints (R.πG ≫ R.dG) (A.U σ))).eq
  have e : D.u σ * (GaloisH1.onPoints (R.πG ≫ R.dG) (A.U σ))⁻¹ = A.z σ := by
    rw [A.twist_eq σ]
    change GaloisH1.onPoints (R.πG ≫ R.dG) (A.U σ) * A.z σ *
      (GaloisH1.onPoints (R.πG ≫ R.dG) (A.U σ))⁻¹ = A.z σ
    rw [← hc]
    group
  rw [e]
  exact A.central σ

/-- Right translation by `j(ψ(g))` multiplies a represented class by the image of the inner
abelianization of `g`. -/
theorem represents_translate (H : R.InnerLaws D) (E : P.TranslateLaws)
    {A : P.Factorization D x} {c : R.ClassH0} (hA : A.Represents c) {z : R.AmbientH0}
    (hz : R.HasInnerAb D g z) :
    ∃ A'' : P.Factorization D (x * wideMap P.j (D.linearPart g)),
      A''.Represents (c * R.ambientToClasses z) := by
  obtain ⟨Xg, tg, w₀, U₀, heg, -⟩ := id hz
  obtain ⟨wg, hcg, hyg⟩ := TorusResolution.exists_cycle_of_lift H (isInnerLift_U A) heg
  have hzg : R.HasInnerAb D g (R.ambient.classOf ⟨(1, wg, tg), hcg⟩) :=
    ⟨Xg, tg, wg, A.U, heg, A.U_cont, (isInnerLift_U A).2, hyg, hcg, rfl⟩
  rw [← TorusResolution.hasInnerAb_unique H hzg hz]
  obtain ⟨Y, hY⟩ := E.exists_conj (wideMap P.t A.t) Xg
  have hj1 : wideMap P.j (wideMap (R.πG ≫ R.dG) Xg) = wideMap P.ambientCover Xg := by
    rw [← wideMap_comp, Category.assoc]
    rfl
  have hj2 : wideMap P.j (wideMap R.t tg) = wideMap P.t (wideMap P.incl tg) := by
    rw [← wideMap_comp, ← wideMap_comp, P.incl_spec]
  have hpt : x * wideMap P.j (D.linearPart g) =
      wideMap P.ambientCover (A.X * Y) * wideMap P.t (A.t * wideMap P.incl tg) := by
    calc x * wideMap P.j (D.linearPart g) =
        wideMap P.ambientCover A.X * wideMap P.t A.t * wideMap P.j (D.linearPart g) := by
          rw [← A.point_eq]
      _ = _ := by
        rw [heg, map_mul (wideMap P.j), hj1, hj2, map_mul (wideMap P.ambientCover),
          map_mul (wideMap P.t), E.proj_conj _ _ _ hY]
        group
  let A'' : P.Factorization D (x * wideMap P.j (D.linearPart g)) :=
    { A with
      X := A.X * Y
      t := A.t * wideMap P.incl tg
      point_eq := hpt
      discrepancy_eq := fun σ =>
        (discrepancy_translate (H.descent g) x σ).trans (A.discrepancy_eq σ) }
  refine ⟨A'', ?_⟩
  obtain ⟨d, w, hdc, hwc, hst, ham, hcyc, hcls⟩ := hA
  subst hcls
  refine ⟨d, w * wg, hdc, hwc.mul hcg.2.1, hst, ?_, ?_⟩
  · intro σ
    obtain ⟨y, v, hy, hv, hyeq⟩ := ham σ
    obtain ⟨yg, hygc, hygeq⟩ := hyg σ
    obtain ⟨y'', hy''⟩ := E.exists_conj (wideMap P.t A.t) yg
    obtain ⟨Q, hQ⟩ := E.exists_conj (wideMap P.t A.t) (action R.CG σ Xg)
    obtain ⟨vY, hvY⟩ := E.exists_conj (A.residual σ) (action R.CG σ Y)
    have hvYeq : vY = wideMap R.tsc (w σ) * Q * (wideMap R.tsc (w σ))⁻¹ := by
      have h1 := E.comp_conj _ _ _ _ _ (E.galois_conj σ _ _ _ hY) hvY
      rw [residual_mul_action E A ham σ] at h1
      exact E.unique_conj _ _ _ _ h1 (E.comp_conj _ _ _ _ _ hQ (E.conj_cover _ Q))
    have hYy : Y * y'' = y * Q * wideMap R.tsc (wg σ) := by
      have h3 := E.mul_conj _ _ _ _ _ hY hy''
      rw [hygeq] at h3
      exact E.unique_conj _ _ _ _ h3
        (E.mul_conj _ _ _ _ _ (E.mul_conj _ _ _ _ _ hy hQ) (E.torus_conj A.t (wg σ)))
    refine ⟨y'', v * vY, ?_, ?_, ?_⟩
    · show P.EnlConj (wideMap P.t (A.t * wideMap P.incl tg)) (diagonal R.CG (A.U σ)) y''
      rw [map_mul, ← hj2]
      exact E.comp_conj _ _ _ _ _ (E.conj_j _ _ _ hygc) hy''
    · show P.EnlConj (A.residual σ) (action R.CG σ (A.X * Y)) (v * vY)
      rw [map_mul]
      exact E.mul_conj _ _ _ _ _ hv hvY
    · show A.X * Y * y'' = wideMap R.lift (A.k σ) * (v * vY) * wideMap R.tsc (w σ * wg σ)
      rw [hvYeq, map_mul (wideMap R.tsc), mul_assoc A.X Y y'', hYy]
      calc A.X * (y * Q * wideMap R.tsc (wg σ)) = A.X * y * Q * wideMap R.tsc (wg σ) := by
            group
        _ = _ := by
          rw [hyeq]
          group
  · let M : R.tori.classes.cycles := ⟨A.triple d w, hcyc⟩ *
      R.tori.projection.cycles (R.fromAmbient.cycles ⟨(1, wg, tg), hcg⟩)
    have hprod : M.1 = A''.triple d (w * wg) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext p
        exact mul_one (proj R.Ssc (d p))
      · funext σ
        exact (map_mul (proj R.Tsc) (w σ) (wg σ)).symm
      · show _ * _ = proj R.V (wideMap P.v (A.t * wideMap P.incl tg))
        rw [map_mul (wideMap P.v), map_mul (proj R.V), ← wideMap_comp, P.v_spec]
        rfl
    refine ⟨hprod ▸ M.2, ?_⟩
    change _ = R.tori.classes.classOf ⟨A.triple d w, hcyc⟩ *
      R.tori.classes.classOf (R.tori.projection.cycles (R.fromAmbient.cycles ⟨(1, wg, tg), hcg⟩))
    rw [← map_mul]
    congr 1
    exact Subtype.ext hprod.symm

/-- The class of a right translate is the old class times the image of the inner
abelianization. -/
theorem classOf_translate (H : R.InnerLaws D) (E : P.TranslateLaws) (hD : P.Descent D)
    (hq : D.IsSpecialPoint q) (TC : TransporterClassStatement.{u}) (a b : P.Space D)
    (hb : P.RightTranslate D a g b) {z : R.AmbientH0} (hz : R.HasInnerAb D g z) :
    P.classOf D b = P.classOf D a * R.ambientToClasses z := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  obtain ⟨A, hA⟩ := ((hD.2.2 a).2 x hx).2
  obtain ⟨A'', hA''⟩ := represents_translate H E hA hz
  have hbx := hb x hx
  obtain ⟨B, hB⟩ := ((hD.2.2 b).2 _ hbx).2
  have htr : P.IsTransporter D (P.endpoint D b) (x * wideMap P.j (D.linearPart g)) :=
    (((hD.2.2 b).2 _ hbx).1 _).mpr rfl
  obtain ⟨-, c, hc⟩ := TC D P _ _ hq htr
  rw [((hc B).1 _).mp hB]
  exact (((hc A'').1 _).mp hA'').symm

end Enlargement

/-- Combine the inner cochain calculation with descent and uniqueness for transporters. -/
theorem specialBracketReduction : SpecialBracketReductionStatement.{u} := by
  intro laws small covers translates space classes F _ _ G hG θ L D q M R hq
  have H := laws hG D R hq
  refine ⟨TorusResolution.exists_continuous_hom H (small hG D R hq),
    fun _ => TorusResolution.mem_K₁_of_innerMatches (covers hG D R hq), ?_⟩
  intro P a g
  have hD := (space hG D P hq).1
  exact ⟨Enlargement.exists_unique_rightTranslate (H.descent g) hD a,
    fun b _ hb hz => Enlargement.classOf_translate H (translates hG D P hq) hD hq classes a b hb hz⟩

end Langlands.Stabilization.TwistedElliptic
