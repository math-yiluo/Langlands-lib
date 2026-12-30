import Langlands.Stabilization.TwistedElliptic.PeriodicityMeasure
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof
import Langlands.Stabilization.TwistedElliptic.TranslateLawsProof
import Langlands.Stabilization.TwistedElliptic.InnerLawsProof

/-! # Class shifts for adelic translations by the enlarged inner form -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer InnerAbCore TorusResolution

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

namespace Enlargement

/-- Conjugation in the enlargement fixes the centre of the simply connected cover. -/
theorem TranslateLaws.central_conj (E : P.TranslateLaws) (h : WidePoints P.H)
    (c : Geom R.CG) (hc : IsCentralPoint c) :
    P.EnlConj h (diagonal R.CG c) (diagonal R.CG c) := by
  obtain ⟨_, U, p, k, hf, hs, hl, hk, _⟩ := E.exists_conj h (diagonal R.CG c)
  refine ⟨U, p, k, hf, hs, hl, hk, ?_⟩
  have hz : diagonal R.CG c ∈ (center R.CG).carrier _ := (center R.CG).comp_mem _ hc
  rw [← (mem_center.mp hz U p k).eq, mul_inv_cancel_right]

namespace Inner

variable {Y : P.Inner D} {g : AdelicGroupPoints F Y.B}

/-- The ambient torus factor varies by an element of the original torus under Galois.
The added factor `t` is defined over the adeles. -/
theorem action_torus (s : WidePoints R.T.toGrp) (t : Points P.T 𝔸[F]) (σ : Gal F) :
    action P.H σ (wideMap P.t (wideMap P.incl s * extend P.T.toGrp t)) =
      wideMap P.j (wideMap R.t (action R.T.toGrp σ s * s⁻¹)) *
        wideMap P.t (wideMap P.incl s * extend P.T.toGrp t) := by
  rw [← wideMap_action, map_mul, action_extend, ← wideMap_action, ← wideMap_comp R.t,
    ← P.incl_spec, wideMap_comp, ← map_mul (wideMap P.t), map_mul (wideMap P.incl),
    map_inv, mul_assoc, inv_mul_cancel_left]

/-- The twist represented by a lift `U` acts on the translating element by conjugation.
The central discrepancy in the lift has no effect. -/
theorem translate_descent (E : P.TranslateLaws) (g : AdelicGroupPoints F Y.B)
    {U : Gal F → Geom R.CG} (hU : R.IsInnerLift D U) (σ : Gal F) :
    Y.wide (extend Y.B g) * wideMap P.ambientCover (diagonal R.CG (U σ)) =
      wideMap P.ambientCover (diagonal R.CG (U σ)) * action P.H σ (Y.wide (extend Y.B g)) := by
  let z := D.u σ * (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ))⁻¹
  have hz := E.central_j z (hU.2 σ) (Y.wide (extend Y.B g))
  have hu : wideMap P.j (diagonal L.group (D.u σ)) =
      P.constantPoint z * wideMap P.ambientCover (diagonal R.CG (U σ)) := by
    rw [ambientCover_diagonal, ← map_mul]
    unfold z
    rw [inv_mul_cancel_right]
    rfl
  have hw := action_wide Y σ (extend Y.B g)
  rw [action_extend, hu] at hw
  apply mul_left_cancel (a := P.constantPoint z)
  rw [← mul_assoc, hz.eq, mul_assoc, ← mul_assoc (P.constantPoint z), hw]
  group

/-- The same ambient equation for a translating element holds with every lift of the
inner twisting cochain. -/
def ShiftEquation (P : Enlargement M R) (X : WidePoints R.CG) (b : WidePoints P.T.toGrp)
    (w : Gal F → WidePoints R.Tsc.toGrp) (U : Gal F → Geom R.CG) : Prop :=
  ∀ σ, ∃ y, P.EnlConj (wideMap P.t b) (diagonal R.CG (U σ)) y ∧
    X * y = diagonal R.CG (U σ) * action R.CG σ X * wideMap R.tsc (w σ)

theorem ShiftEquation.change_lift (H : R.InnerLaws D) (E : P.TranslateLaws)
    {X : WidePoints R.CG} {b : WidePoints P.T.toGrp} {w : Gal F → WidePoints R.Tsc.toGrp}
    {U U' : Gal F → Geom R.CG} (hU : R.IsInnerLift D U) (hU' : R.IsInnerLift D U')
    (h : ShiftEquation P X b w U) : ShiftEquation P X b w U' := by
  intro σ
  let c := (U σ)⁻¹ * U' σ
  have hc : IsCentralPoint c := isCentralPoint_ratio H hU.2 hU'.2 σ
  have hu : diagonal R.CG (U' σ) = diagonal R.CG (U σ) * diagonal R.CG c := by
    rw [← map_mul, show U σ * c = U' σ from mul_inv_cancel_left _ _]
  obtain ⟨y, hy, he⟩ := h σ
  rw [hu]
  refine ⟨_, E.mul_conj _ _ _ _ _ hy (E.central_conj _ c hc), ?_⟩
  rw [← mul_assoc X, he]
  simp only [mul_assoc]
  rw [(H.diag_central_C c hc (action R.CG σ X * wideMap R.tsc (w σ))).eq,
    mul_assoc (action R.CG σ X)]

set_option maxHeartbeats 1300000 in
/-- The simply connected factor of a translation determines an ambient cycle. The
extra adelic torus factor disappears from its differential. -/
theorem exists_shift_cycle (H : R.InnerLaws D) (E : P.TranslateLaws)
    {X : WidePoints R.CG} {s : WidePoints R.T.toGrp} {t : Points P.T 𝔸[F]}
    (he : Y.wide (extend Y.B g) = wideMap P.ambientCover X *
      wideMap P.t (wideMap P.incl s * extend P.T.toGrp t)) :
    ∃ (w : Gal F → WidePoints R.Tsc.toGrp) (_ : (1, w, s) ∈ R.ambient.cycles),
      ∀ U, R.IsInnerLift D U → ShiftEquation P X (wideMap P.incl s * extend P.T.toGrp t) w U := by
  let : Mono R.tsc.hom.hom := R.maxTsc.2.1.mono_overHom
  let : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  let : Mono P.j.hom.hom := P.closedJ.mono_overHom
  obtain ⟨U, hU⟩ := exists_isInnerLift H
  let b := wideMap P.incl s * extend P.T.toGrp t
  let B := wideMap P.t b
  choose y hy using fun a : Geom R.CG => E.exists_conj B (diagonal R.CG a)
  let d : Gal F → WidePoints R.CG := fun σ =>
    (diagonal R.CG (U σ) * action R.CG σ X)⁻¹ * (X * y (U σ))
  have hd (σ : Gal F) : wideMap (R.πG ≫ R.dG) (d σ) =
      wideMap R.t (action R.T.toGrp σ s * s⁻¹) := by
    have hd' := translate_descent E g hU σ
    rw [he, map_mul (action P.H σ), ← wideMap_action, action_torus] at hd'
    apply wideMap_injective P.j
    rw [← wideMap_comp, Category.assoc]
    change wideMap P.ambientCover (d σ) = _
    unfold d
    rw [map_mul, map_inv, map_mul, map_mul, E.proj_conj _ _ _ (hy _)]
    change (_ * _)⁻¹ * (_ * (B * _ * B⁻¹)) = _
    rw [inv_mul_eq_iff_eq_mul]
    apply mul_right_cancel (b := B)
    simpa only [B, b, mul_assoc, inv_mul_cancel, mul_one] using hd'
  choose w hw using fun σ => exists_tsc_of_toral' (hd σ)
  have hX (σ : Gal F) : X * y (U σ) =
      diagonal R.CG (U σ) * action R.CG σ X * wideMap R.tsc (w σ) := by
    rw [hw σ]
    unfold d
    rw [mul_inv_cancel_left]
  have hr (σ : Gal F) : wideMap R.r (w σ) = action R.T.toGrp σ s * s⁻¹ := by
    apply wideMap_injective R.t
    rw [wideMap_t_r, hw σ, hd σ]
  have hσt (σ : Gal F) : action P.H σ B =
      wideMap P.ambientCover (wideMap R.tsc (w σ)) * B := by
    unfold B b
    rw [action_torus, ← hr, wideMap_t_r, ← wideMap_comp, Category.assoc]
    rfl
  have hloc : IsLocallyConstant w := by
    have h1 : IsLocallyConstant fun σ => (U σ, action R.CG σ X) :=
      hU.1.prodMk (R.isLocallyConstant_action_cover' X)
    have h2 : IsLocallyConstant (wideMap R.tsc ∘ w) := by
      have : wideMap R.tsc ∘ w = (fun p : Geom R.CG × WidePoints R.CG =>
          (diagonal R.CG p.1 * p.2)⁻¹ * (X * y p.1)) ∘ fun σ => (U σ, action R.CG σ X) := by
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
    have hg := E.galois_conj σ _ _ _ (hy (U τ))
    rw [hσt σ, action_diagonal'] at hg
    have hc := E.comp_conj _ _ _ _ _ (hy (σ • U τ)) (E.conj_cover (wideMap R.tsc (w σ)) (y (σ • U τ)))
    have hsy := E.unique_conj _ _ _ _ hg hc
    -- the product `y_σ z`
    have hp1 := E.mul_conj _ _ _ _ _ (hy (U σ)) (hy (σ • U τ))
    have hp2 := E.mul_conj _ _ _ _ _ (E.central_conj B e hec) (hy (U (σ * τ)))
    rw [hUe] at hp1
    have hyz := E.unique_conj _ _ _ _ hp1 hp2
    -- apply `σ` to the equation for `τ`
    have hτ := congrArg (action R.CG σ) (hX τ)
    rw [map_mul, map_mul, map_mul, action_diagonal', ← wideMap_action, hsy] at hτ
    have hστ : action R.CG σ (action R.CG τ X) = action R.CG (σ * τ) X := by
      rw [map_mul]; rfl
    rw [hστ] at hτ
    have hσX : action R.CG σ X = (diagonal R.CG (U σ))⁻¹ * X * y (U σ) *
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
      calc _ = (diagonal R.CG (U σ))⁻¹ * diagonal R.CG e * (X * y (U (σ * τ))) *
            (wideMap R.tsc (w σ))⁻¹ := by
            rw [hX (σ * τ), hds]; group
        _ = (diagonal R.CG (U σ))⁻¹ * X * (diagonal R.CG e * y (U (σ * τ))) *
            (wideMap R.tsc (w σ))⁻¹ := by
            have hc : diagonal R.CG e * X = X * diagonal R.CG e := (hde X).eq
            calc _ = (diagonal R.CG (U σ))⁻¹ * (diagonal R.CG e * X) * y (U (σ * τ)) *
                  (wideMap R.tsc (w σ))⁻¹ := by group
              _ = (diagonal R.CG (U σ))⁻¹ * (X * diagonal R.CG e) * y (U (σ * τ)) *
                  (wideMap R.tsc (w σ))⁻¹ := by rw [hc]
              _ = _ := by group
        _ = _ := by rw [← hyz]; group
    have key2 := mul_left_cancel key
    rw [← map_inv, ← map_mul] at key2
    have := wideMap_injective R.tsc key2
    rw [← this, inv_mul_cancel_right]
  refine ⟨w, ⟨IsLocallyConstant.one, hloc, ?_, ?_, ?_⟩,
    fun _ hU' => ShiftEquation.change_lift H E hU hU' (fun σ => ⟨y (U σ), hy _, hX σ⟩)⟩
  · intro σ τ υ
    exact Subsingleton.elim (α := PUnit.{u+1}) _ _
  · intro σ τ
    show action R.Tsc.toGrp σ (w τ) * w σ = 1 * w (σ * τ)
    rw [one_mul, hcoc]
  · intro σ
    show action R.T.toGrp σ s = wideMap R.r (w σ) * s
    rw [hr σ, inv_mul_cancel_right]

set_option maxHeartbeats 1000000 in
/-- Multiply a transporter factorization by a translating element written in the
simply connected cover and enlarged torus. Its class acquires an ambient class
and the edge class of the added torus point. -/
theorem represents_acts (E : P.TranslateLaws) {x : WidePoints P.H}
    {A : P.Factorization D x} {c : R.ClassH0} (hA : A.Represents c)
    {Xg : WidePoints R.CG} {s : WidePoints R.T.toGrp} {t : Points P.T 𝔸[F]}
    (he : Y.wide (extend Y.B g) = wideMap P.ambientCover Xg *
      wideMap P.t (wideMap P.incl s * extend P.T.toGrp t))
    {wg : Gal F → WidePoints R.Tsc.toGrp} (hcg : (1, wg, s) ∈ R.ambient.cycles)
    (hyg : ShiftEquation P Xg (wideMap P.incl s * extend P.T.toGrp t) wg A.U) :
    ∃ A' : P.Factorization D (Y.acts x g), A'.Represents
      (c * R.ambientToClasses (R.ambient.classOf ⟨(1, wg, s), hcg⟩) *
        R.tori.classEdge (AdelicGroupPoints.map F _ _ P.v t)) := by
  let tg := wideMap P.incl s * extend P.T.toGrp t
  obtain ⟨Z, hZ⟩ := E.exists_conj (wideMap P.t A.t) Xg
  have hpt : Y.acts x g =
      wideMap P.ambientCover (A.X * Z) * wideMap P.t (A.t * tg) := by
    unfold acts
    conv_lhs => rw [he, A.point_eq]
    conv_rhs =>
      rw [map_mul (wideMap P.ambientCover), map_mul (wideMap P.t), E.proj_conj _ _ _ hZ]
    unfold tg
    group
  let A' : P.Factorization D (Y.acts x g) :=
    { A with
      X := A.X * Z
      t := A.t * tg
      point_eq := hpt
      discrepancy_eq := fun σ => (discrepancy_acts Y x g σ).trans (A.discrepancy_eq σ) }
  refine ⟨A', ?_⟩
  obtain ⟨d, w, hdc, hwc, hst, ham, hcyc, hcls⟩ := hA
  subst hcls
  refine ⟨d, w * wg, hdc, hwc.mul hcg.2.1, hst, ?_, ?_⟩
  · intro σ
    obtain ⟨y, v, hy, hv, hyeq⟩ := ham σ
    obtain ⟨yg, hygc, hygeq⟩ := hyg σ
    obtain ⟨y'', hy''⟩ := E.exists_conj (wideMap P.t A.t) yg
    obtain ⟨Q, hQ⟩ := E.exists_conj (wideMap P.t A.t) (action R.CG σ Xg)
    obtain ⟨vY, hvY⟩ := E.exists_conj (A.residual σ) (action R.CG σ Z)
    have hvYeq : vY = wideMap R.tsc (w σ) * Q * (wideMap R.tsc (w σ))⁻¹ := by
      have h1 := E.comp_conj _ _ _ _ _ (E.galois_conj σ _ _ _ hZ) hvY
      rw [residual_mul_action E A ham σ] at h1
      exact E.unique_conj _ _ _ _ h1 (E.comp_conj _ _ _ _ _ hQ (E.conj_cover _ Q))
    have hZy : Z * y'' = y * Q * wideMap R.tsc (wg σ) := by
      have h3 := E.mul_conj _ _ _ _ _ hZ hy''
      rw [hygeq] at h3
      exact E.unique_conj _ _ _ _ h3
        (E.mul_conj _ _ _ _ _ (E.mul_conj _ _ _ _ _ hy hQ) (E.torus_conj A.t (wg σ)))
    refine ⟨y'', v * vY, ?_, ?_, ?_⟩
    · show P.EnlConj (wideMap P.t (A.t * tg)) (diagonal R.CG (A.U σ)) y''
      rw [map_mul (wideMap P.t)]
      exact E.comp_conj _ _ _ _ _ hygc hy''
    · show P.EnlConj (A.residual σ) (action R.CG σ (A.X * Z)) (v * vY)
      rw [map_mul]
      exact E.mul_conj _ _ _ _ _ hv hvY
    · show A.X * Z * y'' = wideMap R.lift (A.k σ) * (v * vY) * wideMap R.tsc (w σ * wg σ)
      rw [hvYeq, map_mul (wideMap R.tsc), mul_assoc A.X Z y'', hZy]
      calc A.X * (y * Q * wideMap R.tsc (wg σ)) = A.X * y * Q * wideMap R.tsc (wg σ) := by
            group
        _ = _ := by
          rw [hyeq]
          group
  · let v := AdelicGroupPoints.map F _ _ P.v t
    let e : R.tori.adelic.cycles := ⟨(1, 1, extend R.V.toGrp v), by
      refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩
      · intro σ τ υ
        simp
      · intro σ τ
        simp
      · intro σ
        change action R.V.toGrp σ (extend R.V.toGrp v) = _
        rw [action_extend]
        simp
        exact (one_mul (extend R.V.toGrp v)).symm⟩
    let N : R.tori.classes.cycles := ⟨A.triple d w, hcyc⟩ *
      R.tori.projection.cycles (R.fromAmbient.cycles ⟨(1, wg, s), hcg⟩) *
      R.tori.projection.cycles e
    have hprod : N.1 = A'.triple d (w * wg) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext p
        change proj R.Ssc (d p) * proj R.Ssc 1 * proj R.Ssc 1 = proj R.Ssc (d p)
        rw [map_one, mul_one, mul_one]
      · funext σ
        change proj R.Tsc (w σ) * proj R.Tsc (wg σ) * proj R.Tsc 1 =
          proj R.Tsc (w σ * wg σ)
        rw [map_one, mul_one, map_mul]
      · change proj R.V (wideMap P.v A.t) * proj R.V (wideMap R.v s) *
          proj R.V (extend R.V.toGrp v) = proj R.V (wideMap P.v (A.t * tg))
        have hv : extend R.V.toGrp v = wideMap P.v (extend P.T.toGrp t) :=
          (Category.assoc _ t P.v.hom.hom).symm
        unfold tg
        rw [hv, map_mul (wideMap P.v), map_mul (wideMap P.v), ← wideMap_comp, P.v_spec,
          map_mul (proj R.V), map_mul (proj R.V), mul_assoc]
    refine ⟨hprod ▸ N.2, ?_⟩
    change _ = R.tori.classes.classOf ⟨A.triple d w, hcyc⟩ *
      R.tori.classes.classOf (R.tori.projection.cycles (R.fromAmbient.cycles ⟨(1, wg, s), hcg⟩)) *
      R.tori.classes.classOf (R.tori.projection.cycles e)
    rw [← map_mul, ← map_mul]
    exact congrArg R.tori.classes.classOf (Subtype.ext hprod.symm)

/-- A translation differing from the enlarged torus point `t` by an element of the
geometric ambient group shifts every class by `v(t)` up to one ambient class. -/
theorem classOf_translate (H : R.InnerLaws D) (E : P.TranslateLaws) (hD : P.Descent D)
    (hq : D.IsSpecialPoint q) (TC : TransporterClassStatement.{u})
    (g : AdelicGroupPoints F Y.B) (t : Points P.T 𝔸[F])
    (ht : Y.wide (extend Y.B g) * (wideMap P.t (extend P.T.toGrp t))⁻¹ ∈ (wideMap P.j).range) :
    ∃ z : R.AmbientH0, ∀ a, P.classOf D (Y.translate hD g a) =
      R.tori.classEdge (AdelicGroupPoints.map F _ _ P.v t) * R.ambientToClasses z *
        P.classOf D a := by
  obtain ⟨l, hl⟩ := ht
  obtain ⟨X, s, hs⟩ := H.factor l
  have he : Y.wide (extend Y.B g) = wideMap P.ambientCover X *
      wideMap P.t (wideMap P.incl s * extend P.T.toGrp t) := by
    have h := (eq_mul_inv_iff_mul_eq.mp hl).symm
    rw [h, hs, map_mul (wideMap P.j), ← wideMap_comp, ← wideMap_comp R.t, ← P.incl_spec,
      wideMap_comp P.incl, Category.assoc, map_mul (wideMap P.t), mul_assoc]
    rfl
  obtain ⟨w, hw, hshift⟩ := exists_shift_cycle H E he
  refine ⟨R.ambient.classOf ⟨(1, w, s), hw⟩, fun a => ?_⟩
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  obtain ⟨A, hA⟩ := ((hD.2.2 a).2 x hx).2
  obtain ⟨A', hA'⟩ := represents_acts E hA he hw (hshift _ (isInnerLift_U A))
  let b := Y.translate hD g a
  have hbx : Quotient.mk _ (Y.acts x g) = b.val := (Y.translate_val hD g hx).symm
  obtain ⟨B, hB⟩ := ((hD.2.2 b).2 _ hbx).2
  have htr : P.IsTransporter D (P.endpoint D b) (Y.acts x g) :=
    (((hD.2.2 b).2 _ hbx).1 _).mpr rfl
  obtain ⟨-, c, hc⟩ := TC D P _ _ hq htr
  change P.classOf D b = _
  rw [((hc B).1 _).mp hB, ← ((hc A').1 _).mp hA']
  ac_rfl

end Inner

end Enlargement

end Langlands.Stabilization.TwistedElliptic
