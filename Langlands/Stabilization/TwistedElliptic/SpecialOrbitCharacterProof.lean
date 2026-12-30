import Langlands.Stabilization.TwistedElliptic.SpecialOrbitLifts

/-! # Continuity of the relative class along a special orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Enlargement

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {x : WidePoints P.H}
  (Y : P.Inner D)

/-- The defect of the covering coordinate of a small pair is trivial.
Thus both cochains of a representing triple can be kept unchanged. -/
theorem Factorization.represents_acts {A : P.Factorization D x} {c : R.ClassH0}
    (hA : A.Represents c) (g : AdelicGroupPoints F Y.B) (s : AdelicGroupPoints F P.T.toGrp)
    (X : WidePoints R.CG)
    (hg : Y.wide (extend Y.B g) = wideMap P.ambientCover X * wideMap P.t (extend P.T.toGrp s))
    (hX : ∀ σ : Gal F, ∃ y, P.EnlConj (wideMap P.t (extend P.T.toGrp s))
      (diagonal R.CG (A.U σ)) y ∧ X * y = diagonal R.CG (A.U σ) * action R.CG σ X) :
    ∃ B : P.Factorization D (Y.acts x g),
      B.Represents (c * R.tori.classEdge (AdelicGroupPoints.map F _ _ P.v s)) := by
  have E := P.translateLaws
  obtain ⟨Z, hZ⟩ := E.exists_conj (wideMap P.t A.t) X
  have hpt : Y.acts x g = wideMap P.ambientCover (A.X * Z) *
      wideMap P.t (A.t * extend P.T.toGrp s) := by
    conv => lhs; rw [Inner.acts, hg, A.point_eq]
    rw [map_mul, map_mul, E.proj_conj _ _ _ hZ]
    group
  let B : P.Factorization D (Y.acts x g) :=
    { A with
      X := A.X * Z
      t := A.t * extend P.T.toGrp s
      point_eq := hpt
      discrepancy_eq := fun σ => (discrepancy_acts Y x g σ).trans (A.discrepancy_eq σ) }
  obtain ⟨d, w, hdc, hwc, hst, ham, hcyc, hcls⟩ := hA
  subst hcls
  refine ⟨B, d, w, hdc, hwc, hst, ?_, ?_⟩
  · intro σ
    obtain ⟨y, v, hy, hv, hyeq⟩ := ham σ
    obtain ⟨yg, hyg, hygeq⟩ := hX σ
    obtain ⟨y', hy'⟩ := E.exists_conj (wideMap P.t A.t) yg
    obtain ⟨Q, hQ⟩ := E.exists_conj (wideMap P.t A.t) (action R.CG σ X)
    obtain ⟨vZ, hvZ⟩ := E.exists_conj (A.residual σ) (action R.CG σ Z)
    have hvZeq : vZ = wideMap R.tsc (w σ) * Q * (wideMap R.tsc (w σ))⁻¹ := by
      have h := E.comp_conj _ _ _ _ _ (E.galois_conj σ _ _ _ hZ) hvZ
      rw [residual_mul_action E A ham σ] at h
      exact E.unique_conj _ _ _ _ h (E.comp_conj _ _ _ _ _ hQ (E.conj_cover _ Q))
    have hZy : Z * y' = y * Q := by
      have h := E.mul_conj _ _ _ _ _ hZ hy'
      rw [hygeq] at h
      exact E.unique_conj _ _ _ _ h (E.mul_conj _ _ _ _ _ hy hQ)
    refine ⟨y', v * vZ, ?_, ?_, ?_⟩
    · change P.EnlConj (wideMap P.t (A.t * extend P.T.toGrp s)) (diagonal R.CG (A.U σ)) y'
      rw [map_mul]
      exact E.comp_conj _ _ _ _ _ hyg hy'
    · change P.EnlConj (A.residual σ) (action R.CG σ (A.X * Z)) (v * vZ)
      rw [map_mul]
      exact E.mul_conj _ _ _ _ _ hv hvZ
    · change A.X * Z * y' = wideMap R.lift (A.k σ) * (v * vZ) * wideMap R.tsc (w σ)
      rw [hvZeq, mul_assoc A.X Z, hZy, ← mul_assoc A.X y, hyeq]
      group
  · let t := AdelicGroupPoints.map F _ _ P.v s
    let C : R.tori.adelic.cycles := ⟨(1, 1, extend R.V.toGrp t), by
      have ht : ∀ σ, R.tori.adelic.γ σ (extend R.V.toGrp t) = extend R.V.toGrp t :=
        fun σ => action_extend R.V.toGrp σ t
      refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩ <;> simp [ht]⟩
    let N : R.tori.classes.cycles := ⟨A.triple d w, hcyc⟩ * R.tori.projection.cycles C
    have he : wideMap P.v (extend P.T.toGrp s) = extend R.V.toGrp t := by
      rw [wideMap_apply, extend_eq_comp, extend_eq_comp, Category.assoc]
      rfl
    have hprod : N.val = B.triple d w := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext p
        exact mul_one (proj R.Ssc (d p))
      · funext σ
        exact mul_one (proj R.Tsc (w σ))
      · change _ * _ = proj R.V (wideMap P.v (A.t * extend P.T.toGrp s))
        rw [map_mul (wideMap P.v), he, map_mul (proj R.V)]
        rfl
    refine ⟨hprod ▸ N.property, ?_⟩
    change _ = R.tori.classes.classOf ⟨A.triple d w, hcyc⟩ *
      R.tori.classes.classOf (R.tori.projection.cycles C)
    rw [← map_mul]
    exact congrArg R.tori.classes.classOf (Subtype.ext hprod.symm)

/-- The relative class is continuous as a function of the adelic translator. -/
theorem Inner.continuous_orbit_class (hG : IsConnectedReductive G) (hD : P.Descent D)
    (hx : P.Admissible D x) : Continuous fun g : AdelicGroupPoints F Y.B =>
      P.classOf D (Y.orbitSpace hD.1 hx (Y.orbitMap x g)) := by
  have : IsAffineHom Y.B.X.hom := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffineHom P.H.X.hom := P.reductive.isAffineHom
  have : IsAffineHom P.T.toGrp.X.hom := P.maxT.2.1.isAffineHom
  have : IsAffine P.T.toGrp.X.left := isAffine_of_isAffineHom P.T.toGrp.X.hom
  let a (g : AdelicGroupPoints F Y.B) := Y.orbitSpace hD.1 hx (Y.orbitMap x g)
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨A, hA⟩ := ((hD.2.2 (a g)).2 (Y.acts x g) rfl).2
  let v := AdelicGroupPoints.map F _ _ P.v
  have hc : Continuous fun s => P.classOf D (a g) * R.tori.classEdge (v s) :=
    continuous_const.mul (R.tori.continuous_classEdge.comp v.continuous)
  have ht : Tendsto (fun h : AdelicGroupPoints F Y.B => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    have hcont : Continuous fun h : AdelicGroupPoints F Y.B => g⁻¹ * h :=
      continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using (hcont.continuousAt (x := g)).tendsto
  intro V hV
  let W := (fun s => P.classOf D (a g) * R.tori.classEdge (v s)) ⁻¹' V
  have hW : W ∈ 𝓝 1 := hc.continuousAt.preimage_mem_nhds (by
    rw [map_one, map_one, mul_one]
    exact hV)
  have hs := OrbitLift.small P Y hG (isInnerLift_U A) W hW
  change ∀ᶠ h in 𝓝 g, P.classOf D (a h) ∈ V
  filter_upwards [ht.eventually hs] with h hh
  obtain ⟨s, hsW, X, hg, hX⟩ := hh
  obtain ⟨B, hB⟩ := Factorization.represents_acts Y hA (g⁻¹ * h) s X hg hX
  have hq : (Quotient.mk _ (Y.acts (Y.acts x g) (g⁻¹ * h)) :
      LeftQuotient (wideMap P.i).range) = (a h).val := by
    rw [Y.acts_acts, mul_inv_cancel_left]
    rfl
  have htr := (((hD.2.2 (a h)).2 _ hq).1 (P.endpoint D (a h))).mpr rfl
  have hv : P.HasImage D (a h) (P.endpoint D (a h), P.classOf D (a g) * R.tori.classEdge (v s)) :=
    ⟨_, hq, htr, B, hB⟩
  have hu := (hD.2.2 (a h)).1
  have he : P.classOf D (a h) = P.classOf D (a g) * R.tori.classEdge (v s) :=
    congrArg Prod.snd (hu.unique (Classical.epsilon_spec hu.exists) hv)
  rw [he]
  exact hsW

end Enlargement

/-- Character evaluation is continuous on every special orbit in inner coordinates. -/
theorem specialOrbitCharacter : SpecialOrbitCharacterStatement.{u} := by
  intro F _ _ G hG θ L D q M R P _ _ _ hD Y x hx κ
  exact κ.continuous.comp (Y.continuous_orbit_class hG hD hx)

end Langlands.Stabilization.TwistedElliptic
