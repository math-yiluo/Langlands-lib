import Langlands.Stabilization.TwistedElliptic.CriterionCentral

/-! # Absorbing the stable torus cochain of the Langlands obstruction -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i}

namespace Enlargement

/-- A point of the stable covering torus maps into the enlarged stable torus. -/
theorem exists_stableTorus_image (P : Enlargement M R) (a : WidePoints R.Ssc.toGrp) :
    ∃ t, wideMap P.stableTorus t = wideMap P.stableCover (wideMap R.s a) := by
  let u := wideMap (R.f ≫ R.r ≫ P.incl) a
  have he : wideMap P.t u = wideMap P.stableCover (wideMap R.s a) := by
    rw [← wideMap_comp R.s, P.stableCover_torus]
    simp only [u, wideMap_comp]
  have hu : u ∈ (SubgroupFunctor.range P.s).carrier _ := by
    rw [P.intersection, SubgroupFunctor.mem_comap]
    change wideMap P.t u ∈ (SubgroupFunctor.range P.i).carrier _
    rw [he]
    exact P.stableCover_mem _
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hu
  refine ⟨t, ?_⟩
  rw [stableTorus, wideMap_comp, ← he]
  exact congrArg (wideMap P.t) ht

namespace Factorization

variable {D : TwistedInnerForm θ L} {P : Enlargement M R} {x : WidePoints P.H}
  (A : P.Factorization D x)

/-- Incorporate the stable torus cochain into `k`, compensating by an
inverse torus factor in `s`. This keeps the same transporter and the
same ambient point and cochain lifts. -/
theorem exists_adjustment (a : LocallyConstant (Gal F) (WidePoints R.Ssc.toGrp)) :
    ∃ B : P.Factorization D x,
      B.X = A.X ∧ B.t = A.t ∧ B.U = A.U ∧ B.z = A.z ∧ B.b = A.b ∧
      (∀ σ, B.k σ = A.k σ * wideMap R.s (a σ)) ∧
      ∀ σ, wideMap P.stableTorus (B.s σ) =
        (wideMap P.stableCover (wideMap R.s (a σ)))⁻¹ * wideMap P.stableTorus (A.s σ) := by
  choose f hf using P.exists_stableTorus_image
  let B : P.Factorization D x := { A with
    k := fun σ => A.k σ * wideMap R.s (a σ)
    s := fun σ => (f (a σ))⁻¹ * A.s σ
    k_cont := A.k_cont.mul (a.isLocallyConstant.comp (wideMap R.s))
    s_cont := (a.isLocallyConstant.comp f).inv.mul A.s_cont
    discrepancy_eq := by
      intro σ
      rw [A.discrepancy_eq, map_mul, map_mul, map_inv, hf]
      group }
  refine ⟨B, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun σ => ?_⟩
  change wideMap P.stableTorus ((f (a σ))⁻¹ * A.s σ) = _
  rw [map_mul, map_inv, hf]

section Adjustment

variable {A} {B : P.Factorization D x}
  {a : LocallyConstant (Gal F) (WidePoints R.Ssc.toGrp)}
  (hk : ∀ σ, B.k σ = A.k σ * wideMap R.s (a σ))
  (hs : ∀ σ, wideMap P.stableTorus (B.s σ) =
    (wideMap P.stableCover (wideMap R.s (a σ)))⁻¹ * wideMap P.stableTorus (A.s σ))

include hk hs in
theorem stableEquation_adjust {d d' : Gal F × Gal F → WidePoints R.Ssc.toGrp}
    (hd : A.StableEquation d)
    (he : ∀ σ τ, d (σ,τ) = (action R.Ssc.toGrp σ (a τ) * a σ / a (σ * τ)) * d' (σ,τ)) :
    B.StableEquation d' := by
  intro σ τ
  obtain ⟨y, hy, hky⟩ := hd σ τ
  have hc := P.adjust_stable_conj hy (a σ) (action R.Ssc.toGrp σ (a τ))
  rw [← hs σ, ← action_wideMap, ← map_mul, ← hk τ] at hc
  refine ⟨_, hc, ?_⟩
  have h : action R.Ssc.toGrp σ (a τ) * a σ * d' (σ,τ) = d (σ,τ) * a (σ * τ) := by
    rw [he, mul_right_comm _ (d' (σ,τ)), div_mul_cancel]
  rw [hk, hk, ← hky, mul_assoc (A.k σ * y), ← map_mul, ← h, map_mul, map_mul,
    action_wideMap]
  group

include hs in
theorem residual_adjust (hb : B.b = A.b) (hz : B.z = A.z) (σ : Gal F) :
    B.residual σ =
      (wideMap P.ambientCover (wideMap R.lift (wideMap R.s (a σ))))⁻¹ * A.residual σ := by
  have hc := P.commute_stableCover (A.centerJ σ) (wideMap R.s (a σ))
  unfold residual
  rw [hb, hz, hs, ← mul_assoc, hc.inv_right.eq, mul_assoc, mul_assoc,
    ← mul_assoc (P.constantPoint (A.b σ)), ← wideMap_comp R.lift]
  rfl

include hk hs in
theorem ambientEquation_adjust (hX : B.X = A.X) (ht : B.t = A.t) (hU : B.U = A.U)
    (hz : B.z = A.z) (hb : B.b = A.b)
    {w w' : Gal F → WidePoints R.Tsc.toGrp} (hw : A.AmbientEquation w)
    (he : ∀ σ, w σ = wideMap R.f (a σ) * w' σ) :
    B.AmbientEquation w' := by
  intro σ
  obtain ⟨y, v, hy, hv, heq⟩ := hw σ
  rw [ht, hU, hX, hk, residual_adjust hs hb hz]
  refine ⟨y, _, hy, P.adjust_ambient_conj hv _, ?_⟩
  rw [heq, he, map_mul, ← wideMap_comp R.f, R.f_spec, wideMap_comp R.s, map_mul]
  group

end Adjustment

/-- Relative to a cycle of the original ambient complex, the stable
defect, ambient defect and torus quotient differ from `1`, the ambient
cochain and the ambient torus image respectively by diagonal points. -/
def HasDiagonalDefects (z : R.AmbientH0) : Prop :=
  ∃ (Z : R.ambient.cycles) (d₀ : Gal F × Gal F → Geom R.Ssc.toGrp)
    (w₀ : Gal F → Geom R.Tsc.toGrp) (v₀ : Geom R.V.toGrp),
    R.ambient.classOf Z = z ∧ IsLocallyConstant d₀ ∧ IsLocallyConstant w₀ ∧
    A.StableEquation (fun p => diagonal R.Ssc.toGrp (d₀ p)) ∧
    A.AmbientEquation (fun σ => (show WidePoints R.Tsc.toGrp from Z.val.2.1 σ) *
      diagonal R.Tsc.toGrp (w₀ σ)) ∧
    wideMap P.v A.t = wideMap R.v Z.val.2.2 * diagonal R.V.toGrp v₀

/-- Absorb the boundary into a refactorization at the very same `x`. -/
theorem exists_hasDiagonalDefects {z : R.AmbientH0}
    (h : A.Represents (R.ambientToClasses z)) :
    ∃ B : P.Factorization D x, B.HasDiagonalDefects z ∧
      B.X = A.X ∧ B.t = A.t ∧ B.U = A.U ∧ B.z = A.z ∧ B.b = A.b := by
  obtain ⟨d, w, -, -, hd, hw, Z, a, d₀, w₀, v₀, hZ, hd₀, hw₀, ed, ew, ev⟩ :=
    A.diagonalComparison_of_represents h
  obtain ⟨B, hX, ht, hU, hz, hb, hk, hs⟩ := A.exists_adjustment a
  refine ⟨B, ⟨Z, d₀, w₀, v₀, hZ, hd₀, hw₀, stableEquation_adjust hk hs hd ed,
    ambientEquation_adjust hk hs hX ht hU hz hb hw ?_, ht.symm ▸ ev⟩, hX, ht, hU, hz, hb⟩
  intro σ
  rw [ew, mul_comm _ (wideMap R.f (a σ)), mul_assoc]

theorem represents_of_hasDiagonalDefects {z : R.AmbientH0} (h : A.HasDiagonalDefects z) :
    A.Represents (R.ambientToClasses z) := by
  obtain ⟨Z, d₀, w₀, v₀, hZ, hd₀, hw₀, hd, hw, hv⟩ := h
  apply (A.represents_ambient_iff z).mpr
  refine ⟨_, _, hd₀.comp (diagonal R.Ssc.toGrp),
    Z.property.2.1.mul (hw₀.comp (diagonal R.Tsc.toGrp)), hd, hw,
    Z, 1, d₀, w₀, v₀, hZ, hd₀, hw₀, ?_, ?_, hv⟩
  · intro σ τ
    simp
  · intro σ
    change (show WidePoints R.Tsc.toGrp from Z.val.2.1 σ) * diagonal R.Tsc.toGrp (w₀ σ) =
      (show WidePoints R.Tsc.toGrp from Z.val.2.1 σ) * wideMap R.f 1 * diagonal R.Tsc.toGrp (w₀ σ)
    rw [map_one, mul_one]

end Factorization

/-- The cochain criterion for membership of `1` in the obstruction can
be expressed with no extra stable torus cochain. -/
theorem one_mem_obs_iff_diagonalDefects (P : Enlargement M R) (D : TwistedInnerForm θ L)
    (δ : Lie.AffinePoints G 𝔸[F]) :
    1 ∈ P.obs D δ ↔ ∃ x : WidePoints P.H, P.IsTransporter D δ x ∧
      ∃ (A : P.Factorization D x) (z : R.AmbientH0), A.HasDiagonalDefects z := by
  rw [P.one_mem_obs_iff D δ]
  constructor
  · rintro ⟨x, hx, A, z, hA⟩
    obtain ⟨B, hB, -⟩ := A.exists_hasDiagonalDefects hA
    exact ⟨x, hx, B, z, hB⟩
  · rintro ⟨x, hx, A, z, hA⟩
    exact ⟨x, hx, A, z, A.represents_of_hasDiagonalDefects hA⟩

end Enlargement

end Langlands.Stabilization.TwistedElliptic
