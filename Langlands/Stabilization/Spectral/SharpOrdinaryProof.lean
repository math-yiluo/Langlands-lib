import Langlands.Stabilization.Spectral.SharpOrdinary
import Langlands.Stabilization.Spectral.SharpPointsProof

/-! # Elliptic vanishing by transitivity on spherical principal series -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical CompactlySupported

namespace Langlands.Stabilization.Spectral

open GroupScheme Endoscopy.SimultaneousTransfer TraceFormula.Ordinary
  TwistedElliptic Langlands.Analysis.OperatorIdeals
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

namespace Sharp

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {D : Diagram.{u,u,w}} {K : Subgroup (rationalPoints G)}

theorem LocalAction.IsUnit.spherical {A : LocalAction θ D} {f : D.source.Q}
    (h : A.IsUnit K f) : A.Spherical K f := by
  obtain ⟨g, rfl, hg⟩ := h
  refine ⟨g, rfl, ?_⟩
  intro k hk x
  simp only [hg, Set.indicator, SetLike.mem_coe, mul_mem_cancel_left hk, mul_mem_cancel_right hk,
    and_self]

private theorem conjugates_mul {a : Points (Iso.refl G)} {k k' p p' : rationalPoints G}
    (hk : Conjugates (Iso.refl G) a k k') (hp : Conjugates (Iso.refl G) a p p') :
    Conjugates (Iso.refl G) a (k * p) (k' * p') := by
  intro x hx
  have mul (i j : rationalPoints G) :
      geometricPoint (i * j) = geometricPoint i * geometricPoint j := by
    simp only [TwistedElliptic.geometricPoint, map_mul]
  have hid : G.affinePointsTarget (Iso.refl G).hom _ x = x := by
    change x ≫ 𝟙 _ = x
    rw [Category.comp_id]
  rw [endpoint, mul k p, mul k' p', ← hk x hx, ← hp x hx]
  simp only [endpoint, hid]
  group

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : LocalAction (Iso.refl G) D}

theorem OrdinaryCharacters.fixed [CharZero F] (C : OrdinaryCharacters A)
    {f : D.source.Q} (hf : A.Spherical K f) (a : Points (Iso.refl G))
    (π : UnitaryClass.{u,u} (rationalPoints G)) (ht : C.tr π (A.act a f) ≠ 0) :
    HasFixed K a π := by
  obtain ⟨g, rfl, hg⟩ := hf
  obtain ⟨b, hb, he⟩ := A.pullback a g
  rw [← he, C.trace, UnitaryClass.character] at ht
  obtain ⟨v, hv⟩ : ∃ v, π.model.integrated C.dg (C.test b) v ≠ 0 := by
    by_contra! hall
    apply ht
    have hz : π.model.integrated C.dg (C.test b) = 0 := ContinuousLinearMap.ext hall
    rw [hz, operatorTrace_zero]
  refine ⟨_, hv, ?_⟩
  intro k k' hk hk'
  have hl (x : rationalPoints G) : C.test b (k * x) = C.test b x := by
    obtain ⟨y, hy, _⟩ := (sharpPoints (Iso.refl G)).1 a x
    rw [C.value, C.value, hb _ _ (conjugates_mul hk hy), hb _ _ hy, (hg k' hk' y).1]
  change π.model.actionIsometry k _ = _
  rw [UnitaryModel.integrated_apply, ← (π.model.actionIsometry k).integral_comp_comm]
  refine Eq.trans ?_ (integral_mul_left_eq_self (fun x => C.test b x • π.model.act x v) k)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change π.model.actionIsometry k (C.test b x • π.model.act x v) =
    C.test b (k * x) • π.model.act (k * x) v
  rw [hl, map_smul, UnitaryModel.act_mul]
  rfl

namespace SphericalPacket

variable {C : OrdinaryCharacters A} {row : UnitaryClass.{u,u} (rationalPoints G) →₀ ℂ}
  (P : SphericalPacket C row)

theorem regular_ne_zero (hG : ¬ IsTorus G) : P.r ≠ 0 := by
  intro hr
  apply hG
  apply P.rank
  have hz (x : P.V) : x = 0 := by
    apply P.regular
    rw [hr, ofAdd_zero, map_one]
    rfl
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem same_average (s : A.Representatives) (f : D.source.Q) (χ ψ : AddChar P.R ℂ) :
    C.tr (P.constituent χ) (A.project s (trivialExtension (Iso.refl G)) f) =
      C.tr (P.constituent ψ) (A.project s (trivialExtension (Iso.refl G)) f) := by
  obtain ⟨q, rfl⟩ := P.transitive χ ψ
  simp only [LocalAction.project, trivialExtension, MonoidHom.one_apply, Units.val_one,
    one_smul, map_smul, map_sum, P.translate]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight q).symm _ _ ?_
  intro t
  rw [s.property t, s.property _, ← Equiv.Perm.mul_apply, ← map_mul]
  change _ = C.tr (P.constituent (P.perm (t * q⁻¹ * q) χ)) f
  rw [inv_mul_cancel_right]

include P in
theorem average_zero (hG : ¬ IsTorus G) (s : A.Representatives) (f : D.source.Q) :
    Finsupp.linearCombination ℂ C.tr row (A.project s (trivialExtension (Iso.refl G)) f) = 0 := by
  conv_lhs => arg 1; rw [P.expansion]
  simp only [map_sum, Finsupp.linearCombination_single, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp_rw [fun χ => P.same_average s f χ 0]
  rw [← Finset.sum_mul, AddChar.sum_apply_eq_zero_iff_ne_zero.mpr (P.regular_ne_zero hG),
    zero_mul]

end SphericalPacket

theorem OrdinarySpectrum.vanishes [CharZero F] (B : OrdinarySpectrum A K)
    (s : A.Representatives) (f : D.source.Q) (hG : ¬ IsTorus G) (hf : A.Spherical K f) :
    B.elliptic (A.project s (trivialExtension (Iso.refl G)) f) = 0 := by
  funext i
  change Finsupp.linearCombination ℂ B.tr (B.row i) _ = 0
  by_cases h : ∃ π ∈ (B.row i).support, ∃ a, B.tr π (A.act a f) ≠ 0
  · obtain ⟨π, hπ, a, ha⟩ := h
    obtain ⟨P⟩ := B.principal i π hπ a (B.fixed hf a π ha)
    exact P.average_zero hG s f
  · push Not at h
    rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro π hπ
    simp only [LinearMap.smul_apply, LocalAction.project, map_smul, map_sum, h π hπ,
      smul_zero, Finset.sum_const_zero]

end Sharp

theorem sharpOrdinary : SharpOrdinaryStatement.{u,w} := by
  intro F _ _ _ _ _ G _ _ D A K B s f
  exact ⟨fun hf => B.fixed hf, B.vanishes s f, fun hG hu => B.vanishes s f hG hu.spherical⟩

end Langlands.Stabilization.Spectral
