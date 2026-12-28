import Langlands.Stabilization.Spectral.SharpRestriction
import Langlands.Stabilization.Spectral.SharpTwistedProof
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # Transport of the normalized sharp projection and elliptic vanishing -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open GroupScheme Endoscopy.SimultaneousTransfer

universe u w

namespace Sharp

variable {F E : Type u} [Field F] [Field E]
  {G : GroupScheme (Spec (CommRingCat.of F))} {H : GroupScheme (Spec (CommRingCat.of E))}
  {θ : G ≅ G} {τ : H ≅ H} {D D' : Diagram.{u,u,w}}
  {A : LocalAction θ D} {B : LocalAction τ D'}

private theorem root_excludes_torus [IsAffineHom H.X.hom] (p : SplitPinning H)
    (i : p.rootIndex) : ¬ IsTorus H := by
  intro ht
  let _ : IsCommMonObj H.X := ht.isCommMonObj
  let _ : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  obtain ⟨n, σ, hn, hs⟩ := p.isRootDatum.2.2 i
  have hc : (H.innerIso n).hom = 𝟙 H := by
    apply hom_ext_points
    intro U x
    change x ≫ (H.innerIso n).hom.hom.hom = x ≫ 𝟙 H.X
    rw [comp_innerIso_hom, Category.comp_id, mul_inv_cancel_comm]
  have hr : IsNormalizingPoint p.inclusion n (Iso.refl p.torus) := by
    rw [IsNormalizingPoint, hc, Category.comp_id]
    exact (Category.id_comp p.inclusion).symm
  have hσ := IsNormalizingPoint.unique p.inclusion hn hr
  have h := p.rootDatum.reflection_apply_self i
  rw [← hs, hσ, characterAut_apply, Iso.refl_inv, Category.id_comp] at h
  have h' := congrArg (p.rootDatum.toLinearMap.flip (p.rootDatum.coroot i)) h
  rw [map_neg, p.rootDatum.coroot_root_two] at h'
  norm_num at h'

namespace Transport

variable (T : Transport A B)

private theorem same_fiber (a b : Points θ) :
    B.quotientMap (T.sharp a) = B.quotientMap (T.sharp b) ↔ A.quotientMap a = A.quotientMap b := by
  rw [← div_eq_one, ← map_div, ← map_div, ← MonoidHom.mem_ker, B.kernel,
    ← div_eq_one, ← map_div, ← MonoidHom.mem_ker, A.kernel]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := T.points.surjective y
    exact ⟨x, T.sharp.injective ((T.rational_map x).trans hy)⟩
  · rintro ⟨x, hx⟩
    exact ⟨T.points x, (T.rational_map x).symm.trans (congrArg T.sharp hx)⟩

theorem quotient_equiv (s : A.Representatives) :
    ∃ b : A.Q ≃ B.Q, ∀ a, b (A.quotientMap a) = B.quotientMap (T.sharp a) := by
  let m := fun q => B.quotientMap (T.sharp (s.val q))
  have hm (a) : m (A.quotientMap a) = B.quotientMap (T.sharp a) :=
    (T.same_fiber _ _).mpr (s.property _)
  have hi : Function.Injective m := by
    intro q r h
    exact (s.property q).symm.trans (((T.same_fiber _ _).mp h).trans (s.property r))
  have ho : Function.Surjective m := by
    intro q
    obtain ⟨a, rfl⟩ := B.onto q
    obtain ⟨b, rfl⟩ := T.sharp.surjective a
    exact ⟨_, hm b⟩
  exact ⟨Equiv.ofBijective m ⟨hi, ho⟩, hm⟩

theorem unit {K : Subgroup (rationalPoints G)} {K' : Subgroup (rationalPoints H)}
    (hK : ∀ x, x ∈ K ↔ T.points x ∈ K') {f : D.source.Q} (hf : A.IsUnit K f) :
    B.IsUnit K' (T.descend f) := by
  obtain ⟨g, rfl, hg⟩ := hf
  refine ⟨T.push g, (T.classes g).symm, ?_⟩
  funext y
  obtain ⟨x, rfl⟩ := T.points.surjective y
  rw [T.value, hg]
  simp only [Set.indicator, SetLike.mem_coe, hK]

variable [CharZero F] [IsAffine G.X.left]

theorem act (f : D.source.Q) (a : Points θ) :
    T.descend (A.act a f) = B.act (T.sharp a) (T.descend f) := by
  obtain ⟨g, hg⟩ := D.source.kernel.mkQ_surjective f
  change D.source.classOf g = f at hg
  subst f
  obtain ⟨h, hh, hh'⟩ := A.pullback a g
  obtain ⟨k, hk, hk'⟩ := B.pullback (T.sharp a) (T.push g)
  have he : T.push h = k := by
    apply B.faithful
    funext y
    obtain ⟨x, rfl⟩ := T.points.surjective y
    obtain ⟨z, hz, _⟩ := (sharpPoints θ).1 a x
    rw [hk _ _ (T.conjugate _ _ _ hz), T.value, T.value, hh _ _ hz]
  rw [← hh', T.classes, T.classes, he, hk']

theorem project [CharZero E] [IsAffine H.X.left] (P : LocalTransfer B 1)
    (s : A.Representatives) (f : D.source.Q) (t : B.Representatives) :
    T.descend (A.project s (trivialExtension θ) f) =
      B.project t (trivialExtension τ) (T.descend f) := by
  obtain ⟨b, hb⟩ := T.quotient_equiv s
  let r : B.Representatives := ⟨fun q => T.sharp (s.val (b.symm q)), by
    intro q
    rw [← hb, s.property _, b.apply_symm_apply]⟩
  rw [((sharpProjection B P t (T.descend f)).2.2 (trivialExtension τ)).2.1 r]
  simp only [LocalAction.project, trivialExtension, MonoidHom.one_apply, Units.val_one,
    one_smul, map_smul, map_sum, Fintype.card_congr b]
  congr 1
  apply Fintype.sum_equiv b
  intro q
  change T.descend (A.act (s.val q) f) =
    B.act (T.sharp (s.val (b.symm (b q)))) (T.descend f)
  rw [b.symm_apply_apply, T.act]

end Transport

end Sharp

open Sharp

theorem sharpRestriction : SharpRestrictionStatement.{u,w} := by
  intro F E _ _ _ _ _ _ _ _ _ G H _ _ _ _ θ τ D D' A B T K K' hK P S s f
  refine ⟨T.quotient_equiv s, T.act f, T.unit hK, T.project P s f, ?_⟩
  intro C
  obtain ⟨i⟩ := C.roots
  have hn := root_excludes_torus C.pinning i
  refine ⟨hn, ?_⟩
  rintro l ⟨φ, hφ⟩ hf
  let t : B.Representatives := ⟨Function.surjInv B.onto, Function.rightInverse_surjInv B.onto⟩
  rw [hφ, T.project P s f t, (sharpTwisted S t (T.descend f)).2.2.2 hn (T.unit hK hf), map_zero]

end Langlands.Stabilization.Spectral
