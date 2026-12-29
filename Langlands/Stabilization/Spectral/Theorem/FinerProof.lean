import Langlands.Stabilization.Spectral.Theorem.Finer
import Langlands.Stabilization.Spectral.SharpQuotientProof
import Langlands.Stabilization.Spectral.SharpEndoscopicProof
import Langlands.Stabilization.Spectral.AdelicPairTraceProof

/-! # Proof of the finer spectral decomposition -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical RestrictedProduct

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp

universe v w v' w' u t z

namespace PairTransfer

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {A : GlobalAction.{t} D} {M : Type z} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  {T : TraceAction A M} {B : TensorSystem T (places ram)} {R : DiscreteTests K B}
  {V : Finset (FinitePlace F)} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}
  {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}
  (W : PairTransfer R E ν c)

private theorem tensor_action (hr : ram ⊆ V) (j : E.J) (χ : A.C (places V))
    (hj : (W.data j).character.val = χ.val) (y : A.H)
    (hy : ∀ u ∉ places V, y u ∈ A.K u) (f : A.Factors (places V)) :
    W.form j (T.act y (B.tensor (places V) f)) =
      (χ.val y : ℂ)⁻¹ * W.form j (B.tensor (places V) f) := by
  have hr' : places ram ⊆ places V := Finset.disjSum_mono Finset.Subset.rfl hr
  refine A.integral_induction (U := places V) (fun k => ∀ g : A.Factors (places V),
    W.form j (T.act k (B.tensor (places V) g)) =
      (χ.val k : ℂ)⁻¹ * W.form j (B.tensor (places V) g)) ?_ ?_ y hy f
  · intro k hk g
    rw [B.outside hr' g k hk, χ.property.2.2.2 k hk, Units.val_one, inv_one, one_mul]
  · intro u hu a k ih g
    have he := (W.factors j).covariance hr' g ⟨u, hu⟩ a
    change W.form j (T.act (A.single u a) (B.tensor (places V) g)) =
      ((W.data j).character.val (A.single u a) : ℂ)⁻¹ * W.form j (B.tensor (places V) g) at he
    rw [map_mul, Module.End.mul_apply, T.commute (A.single u a), B.equivariant hr' g ⟨u, hu⟩ a,
      ih, ← B.equivariant hr' g ⟨u, hu⟩ a, he, hj, map_mul, Units.val_mul, mul_inv_rev, mul_assoc]

private theorem covariance (hr : ram ⊆ V) (j : E.J) (χ : A.C (places V))
    (hj : (W.data j).character.val = χ.val) (x : Displayed D (places V))
    (f : D.Test) (hf : IsUnitOff K.L V f.val) :
    W.form j (R.classOf (W.move x f)) = (A.evalAt χ x : ℂ)⁻¹ * W.form j (R.classOf f) := by
  have hy : ∀ u ∉ places V, atLevel A x u ∈ A.K u := by
    intro u hu
    change (if h : u ∈ places V then x ⟨u, h⟩ else 1) ∈ A.K u
    rw [dite_eq_right hu]
    exact (A.K u).one_mem
  have hχ : χ.val (atLevel A x) = A.evalAt χ x := by
    rw [A.eval_restrict χ _ hy]
    apply congrArg (A.evalAt χ)
    funext u
    exact dite_eq_left u.property
  let L : M →ₗ[ℂ] ℂ := (W.form j).toLinearMap.comp (T.act (atLevel A x)) -
    (A.evalAt χ x : ℂ)⁻¹ • (W.form j).toLinearMap
  have hc : Continuous L := ((W.form j).continuous.comp (W.continuous x)).sub
    (continuous_const.mul (W.form j).continuous)
  have hsub : Submodule.span ℂ (Set.range (B.tensor (places V))) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change W.form j (T.act (atLevel A x) (B.tensor (places V) g)) -
      (A.evalAt χ x : ℂ)⁻¹ * W.form j (B.tensor (places V) g) = 0
    rw [W.tensor_action hr j χ hj _ hy, hχ, sub_self]
  have closed : IsClosed (LinearMap.ker L : Set M) := isClosed_eq hc continuous_const
  rw [W.action x f hf]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp
    (closure_minimal (SetLike.coe_subset_coe.mpr hsub) closed (W.dense f hf)))

variable [IsAffineHom G.X.hom]

private theorem formula (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D)
    (hE : E.Inputs N) (hp : E.TraceIdentity P) (hr : ram ⊆ V)
    (ξ : A.C (places V)) (f : D.Test) (hf : IsUnitOff K.L V f.val)
    (g : E.Matches V) (hg : E.MatchesTest V f g)
    (ψ : E.J → A.C (places V)) (hψ : ∀ j ∈ E.E V, (W.data j).character.val = (ψ j).val)
    (x : Displayed D (places V)) :
    W.translate P ξ f x = ∑ j ∈ E.E V,
      ((A.evalAt ξ / A.evalAt (ψ j)) x : ℂ) * (E.weight j * stableValue E ν c g j) := by
  obtain ⟨b, hb⟩ := (adelicPairTrace E N hE V hr (W.move x f)).1 (W.unit x f hf)
  unfold translate
  rw [hp V hr _ (.inl (W.unit x f hf)) b hb ν c]
  change _ * (∑ j ∈ E.E V, E.weight j * stableValue E ν c b j) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← W.comparison _ (W.unit x f hf) b hb j hj, W.covariance hr j (ψ j) (hψ j hj) x f hf,
    W.comparison f hf g hg j hj, MonoidHom.div_apply, Units.val_div_eq_div_val, div_eq_mul_inv]
  ring

end PairTransfer

theorem finer : FinerStatement.{v,w,v',w',u,t,z} := by
  intro F _ _ G _ _ _ D K ram I S A M _ _ _ T B R E V ν c W P N hE hp hr hv ξ f hf
  obtain ⟨g, hg⟩ := (adelicPairTrace E N hE V hr f).1 hf
  have hs := (A.class_surjective (places V)).hasRightInverse
  obtain ⟨s, hs⟩ := hs
  have hl (j : E.J) (hj : j ∈ E.E V) : places (ram ∪ E.r j) ⊆ places V :=
    Finset.disjSum_mono Finset.Subset.rfl (Finset.union_subset hr ((E.level V hr j).mp hj))
  let ψ (j : E.J) := if hj : j ∈ E.E V
    then A.raiseLevel (hl j hj) (W.data j).character else ξ
  have hψ (j : E.J) (hj : j ∈ E.E V) : (W.data j).character.val = (ψ j).val := by
    unfold ψ
    rw [dite_eq_left hj]
    rfl
  have he := W.formula P N hE hp hr ξ f hf g hg ψ hψ
  have hclass (x y) (h : A.classOf (places V) x = A.classOf (places V) y) :
      W.translate P ξ f x = W.translate P ξ f y := by
    rw [he, he]
    apply Finset.sum_congr rfl
    intro j _
    rw [A.ratio_class _ _ _ _ h]
  obtain ⟨r, hr'⟩ := (A.coordinates_surjective (places V)).hasRightInverse
  refine ⟨⟨⟨s, hs⟩⟩, ⟨g, hg⟩, hclass, ?_, ⟨⟨r, hr'⟩⟩, ?_⟩
  · intro x hx
    have h1 : W.translate P ξ f 1 = P.value K V ν c f 0 := by
      rw [he, hp V hr f (.inl hf) g hg ν c]
      simp only [map_one, Units.val_one, one_mul]
      rfl
    have h := (hclass x 1 (hx.trans (map_one _).symm)).trans h1
    rw [← h, PairTransfer.translate, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
  have avg : ∀ t b, E.MatchesTest V f b → W.projected P ξ f t = W.selected ξ b := by
    intro s b hb
    let _ := Fintype.ofFinite (A.HV (places V))
    unfold PairTransfer.projected PairTransfer.selected GlobalAction.mean
    simp only [W.formula P N hE hp hr ξ f hf b hb ψ hψ]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul, ← mul_assoc]
    have hm := A.mean_ratio hv ξ (ψ j) s
    unfold GlobalAction.mean at hm
    have same : (ψ j).val = ξ.val ↔ ψ j = ξ :=
      ⟨fun h => Subtype.ext h, fun h => congrArg (fun χ : A.C (places V) => χ.val) h⟩
    rw [hm, hψ j hj, same, ite_mul, one_mul, zero_mul]
  refine ⟨avg, ?_⟩
  intro a b hb
  exact (A.mean_comparison _ hclass a ⟨s, hs⟩).trans (avg ⟨s, hs⟩ b hb)

end Langlands.Stabilization.Spectral.Theorem
