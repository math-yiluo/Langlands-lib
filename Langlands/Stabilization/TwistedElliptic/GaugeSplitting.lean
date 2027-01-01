import Langlands.Stabilization.TwistedElliptic.GaugeQuotient
import Langlands.Stabilization.TwistedElliptic.RationalGaugeIndependenceProof
import Langlands.GroupScheme.Lie.SmoothDifferential
import Langlands.GroupScheme.CentralIsogeny.CenterTangentQuotient
import Langlands.GroupScheme.Rational.FppfQuotientSmooth

/-! # Parameters for a quotient of gauge levels -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Metric
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.TwistedElliptic.GaugeQuotient
open GroupScheme Global Adelic AdelicGroupPoints TraceDensity
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k h b : ℕ}

def split (E : Type*) [Field E] (k h : ℕ) :
    (Fin (k+h) → E) ≃ₗ[E] (Fin k → E) × (Fin h → E) where
  toFun x := (fun j => x (Fin.castAdd h j), fun j => x (Fin.natAdd k j))
  invFun y := Fin.append y.1 y.2
  left_inv x := by funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  right_inv y := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem split_left {E : Type*} [Field E] (j : Fin k) :
    split E k h (Pi.single (Fin.castAdd h j) 1) = (Pi.single j 1, 0) := by
  ext i <;> simp [split, Pi.single_apply, Fin.castAdd_inj]
  intro he
  have heq := congrArg Fin.val he
  change k + i.val = j.val at heq
  omega

@[simp] theorem split_right {E : Type*} [Field E] (j : Fin h) :
    split E k h (Pi.single (Fin.natAdd k j) 1) = (0, Pi.single j 1) := by
  ext i <;> simp [split, Pi.single_apply, Fin.natAdd_inj]
  intro he
  have heq := congrArg Fin.val he
  change i.val = k + j.val at heq
  omega

section
variable {E : Type*} [NontriviallyNormedField E]

theorem split_ball {x : Fin (k+h) → E} {r : ℝ} (hr : 0 < r) :
    x ∈ ball 0 r ↔ (split E k h x).1 ∈ ball 0 r ∧ (split E k h x).2 ∈ ball 0 r := by
  simp only [mem_ball, dist_pi_lt_iff hr, Pi.zero_apply]
  exact ⟨fun h' => ⟨fun i => h' (Fin.castAdd h i), fun i => h' (Fin.natAdd k i)⟩,
    fun h' i => Fin.addCases h'.1 h'.2 i⟩

variable [ProperSpace E]

theorem ball_pos (E : Type*) [NontriviallyNormedField E] [ProperSpace E] (d : ℕ)
    {r : ℝ} (hr : 0 < r) : 0 < additiveBall E d r := by
  let := borel (Fin d → E)
  let : BorelSpace (Fin d → E) := ⟨rfl⟩
  exact ENNReal.toReal_pos (measure_ball_pos Measure.addHaar 0 hr).ne' measure_ball_lt_top.ne

/-- Relative to unit ball mass, the additive reference volumes multiply. -/
theorem ball_mul (E : Type*) [NontriviallyNormedField E] [ProperSpace E] (k h : ℕ)
    {r : ℝ} (hr : 0 < r) :
    additiveBall E (k+h) r / additiveBall E (k+h) 1 =
      additiveBall E k r / additiveBall E k 1 * (additiveBall E h r / additiveBall E h 1) := by
  let := borel (Fin k → E)
  let : BorelSpace (Fin k → E) := ⟨rfl⟩
  let := borel (Fin h → E)
  let : BorelSpace (Fin h → E) := ⟨rfl⟩
  let := borel (Fin (k+h) → E)
  let : BorelSpace (Fin (k+h) → E) := ⟨rfl⟩
  let ν := (Measure.addHaar : Measure (Fin k → E)).prod
    (Measure.addHaar : Measure (Fin h → E))
  let e := (split E k h).toContinuousLinearEquiv
  let mapped := (Measure.addHaar : Measure (Fin (k+h) → E)).map e
  have : mapped.IsAddHaarMeasure := Measure.isAddHaarMeasure_map Measure.addHaar
    e.toLinearEquiv.toLinearMap.toAddMonoidHom e.continuous e.surjective
    e.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  let a := Measure.addHaarScalarFactor mapped ν
  have aux (t : ℝ) (ht : 0 < t) : additiveBall E (k+h) t =
      (a : ℝ) * (additiveBall E k t * additiveBall E h t) := by
    let D := ball (0 : Fin k → E) t ×ˢ ball (0 : Fin h → E) t
    have he : e ⁻¹' D = ball 0 t := Set.ext fun _ => (split_ball ht).symm
    have hm : (mapped D).toReal = additiveBall E (k+h) t := by
      rw [show mapped = Measure.addHaar.map e from rfl,
        Measure.map_apply e.continuous.measurable (isOpen_ball.prod isOpen_ball).measurableSet, he]
      rfl
    rw [← hm, Measure.isAddLeftInvariant_eq_smul mapped ν, Measure.smul_apply,
      ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul]
    dsimp only [D, ν]
    rw [Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  have ha : (a : ℝ) ≠ 0 := left_ne_zero_of_mul
    ((aux 1 one_pos) ▸ (ball_pos E (k+h) one_pos).ne' : (a : ℝ) *
      (additiveBall E k 1 * additiveBall E h 1) ≠ 0)
  rw [aux r hr, aux 1 one_pos, mul_div_mul_left _ _ ha, div_mul_div_comm]

end

section Basis
variable {F : Type u} [Field F]

private theorem basis_aux {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module F U] [Module F V] [Module F W]
    (i : U →ₗ[F] V) (p : V →ₗ[F] W) (hi : Function.Injective i)
    (he : LinearMap.ker p = LinearMap.range i) (hp : Function.Surjective p)
    (a : Module.Basis (Fin k) F U) (c : Module.Basis (Fin h) F W) :
    ∃ w : Module.Basis (Fin (k+h)) F V,
      (∀ j, w (Fin.castAdd h j) = i (a j)) ∧ (∀ j, p (w (Fin.natAdd k j)) = c j) := by
  obtain ⟨l, hl⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hpl (y) : p (l y) = y := DFunLike.congr_fun hl y
  let f := i.coprod l
  have hf (x : U × W) : p (f x) = x.2 := by
    have hx : i x.1 ∈ LinearMap.ker p := he.symm ▸ (i.mem_range_self x.1)
    rw [show f x = i x.1 + l x.2 from rfl, map_add, LinearMap.mem_ker.mp hx, hpl, zero_add]
  have hb : Function.Bijective f := by
    constructor
    · intro x y hxy
      have e := (hf x).symm.trans ((congrArg p hxy).trans (hf y))
      refine Prod.ext (hi ?_) e
      change i x.1 + l x.2 = i y.1 + l y.2 at hxy
      rw [e] at hxy
      exact add_right_cancel hxy
    · intro y
      have hy : y - l (p y) ∈ LinearMap.ker p := by rw [LinearMap.mem_ker, map_sub, hpl, sub_self]
      rw [he] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨(x,p y), (eq_sub_iff_add_eq.mp hx)⟩
  let L := ((split F k h).trans (a.equivFun.symm.prodCongr c.equivFun.symm)).trans
    (LinearEquiv.ofBijective f hb)
  refine ⟨Module.Basis.ofEquivFun L.symm, ?_, ?_⟩
  · intro j
    rw [Module.Basis.coe_ofEquivFun]
    change i (a.equivFun.symm (split F k h (Pi.single (Fin.castAdd h j) 1)).1) +
      l (c.equivFun.symm (split F k h (Pi.single (Fin.castAdd h j) 1)).2) = _
    simp
  · intro j
    rw [Module.Basis.coe_ofEquivFun]
    change p (f (a.equivFun.symm (split F k h (Pi.single (Fin.natAdd k j) 1)).1,
      c.equivFun.symm (split F k h (Pi.single (Fin.natAdd k j) 1)).2)) = _
    rw [hf]; simp

variable {K B H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom K.X.hom] [IsAffineHom B.X.hom] [IsAffineHom H.X.hom]

/-- Extend a basis of the kernel by lifts of the quotient basis over the ground field. -/
theorem adapted (i : K ⟶ B) (π : B ⟶ H) (hi : IsClosedSubgroup i)
    (hπ : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π)
    (hk : Smooth K.X.hom)
    (a : Module.Basis (Fin k) F (Additive (lieKernel K F)))
    (c : Module.Basis (Fin h) F (Additive (lieKernel H F))) :
    ∃ w : Module.Basis (Fin (k+h)) F (Additive (lieKernel B F)),
      (∀ j, w (Fin.castAdd h j) = Lie.targetMapLinear i F (a j)) ∧
      (∀ j, Lie.targetMapLinear π F (w (Fin.natAdd k j)) = c j) := by
  let : Mono i.hom.hom := hi.mono_overHom
  have hrep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
  let : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  refine basis_aux _ _ (Lie.targetMapLinear_injective i F) ?_
    (Lie.targetMapLinear_surjective_of_smooth π F (hπ.smooth_of_smooth_kernel hrep hk)) a c
  rw [← lie_range_kernelι_eq_ker_targetMapLinear, hπ.2.2.2,
    SubgroupFunctor.lie_eq_range _ _ i hrep]
end Basis
end Langlands.Stabilization.TwistedElliptic.GaugeQuotient
