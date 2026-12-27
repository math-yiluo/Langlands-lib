import Langlands.Stabilization.TwistedElliptic.PeriodFixed
import Langlands.Stabilization.TwistedElliptic.PairTateAligned
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Periods in the ambient matrix torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic Elliptic.GaloisTransfer
  TorusClass PeriodSpace Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

/-- A period of the twist annihilates the cokernel on integral cocharacters. -/
theorem multiple_mem_v (n : ℕ) (hn : T.twistX ^ n = 1) (x : Adelic.X T.R.V) :
    n • x ∈ LinearMap.range (cocharacterMap T.R.v).toLinearMap := by
  let q := (LinearMap.range (cocharacterMap T.R.v).toLinearMap).mkQ
  have h (k : ℕ) : ∃ y, cocharacterMap T.image y =
      (T.twistX ^ k) (cocharacterMap T.image x) ∧ q y = q x := by
    induction k with
    | zero => exact ⟨x, by rw [pow_zero]; rfl, rfl⟩
    | succ k ih =>
      obtain ⟨y, hy, hq⟩ := ih
      refine ⟨y - cocharacterMap T.R.v (cocharacterMap T.image y), ?_, ?_⟩
      · rw [map_sub, T.image_v, sub_sub_cancel, hy, pow_succ', LinearEquiv.mul_apply]
      · have h0 : q (cocharacterMap T.R.v (cocharacterMap T.image y)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
        rw [map_sub, hq, h0, sub_zero]
  choose y hy hq using h
  have hs : ∑ k ∈ Finset.range n, y k = 0 := by
    apply T.cocharacterMap_image_injective
    rw [map_sum, map_zero]
    simp only [hy]
    exact T.image_twist_sum_zero n hn x
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change q (n • x) = 0
  have he := congrArg q hs
  rw [map_sum, map_zero] at he
  rw [map_nsmul]
  simpa only [hq, Finset.sum_const, Finset.card_range] using he

theorem log_pull_injective (ht : IsOfFinOrder T.twistX) :
    Function.Injective (LinearMap.lcomp ℤ ℂ (cocharacterMap T.R.v).toLinearMap) := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  apply (injective_iff_map_eq_zero _).mpr
  intro l hl
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := T.multiple_mem_v n hp x
  have hz : (n : ℤ) • l x = 0 := by
    rw [natCast_zsmul, ← map_nsmul, ← hy]
    exact LinearMap.congr_fun hl y
  exact (smul_eq_zero_iff_right (Int.ofNat_ne_zero.mpr hn.ne')).mp hz

/-- Partial logarithm classes for the torus and its quotient. -/
abbrev Periods := Space (cocharacterMap T.R.v).toLinearMap

theorem freeV [NumberField F] : Module.Free ℤ (Adelic.X T.R.V) :=
  (isSplitTorus_baseChange_of_isSepClosure (E := AlgebraicClosure F)
    T.R.V T.R.torusV).free_finite_cocharacterLattice.1

end EndoscopicTorus

namespace MatrixPairing

variable [NumberField F] {T : EndoscopicTorus L} {H : GroupScheme (Spec (CommRingCat.of F))}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b} (P : MatrixPairing T H U)

/-- The exponential to the ambient matrix group. -/
def matrixExp : T.Periods →+ Additive (ComplexGL B.n) where
  toFun e := Additive.ofMul (P.ambient.model.embed T.choice
    (exp (cocharacterMap T.R.v).toLinearMap e).toAddMonoidHom.toMultiplicativeLeft)
  map_zero' := by
    rw [map_zero]
    exact congrArg Additive.ofMul (map_one (P.ambient.model.embed T.choice))
  map_add' x y := by
    rw [map_add]
    exact congrArg Additive.ofMul (map_mul (P.ambient.model.embed T.choice)
      (exp _ x).toAddMonoidHom.toMultiplicativeLeft (exp _ y).toAddMonoidHom.toMultiplicativeLeft)

omit [NumberField F] in
theorem matrixExp_eq_zero (e : T.Periods) :
    P.matrixExp e = 0 ↔ exp (cocharacterMap T.R.v).toLinearMap e = 0 := by
  constructor
  · intro he
    have hz := (P.ambient.model.isDual T.choice).1
      ((congrArg Additive.toMul he).trans (map_one (P.ambient.model.embed T.choice)).symm)
    exact LinearMap.ext fun x => congrArg Additive.ofMul (DFunLike.congr_fun hz (ofAdd x))
  · intro he
    change Additive.ofMul (P.ambient.model.embed T.choice
      (exp (cocharacterMap T.R.v).toLinearMap e).toAddMonoidHom.toMultiplicativeLeft) = 0
    rw [he]
    exact congrArg Additive.ofMul (map_one (P.ambient.model.embed T.choice))

theorem matrixExp_eq_of_eval (e : T.Periods) (t : center B.toMatrixLGroup)
    (h : ∀ x, (exp (cocharacterMap T.R.v).toLinearMap e x).toMul =
      P.ambientCentre.eval t (ofAdd (T.ambientPresentation.proj x))) :
    (P.matrixExp e).toMul = t.val := by
  have ht : (exp (cocharacterMap T.R.v).toLinearMap e).toAddMonoidHom.toMultiplicativeLeft =
      liftChar T.choice (P.ambientCentre.eval t) := MonoidHom.ext fun x => h x.toAdd
  exact (congrArg (P.ambient.model.embed T.choice) ht).trans
    (P.ambient.embed_eval L.quasiSplit.isConnectedReductive T.choice t)

/-- A logarithm class exponentiates to the centre exactly when its exponential
vanishes on cocharacters from the simply connected cover. -/
theorem matrixExp_central (e : T.Periods) :
    (P.matrixExp e).toMul ∈ center B.toMatrixLGroup ↔
      (exp (cocharacterMap T.R.v).toLinearMap e).comp (cocharacterMap T.R.r).toLinearMap = 0 := by
  let z := exp (cocharacterMap T.R.v).toLinearMap e
  let a := T.ambientPresentation
  constructor
  · intro he
    let t : center B.toMatrixLGroup := ⟨_, he⟩
    have hz : liftChar T.choice (P.ambientCentre.eval t) = z.toAddMonoidHom.toMultiplicativeLeft :=
      (P.ambient.model.isDual T.choice).1
        (P.ambient.embed_eval L.quasiSplit.isConnectedReductive T.choice t)
    apply LinearMap.ext
    intro y
    have hy := DFunLike.congr_fun hz (ofAdd (cocharacterMap T.R.r y))
    change P.ambientCentre.eval t (ofAdd (T.choice.projection (AlgebraicClosure F)
      (cocharacterMap T.R.r y))) = _ at hy
    rw [(T.projection_eq_zero_iff _).mpr ⟨y, rfl⟩] at hy
    have h0 : P.ambientCentre.eval t (ofAdd 0) = 1 := map_one _
    rw [h0] at hy
    exact congrArg Additive.ofMul hy.symm
  · intro he
    have hk : a.proj.toLinearMap.ker ≤ z.ker := by
      intro x hx
      obtain ⟨y, rfl⟩ := (a.exact_iff x).mp hx
      exact LinearMap.congr_fun he y
    let w := a.proj.toLinearMap.liftOfSurjective a.onto ⟨z, hk⟩
    let χ := w.toAddMonoidHom.toMultiplicativeLeft
    let t := P.ambientCentre.eval.symm χ
    have ht : liftChar T.choice (P.ambientCentre.eval t) = z.toAddMonoidHom.toMultiplicativeLeft := by
      rw [show P.ambientCentre.eval t = χ from P.ambientCentre.eval.apply_symm_apply χ]
      exact MonoidHom.ext fun x => congrArg Additive.toMul
        (show w (a.proj x.toAdd) = z x.toAdd from LinearMap.equivOfSurjective_apply _ _)
    have heq : (P.matrixExp e).toMul = t.val :=
      (congrArg (P.ambient.model.embed T.choice) ht.symm).trans
        (P.ambient.embed_eval L.quasiSplit.isConnectedReductive T.choice t)
    rw [heq]
    exact t.property

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
