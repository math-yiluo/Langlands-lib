import Langlands.TraceFormula.Ordinary.OutsideOpposite
import Langlands.Stabilization.Local.WeightedCharacters.QuasiAutomorphic

/-! # Euler blocks on adjoint weight spaces -/

noncomputable section
set_option autoImplicit false
open Filter Classical Polynomial Langlands.LocalFactor
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters
open scoped Topology Matrix.Norms.Operator

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

namespace EulerBlock

/-- The block attached to a finite-dimensional operator in arbitrary coordinates. -/
def ofOperator {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (q k : ℝ) (hq : 1 < q) (hk : k ≠ 0) (u : Module.End ℂ U) : EulerBlock :=
  ⟨q, hq, k, hk, eulerPolynomial u, eulerPolynomial_eval_zero u⟩

theorem factor_cpow (B : EulerBlock) (s : ℂ) (t : ℝ) :
    B.factor s t = (B.poly.eval ((B.q : ℂ) ^ (-(s + Complex.I * B.scale * t))))⁻¹ := by
  rw [factor, denominator, argument_eq,
    ← spectralParameter_eq_cpow B.q (zero_lt_one.trans B.hq)]
  rfl

end EulerBlock

/-- Comparison of the partial product with the nonvanishing product in the
local weighted character construction, with the same omitted places. -/
theorem hasPartialL_iff {ι : Type*} {N : ι → ℕ} {B : ι → EulerBlock}
    (hq : ∀ v, (B v).q = N v) (L : ℂ → ℂ) :
    HasPartialL N (fun v => (B v).poly) L ↔
      MeromorphicOn L Set.univ ∧ HasEulerProduct Set.univ B L := by
  have he (s : ℂ) : Set.univ.mulIndicator (fun v => (B v).factor s 0) =
      fun v => ((B v).poly.eval ((N v : ℂ) ^ (-s)))⁻¹ := by
    funext v
    simp [EulerBlock.factor_cpow, hq]
  constructor
  · rintro ⟨hm, hp⟩
    obtain ⟨a, ha⟩ := hp.exists
    refine ⟨fun z _ => hm z, a, fun s hs => ?_⟩
    rw [he]
    exact ⟨(ha s hs).2.2, (ha s hs).2.1⟩
  · rintro ⟨hm, a, ha⟩
    refine ⟨fun z => hm z trivial, ?_⟩
    filter_upwards [eventually_ge_atTop a] with b hb s hs
    obtain ⟨hp, hn⟩ := ha s (hb.trans_lt hs)
    rw [he] at hp
    refine ⟨fun v hv => hn (hp.unique (hasProd_zero_of_exists_eq_zero ⟨v, ?_⟩)), hn, hp⟩
    simp [hv]

namespace Adjoint
variable {n : ℕ} {W : Type*} [Group W] {R : TwistedMatrixLGroup W}

theorem ad_mul (u v : ComplexGL n) (X : Mat n) :
    matrixAd (u * v) X = matrixAd u (matrixAd v X) := by
  change (u * v).val * (X * ((u * v)⁻¹).val) = u.val * (v.val * (X * (v⁻¹).val) * (u⁻¹).val)
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

theorem ad_one (X : Mat n) : matrixAd (1 : ComplexGL n) X = X := by
  change (1 : ComplexGL n).val * (X * ((1 : ComplexGL n)⁻¹).val) = X
  simp

/-- The whole L-group preserves the weight space. The fixed centre commutes
with the L-group and conjugation transports curves through the identity. -/
theorem stable (A : AdjointTest R) {g : ComplexGL R.n} {w : W} (hg : (g, w) ∈ R.group)
    (X : Mat R.n) (hx : X ∈ A.space) : matrixAd g X ∈ A.space := by
  refine ⟨?_, (Submodule.mem_iInf _).mpr fun z => Module.End.mem_eigenspace_iff.mpr ?_⟩
  · obtain ⟨c, hc, h0, hd⟩ := hx.1
    refine ⟨fun t => g * c t * g⁻¹, fun t =>
      (Subgroup.mem_normalizer_iff.mp (A.normal _ hg) _).mp (hc t), by simp [h0], ?_⟩
    have h := (hd.const_mul g.val).mul_const (g⁻¹).val
    rw [mul_assoc] at h
    exact h
  · have hc : g * z.val = z.val * g := congrArg Prod.fst
      (Subgroup.mem_centralizer_iff.mp z.property.1.2 (g, w) hg)
    have he : matrixAd z.val X = (A.α z : ℂ) • X :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx.2 z)
    rw [← ad_mul, ← hc, ad_mul, he, map_smul]

def action (A : AdjointTest R) (g : ComplexGL R.n) {w : W} (hg : (g, w) ∈ R.group) :
    Module.End ℂ A.space := (matrixAd g).restrict (stable A hg)

def basisChange (A : AdjointTest R) (u : R.dual) : A.space ≃ₗ[ℂ] A.space where
  toLinearMap := action A u.val (w := 1) u.property
  invFun := action A u.val⁻¹ (w := 1) (R.dual.inv_mem u.property)
  left_inv X := by
    apply Subtype.ext
    change matrixAd u.val⁻¹ (matrixAd u.val X.val) = X.val
    rw [← ad_mul, inv_mul_cancel, ad_one]
  right_inv X := by
    apply Subtype.ext
    change matrixAd u.val (matrixAd u.val⁻¹ X.val) = X.val
    rw [← ad_mul, mul_inv_cancel, ad_one]

theorem polynomial_congr (A : AdjointTest R) {w : W} {g h : ComplexGL R.n}
    (hg : (g, w) ∈ R.group) (hh : (h, w) ∈ R.group) (u : R.dual) (hu : u.val * g = h * u.val) :
    eulerPolynomial (action A g hg) = eulerPolynomial (action A h hh) := by
  rw [← eulerPolynomial_conj (basisChange A u)]
  congr 1
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  change matrixAd u.val (matrixAd g (matrixAd u.val⁻¹ X.val)) = matrixAd h X.val
  rw [← ad_mul, hu, ← ad_mul, mul_inv_cancel_right]

variable {F : Type} [Field F] [NumberField F] {V : Finset (Langlands.Global.FinitePlace F)}
  {Fr : Outside V → W}

/-- The place norm and adjoint operator are those in `AdjointTest.HasL`. -/
def block (A : AdjointTest R) (x : FrobeniusFamily Fr R) (k : ℝ) (hk : k ≠ 0)
    (v : Outside V) : EulerBlock :=
  EulerBlock.ofOperator (Ideal.absNorm v.val.asIdeal) k
    (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.val) hk
    (action A _ (x.mem v))

theorem block_congr (A : AdjointTest R) {x y : FrobeniusFamily Fr R}
    (h : x.Conjugate y) (k : ℝ) (hk : k ≠ 0) : block A x k hk = block A y k hk := by
  funext v
  obtain ⟨u, hu, he⟩ := h v
  have hp := polynomial_congr A (x.mem v) (y.mem v) ⟨u, hu⟩ (by
    change u * x.matrix v = y.matrix v * u
    rw [he, inv_mul_cancel_right])
  unfold block EulerBlock.ofOperator
  simp only [hp]

theorem hasL_iff (A : AdjointTest R) (x : FrobeniusFamily Fr R) (k : ℝ) (hk : k ≠ 0) :
    A.HasL x ↔ ∃ L : PartialL, L.scale = k ∧ HasEulerProduct Set.univ (block A x k hk) L.value := by
  have e := hasPartialL_iff (B := block A x k hk)
    (N := fun v : Outside V => Ideal.absNorm v.val.asIdeal) (fun _ => rfl)
  constructor
  · rintro ⟨h, L, hl⟩
    obtain ⟨hm, hp⟩ := (e L).mp hl
    exact ⟨PartialL.ofEulerProduct k hk hm hp, rfl, hp⟩
  · rintro ⟨L, _, hp⟩
    exact ⟨fun v => stable A (x.mem v), L.value, (e _).mpr ⟨L.mero, hp⟩⟩

end Adjoint
end Langlands.TraceFormula.Ordinary.OutsideRatios
