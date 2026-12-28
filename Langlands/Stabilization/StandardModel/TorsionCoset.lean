import Langlands.Stabilization.StandardModel.TorusTransport

/-! Density of conjugates of a torsion translate of a centralizer torus. -/
noncomputable section
open scoped Classical Matrix.Norms.Operator
namespace Langlands.Stabilization.StandardModel.TorsionCoset

open Endoscopy.Parameter Coefficient TangentExp MvPolynomial ConjugateDensity
  CentralQuotientReduction SigmaRecursion LaurentImage WeylCoordinates InfiniteCenter

variable {n : ℕ} {G T : Subgroup (ComplexGL n)} {s t : ComplexGL n} {k : ℕ}

private theorem translate_derivative {q r : Pol n} (x : ComplexGL n) (V : Mat n)
    (hr : ∀ M, eval (vec M) r = eval (vec (s⁻¹.val*M)) q) :
    first (vec x.val) (vec (x.val*V)) q =
      first (vec (s*x).val) (vec ((s*x).val*V)) r := by
  have he : (fun z => eval (vec ((s*x).val * (curve V z).val)) r) =
      (fun z => eval (vec (x.val * (curve V z).val)) q) := by
    funext z
    rw [hr,← mul_assoc,Units.val_mul,← mul_assoc,Units.inv_mul,one_mul]
  have d := eval_deriv r (f := fun z => vec ((s*x).val * (curve V z).val))
    (entry ((curve_deriv V).const_mul (s*x).val))
  have e := eval_deriv q (f := fun z => vec (x.val * (curve V z).val))
    (entry ((curve_deriv V).const_mul x.val))
  rw [he] at d
  simp only [curve_zero,Units.val_one,mul_one] at d e
  exact e.unique d

theorem shifted (ha : Algebraic G) (hc : neutral G = G)
    {S : Set (ComplexGL n)} (hs' : s ∈ S) (h : ∀ V, Tangent G V → Stable S V)
    {p : Pol n} (hp : ∀ g ∈ S, eval (vec g.val) p = 0) :
    ∀ g ∈ G, eval (vec (s*g).val) p = 0 := by
  let U := {x | s*x ∈ S}
  have hu (V) (hv : Tangent G V) : Stable U V := by
    intro q hq x hx
    obtain ⟨r,hr⟩ := TangentExp.translate s⁻¹.val q
    have hz : ∀ y ∈ S, eval (vec y.val) r = 0 := by
      intro y hy
      rw [hr]
      exact hq (s⁻¹*y) (by change s*(s⁻¹*y) ∈ S; rwa [mul_inv_cancel_left])
    exact (translate_derivative (s := s) x V hr).trans (h V hv r hz (s*x) hx)
  obtain ⟨q,hq⟩ := TangentExp.translate s.val p
  have he : ∀ x ∈ U, eval (vec x.val) q = 0 := fun x hx => (hq x.val).trans (hp (s*x) hx)
  intro g hg
  exact (hq g.val).symm.trans
    (GenericExponential.polynomial (S := U) ha hc (by simpa [U] using hs') hu he _ hg)

theorem power_weights (c : TorusChart T) (hk : 0 < k) :
    ∃ S : Finset (Lattice c.rank), ∀ z, TorusFamily.Separates S z →
      Subgroup.centralizer {(c.coord z).val ^ k} = Subgroup.centralizer (T : Set _) := by
  obtain ⟨S,hS⟩ := TorusCentralizer.regular_weights c
  let w (a : Lattice c.rank) := fun i => (k : ℤ) * a i
  have hw : Function.Injective w := by
    intro a b hab
    exact funext fun i => mul_left_cancel₀ (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne')
      (congrFun hab i)
  have he (a) (z : Points c.rank) : torusCharacter (w a) z = torusCharacter a (z^k) := by
    simp only [torusCharacter,w,zpow_mul,zpow_natCast,Pi.pow_apply]
  refine ⟨S.image w,fun z hsep => ?_⟩
  rw [← Subgroup.coe_pow,← map_pow]
  apply hS
  intro a ha b hb h'
  exact hw (hsep (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
    ((he a z).trans (h'.trans (he b z).symm)))

theorem power_test (c : TorusChart T) (hk : 0 < k)
    {f : Points c.rank → ℂ} (hf : f ∈ functions c.rank)
    (h : ∀ z, IsOfFinOrder (c.coord z).val →
      Subgroup.centralizer {(c.coord z).val ^ k} = Subgroup.centralizer (T : Set _) →
      f z = 0) : ∀ z, f z = 0 := by
  obtain ⟨S,hS⟩ := power_weights c hk
  apply RegularTorsion.avoiding S.offDiag (fun _ hu => (Finset.mem_offDiag.mp hu).2.2) hf
  intro z hz hsep
  apply h z ((T.subtype.comp c.coord.toMonoidHom).isOfFinOrder hz) (hS z ?_)
  intro a ha b hb he
  exact by_contra fun hn => hsep (a,b) (Finset.mem_offDiag.mpr ⟨ha,hb,hn⟩) he

def coset (s : ComplexGL n) (T : Subgroup (ComplexGL n)) : Set (ComplexGL n) :=
  {x | ∃ t ∈ T, s*t = x}

theorem central (hp : s^k = 1) (ht : t ∈ T) (hl : T ≤ neutral (cent G s))
    (hm : neutral (neutral (cent G s) ⊓ Subgroup.centralizer (T : Set _)) ≤ T)
    (hr : Subgroup.centralizer {t^k} = Subgroup.centralizer (T : Set _)) :
    neutral (cent G (s*t)) ≤ T := by
  have hst : Commute s t :=
    (Subgroup.mem_centralizer_singleton_iff.mp (neutral_le_self _ (hl ht)).2).symm
  have e : (s*t)^k = t^k := by rw [hst.mul_pow,hp,one_mul]
  have hT : cent G (s*t) ≤ Subgroup.centralizer (T : Set _) := by
    intro y hy
    have h : Commute y (s*t) := Subgroup.mem_centralizer_singleton_iff.mp hy.2
    rw [← hr,← e]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h.pow_right k)
  have hs : cent G (s*t) ≤ cent G s := by
    intro y hy
    have h := Subgroup.mem_centralizer_singleton_iff.mp hy.2
    have h' := Subgroup.mem_centralizer_iff.mp (hT hy) t ht
    refine ⟨hy.1,Subgroup.mem_centralizer_singleton_iff.mpr (mul_right_cancel (b := t) ?_)⟩
    rw [mul_assoc,h,mul_assoc,h',mul_assoc]
  rw [← neutral_idem (cent G (s*t))]
  exact (neutral_mono (le_inf (neutral_mono hs) ((neutral_le_self _).trans hT))).trans hm

theorem dense_translate (ha : Algebraic G) (hc : neutral G = G)
    (hs : s ∈ Subgroup.normalizer (G : Set _))
    (hk : 0 < k) (hp : s^k = 1) (c : TorusChart T) (hl : T ≤ neutral (cent G s))
    (hm : neutral (neutral (cent G s) ⊓ Subgroup.centralizer (T : Set _)) ≤ T)
    {p : Pol n} (h : ∀ g ∈ saturation G (coset s T), eval (vec g.val) p = 0) :
    ∀ g ∈ G, eval (vec (s*g).val) p = 0 := by
  refine shifted (s := s) (S := saturation G (coset s T)) ha hc
    ⟨1,G.one_mem,s,⟨1,T.one_mem,mul_one _⟩,by simp⟩ ?_ h
  rintro V hv q hq _ ⟨a,ha',_,⟨t,ht,rfl⟩,rfl⟩
  obtain ⟨r,hr⟩ := differential V q
  rw [← hr]
  have hr' : (fun z => eval (vec (a*(s*(c.coord z).val)*a⁻¹).val) r) ∈ functions c.rank := by
    obtain ⟨u,hu⟩ := matrixCoords_translate (a*s) a⁻¹ (rename (Prod.mk true) r)
    have e (z) : eval (matrixCoords (c.coord z).val) u =
        eval (vec (a*(s*(c.coord z).val)*a⁻¹).val) r := by
      rw [hu,eval_rename, mul_assoc a s]
      rfl
    rw [← funext e]
    exact eval_mem u _ (entries c)
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨t,ht⟩
  suffices h0 : ∀ w, eval (vec (a*(s*(c.coord w).val)*a⁻¹).val) r = 0 by
    simpa only [hz] using h0 z
  apply power_test c hk hr'
  intro w hf he
  have ht' := (c.coord w).property
  have hb := neutral_le_self _ (hl ht')
  have hst : Commute s (c.coord w).val := (Subgroup.mem_centralizer_singleton_iff.mp hb.2).symm
  rw [hr]
  refine finite_order ha hc (Subgroup.mul_mem _ hs (Subgroup.le_normalizer
    (neutral_le_self _ hb.1))) ha'
    (show s*(c.coord w).val ∈ coset s T from ⟨_,ht',rfl⟩)
    (hst.isOfFinOrder_mul (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,hp⟩) hf) ?_ hq hv
  intro y hy
  exact ⟨_,T.mul_mem ht' (central hp ht' hl hm he hy),(mul_assoc _ _ _).symm⟩

theorem dense (ha : Algebraic G) (hc : neutral G = G) (hs : s ∈ G)
    (hk : 0 < k) (hp : s^k = 1) (c : TorusChart T) (hl : T ≤ neutral (cent G s))
    (hm : neutral (neutral (cent G s) ⊓ Subgroup.centralizer (T : Set _)) ≤ T)
    {p : Pol n} (h : ∀ g ∈ saturation G (coset s T), eval (vec g.val) p = 0) :
    ∀ g ∈ G, eval (vec g.val) p = 0 := by
  intro g hg
  simpa only [mul_inv_cancel_left] using dense_translate ha hc (Subgroup.le_normalizer hs)
    hk hp c hl hm h _ (G.mul_mem (G.inv_mem hs) hg)

end Langlands.Stabilization.StandardModel.TorsionCoset
