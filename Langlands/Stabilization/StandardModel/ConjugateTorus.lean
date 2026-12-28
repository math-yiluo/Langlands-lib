import Langlands.Stabilization.StandardModel.WeylDenominator

/-! Transport of based tori between conjugate subgroups, preserving coordinates. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ConjugateTorus

open Endoscopy.Parameter Coefficient SigmaUnionReduction EllipticIndependence
  TangentExp MatrixTangentLie LaurentImage MvPolynomial

variable {n d : ℕ} {G H T U : Subgroup (ComplexGL n)} {a : ComplexGL n}

def chart (h : Carries T U a) (c : TorusChart T) : TorusChart U where
  closed := algebraic h c.closed
  rank := c.rank
  coord := c.coord.trans (transport h)
  regular := by
    intro i j
    choose p hp using c.regular
    let f (ij : Fin n × Fin n) := p ij.1 ij.2
    refine ⟨bind₁ f (Tangent.conjugate a (i,j)),fun z => ?_⟩
    change aeval (coords z) _ = _
    rw [aeval_bind₁]
    have he : (fun k => aeval (coords z) (f k)) = vec (c.coord z).val.val :=
      funext fun k => hp _ _ z
    rw [he]
    exact Tangent.conjugate_eval a (c.coord z).val (i,j)
  inverse_regular := by
    intro i
    obtain ⟨p,hp⟩ := c.inverse_regular i
    obtain ⟨q,hq⟩ := matrixCoords_translate a⁻¹ a p
    exact ⟨q,fun x => (hq x.val).trans (hp ((transport h).symm x))⟩

theorem forward (ha : Algebraic G) (h : Carries G H a)
    {f g : Points d → ComplexGL n} (he : ∀ z, g z = a*f z*a⁻¹) {α : Lattice d}
    (hx : ∃ X : Mat n, X ≠ 0 ∧ Tangent G X ∧
      ∀ z, (f z).val * X = torusCharacter α z • (X * (f z).val)) :
    ∃ X : Mat n, X ≠ 0 ∧ Tangent H X ∧
      ∀ z, (g z).val * X = torusCharacter α z • (X * (g z).val) := by
  obtain ⟨X,hx,ht,hw⟩ := hx
  refine ⟨adj a X,?_,?_,?_⟩
  · intro hz
    have hh := congrArg (adj a⁻¹) hz
    rw [← adj_mul,inv_mul_cancel,adj_one] at hh
    exact hx (hh.trans (by simp [adj]))
  · apply (tangent_iff (algebraic h ha)).mpr
    intro z
    rw [adj_curve]
    exact (h _).mp (curve_mem ha ht z)
  · intro z
    rw [he]
    change adj a (f z).val * adj a X = _ • (adj a X * adj a (f z).val)
    rw [← adj_product,← adj_product,hw]
    simp only [adj,mul_smul_comm,smul_mul_assoc]

theorem root (ha : Algebraic G) (h : Carries G H a) (ht : Carries T U a) (c : TorusChart T)
    (α : Lattice c.rank) : IsRoot H (chart ht c) α ↔ IsRoot G c α := by
  let f (z) := (c.coord z).val
  let g (z : Points c.rank) := ((chart ht c).coord z).val
  have e (z) : g z = a*f z*a⁻¹ := rfl
  have e' (z) : f z = a⁻¹*g z*a⁻¹⁻¹ := by rw [e]; group
  exact and_congr_right fun _ => ⟨forward (algebraic h ha) (inverse_carries h) e',forward ha h e⟩

theorem maximal (P : BasedTorus G) (h : Carries G H a) (ht : Carries P.T U a)
    (V : Subgroup (ComplexGL n)) (hU : U ≤ V) (hV : V ≤ neutral H)
    (c : Nonempty (TorusChart V)) : V = U := by
  let W := V.comap (MulAut.conj a).toMonoidHom
  have hw : Carries W V a := fun _ => Iff.rfl
  have he : W = P.T := P.maximal W (fun x hx => (hw x).mpr (hU ((ht x).mp hx)))
    (fun x hx => (carries_neutral h x).mpr (hV ((hw x).mp hx)))
    ⟨chart (inverse_carries hw) c.some⟩
  ext x
  have hu := inverse_carries ht x
  have hv := inverse_carries hw x
  rw [he] at hv
  exact hv.trans hu.symm

def base (P : BasedTorus G) (ha : Algebraic G) (h : Carries G H a)
    (ht : Carries P.T U a) : BasedTorus H where
  T := U
  chart := chart ht P.chart
  le := by
    intro x hx
    exact (inverse_carries (carries_neutral h) x).mpr (P.le ((inverse_carries ht x).mp hx))
  maximal := maximal P h ht
  positive := P.positive
  chamber := by
    obtain ⟨v,hv,hp⟩ := P.chamber
    refine ⟨v,fun α hα => hv α ((root ha.neutral (carries_neutral h) ht P.chart α).mp hα),?_⟩
    intro α
    exact (hp α).trans (and_congr (root ha.neutral (carries_neutral h) ht P.chart α).symm Iff.rfl)

def image (a : ComplexGL n) (T : Subgroup (ComplexGL n)) :=
  T.comap (MulAut.conj a⁻¹).toMonoidHom

theorem carries (a : ComplexGL n) (T : Subgroup (ComplexGL n)) :
    Carries T (image a T) a := by
  intro y
  change y ∈ T ↔ a⁻¹*(a*y*a⁻¹)*a⁻¹⁻¹ ∈ T
  simp [mul_assoc]

variable {S V : Set (ComplexGL n)}

def fibre (ha : Algebraic G) (h : Carries G H a) (hS : ∀ y, y ∈ S ↔ a*y*a⁻¹ ∈ V)
    (D : WeylFibre G S) : WeylFibre H V where
  base := base D.base ha h (carries a D.base.T)
  W := D.W
  finite := D.finite
  rep w := a * D.rep w * a⁻¹
  mem w := ⟨(hS _).mp (D.mem w).1,
    normalizer_map (carries a D.base.T) (carries a D.base.T) (D.mem w).2⟩
  complete := by
    intro x hx hn
    have ht := inverse_carries (carries a D.base.T)
    have hm : a⁻¹*x*a⁻¹⁻¹ ∈ S := (hS _).mpr (by simpa [mul_assoc])
    obtain ⟨w,hw,hu⟩ := D.complete _ hm (normalizer_map ht ht hn)
    have he (i) : (a*D.rep i*a⁻¹)⁻¹*x ∈ image a D.base.T ↔
        (D.rep i)⁻¹*(a⁻¹*x*a⁻¹⁻¹) ∈ D.base.T := by
      rw [ht]
      simp [mul_assoc]
    exact ⟨w,(he w).mpr hw,fun v hv => hu v ((he v).mp hv)⟩
  action := D.action
  induced := by
    intro w α z z' hw
    apply D.induced w α z z'
    change a*D.rep w*a⁻¹*(a*(D.base.chart.coord z').val*a⁻¹) =
      a*(D.base.chart.coord z).val*a⁻¹*(a*D.rep w*a⁻¹) at hw
    simp [mul_assoc] at hw
    rw [← mul_assoc,← mul_assoc] at hw
    exact mul_right_cancel hw

theorem average (hr : Reductive G) (h : Carries G H a)
    (hU : ComponentUnion G S) (hV : ComponentUnion H V)
    (hS : ∀ y, y ∈ S ↔ a*y*a⁻¹ ∈ V) :
    WeylExchange.average G S = WeylExchange.average H V := by
  obtain ⟨D,D₀,he⟩ := WeylExchange.realize hr hU
  rw [he,WeylExchange.average_eq (reductive h hr) hV (fibre hr.1 h hS D)
    (fibre hr.1 h (carries_neutral h) D₀)]
  rfl

open CommutingPair

theorem section_average (hr : Reductive G) (hx : a ∈ neutral G)
    {s r} (hs : s ∈ G) (hf : IsOfFinOrder s) (hg : r ∈ G) :
    WeylExchange.average (full G s) (sectionAt G s r) =
    WeylExchange.average (full G (a*s*a⁻¹)) (sectionAt G (a*s*a⁻¹) r) := by
  have hc := carries_full (SigmaRecursion.neutral_le_self _ hx) s
  apply average (CommutingPair.reductive hr hs hf) hc (union_section G _ _) (union_section G _ _)
  intro y
  refine and_congr (hc y) ⟨fun h => conj_component hg h hx,fun h => ?_⟩
  simpa [mul_assoc] using conj_component hg h ((neutral G).inv_mem hx)

end Langlands.Stabilization.StandardModel.ConjugateTorus
