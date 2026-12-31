import Langlands.Stabilization.TwistedElliptic.ToralEvaluation
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof

/-! # Specialization of the inner action and its central error -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter NumberField
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.Neutralization

open Global GroupScheme Elliptic.AdelicLocalization Adelic
open Approximation (Level res lc onto)
open scoped Approximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]

open TransporterConcrete

/-- The toral data governing the inner action and its factor set. -/
structure ToralData (C H : GroupScheme (Spec (CommRingCat.of F)))
    (T : CommGroupScheme (Spec (CommRingCat.of F))) where
  j : T.toGrp ⟶ C
  π : C ⟶ H
  I : SubgroupFunctor H
  image : ∀ (W : Over (Spec (CommRingCat.of F))) (x : W ⟶ C.X), x ≫ π.hom.hom ∈ I.carrier W
  ker : KernelCentral π I.centralizer
  s : Gal F → WidePoints H
  z : Gal F × Gal F → WidePoints T.toGrp
  slc : IsLocallyConstant s
  zlc : IsLocallyConstant z
  toral : ∀ σ, ∃ (c : Cover F) (t : c.U ⟶ T.toGrp.X),
    (c.p ≫ s σ) * ((t ≫ j.hom.hom) ≫ π.hom.hom)⁻¹ ∈ I.centralizer.carrier c.U
  coc : ∀ σ τ υ, Adelic.action T.toGrp σ (z (τ, υ)) * z (σ, τ * υ) = z (σ * τ, υ) * z (σ, τ)
  compat : ∀ σ τ, ∃ m ∈ I.centralizer.carrier (base F),
    wideMap π (wideMap j (z (σ, τ))) * s (σ * τ) = m * (s σ * Adelic.action H σ (s τ))

namespace ToralData

variable {C H : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (A : ToralData C H T) (p : Pl F)

abbrev test := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (Ω F p)))

def pull (g : Gal F) : test p ⟶ base F :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (place p g)).op

private theorem pull_cover (c : Cover F) (g : Gal F) : ∃ q : test p ⟶ c.U, q ≫ c.p = pull p g := by
  have := c.surjective
  have := c.presentation
  obtain ⟨w, hw⟩ := exists_lift_of_surjective (K := Ω F p) c.p.left (pull p g).left
  exact ⟨Over.homMk w (by rw [← Over.w c.p, reassoc_of% hw, Over.w]), Over.OverMorphism.ext hw⟩

def Lifts (x : At p H) (a : At p C) : Prop :=
  x * (atMap p A.π a)⁻¹ ∈ A.I.centralizer.carrier (test p)

def select (x : At p H) : At p T.toGrp := by
  classical
  exact if h : ∃ t, A.Lifts p x (atMap p A.j t) then h.choose else 1

def t (g h : Gal F) := A.select p (ev p H g (A.s h))

def u (g h : Gal F) := atMap p A.j (A.t p g h)

def B (g h : Gal F) := MulAut.conj (A.u p g h)

def V (g h l : Gal F) := atMap p A.j (ev p T.toGrp g (A.z (h,l)))

theorem lifts (g h : Gal F) : A.Lifts p (ev p H g (A.s h)) (A.u p g h) := by
  obtain ⟨c,t,ht⟩ := A.toral h
  obtain ⟨q,hq⟩ := pull_cover p c g
  have h : ∃ a, A.Lifts p (ev p H g (A.s h)) (atMap p A.j a) := by
    refine ⟨q ≫ t, ?_⟩
    have he := toral_pull (π := A.π) (Z := A.I.centralizer) ht q _ hq
    rw [← Category.assoc q t] at he
    exact he
  unfold u ToralData.t select
  rw [dite_eq_left h]
  exact h.choose_spec

theorem lift_act (σ : Γ F p) (g h : Gal F) :
    A.Lifts p (ev p H (down F p σ * g) (A.s h)) (σ • A.u p g h) := by
  rw [← ev_act]
  exact lift_pull (π := A.π) (Z := A.I.centralizer) (A.lifts p g h)
    ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (σ.restrictScalars F).toAlgHom).op)

theorem exists_lifted (h : Gal F) (x : WidePoints C) :
    ∃ y, LiftedConjugation A.π A.I.centralizer (A.s h) x y := by
  obtain ⟨c,t,ht⟩ := A.toral h
  exact lifted_exists _ _ A.ker c (t ≫ A.j.hom.hom) ht x

theorem ev_lifted (g h : Gal F) {x y : WidePoints C}
    (hy : LiftedConjugation A.π A.I.centralizer (A.s h) x y) :
    ev p C g y = A.B p g h (ev p C g x) := by
  obtain ⟨c,k,hk⟩ := (lifted_iff _ _).mp hy
  obtain ⟨q,hq⟩ := pull_cover p c g
  obtain ⟨hl,he⟩ := witness_pull hk q _ hq
  exact he.trans (lift_conj A.ker hl (A.lifts p g h) _)

theorem B_act (σ : Γ F p) (g : Gal F) (x : At p C) :
    A.B p (down F p σ) g (σ • x) = σ • A.B p 1 g x := by
  have h := A.lift_act p σ 1 g
  rw [mul_one] at h
  simp only [B, MulAut.conj_apply, smul_mul', smul_inv']
  exact lift_conj A.ker (A.lifts p _ _) h _

theorem B_torus (g h : Gal F) (x : At p T.toGrp) :
    A.B p g h (atMap p A.j x) = atMap p A.j x := toral_conj A.j _ _

theorem V_act (σ : Γ F p) (g h : Gal F) :
    A.V p (down F p σ) g h = σ • A.V p 1 g h := by
  unfold V
  rw [atMap_act, ev_act, mul_one]

theorem V_coc (g h l : Gal F) :
    A.B p 1 g (A.V p g h l) * A.V p 1 g (h*l) = A.V p 1 g h * A.V p 1 (g*h) l := by
  have e := congrArg (ev p T.toGrp 1) (A.coc g h l)
  rw [map_mul, map_mul, ev_action, one_mul, mul_comm (ev p T.toGrp 1 _)] at e
  unfold V
  rw [B_torus, ← map_mul, ← map_mul, e]

private theorem prod_mem {M : Type*} [Group M] (Z : Subgroup M) {m a b c d x y z : M}
    (hm : m ∈ Z) (ha : a * x⁻¹ ∈ Z) (hb : b * y⁻¹ ∈ Z) (hc : c * z⁻¹ ∈ Z)
    (hx : Commute (b * y⁻¹) x) (hd : Commute (c * z⁻¹) d) (h : d * c = m * (a*b)) :
    x*y*(d*z)⁻¹ ∈ Z := by
  have he : (m * (a * x⁻¹ * (b * y⁻¹))) * (x*y*(d*z)⁻¹) = c * z⁻¹ := by
    calc
      _ = m * ((a*x⁻¹) * ((b*y⁻¹) * x) * y) * (d*z)⁻¹ := by group
      _ = m * (a*b) * (d*z)⁻¹ := by rw [hx.eq]; group
      _ = d * (c*z⁻¹) * d⁻¹ := by rw [← h]; group
      _ = _ := by rw [← hd.eq, mul_inv_cancel_right]
  exact (Z.mul_mem_cancel_left (Z.mul_mem hm (Z.mul_mem ha hb))).mp (he.symm ▸ hc)

theorem central (g h : Gal F) {y : At p C} (hy : A.Lifts p (ev p H g (A.s h)) y) :
    A.u p 1 g * y * (A.V p 1 g h * A.u p 1 (g*h))⁻¹ ∈ (center C).carrier _ := by
  obtain ⟨m,hm,he⟩ := A.compat g h
  have hspec := congrArg (ev p H 1) he
  rw [map_mul, map_mul, map_mul, ev_action, one_mul, ev_map, ev_map] at hspec
  have comm {a : At p H} (ha : a ∈ A.I.centralizer.carrier (test p)) (b : At p C) :
      Commute a (atMap p A.π b) := by
    have hcomm := ha _ (𝟙 _) _ (A.image _ b)
    rw [Category.id_comp] at hcomm
    exact hcomm
  apply A.ker (test p)
  change atMap p A.π (A.u p 1 g * y * (A.V p 1 g h * A.u p 1 (g*h))⁻¹) ∈
    A.I.centralizer.carrier (test p)
  rw [map_mul, map_mul, map_inv, map_mul]
  have hm' : ev p H 1 m ∈ A.I.centralizer.carrier (test p) :=
    A.I.centralizer.comp_mem (pull p 1) hm
  exact prod_mem (M := At p H) (A.I.centralizer.carrier (test p))
    (a := ev p H 1 (A.s g)) (b := ev p H g (A.s h)) (c := ev p H 1 (A.s (g*h)))
    (d := atMap p A.π (A.V p 1 g h)) (x := atMap p A.π (A.u p 1 g))
    (y := atMap p A.π y) (z := atMap p A.π (A.u p 1 (g*h))) hm'
    (A.lifts p 1 g) hy (A.lifts p 1 (g*h)) (comm hy _) (comm (A.lifts p 1 (g*h)) _) hspec

theorem B_comp (g h : Gal F) (x : At p C) :
    A.B p 1 g (A.B p g h x) * A.V p 1 g h = A.V p 1 g h * A.B p 1 (g*h) x := by
  have he := (center_commute (A.central p g h (A.lifts p g h))
    ((A.V p 1 g h * A.u p 1 (g*h)) * x * (A.V p 1 g h * A.u p 1 (g*h))⁻¹)).eq
  simp only [B, MulAut.conj_apply]
  calc
    _ = (A.u p 1 g * A.u p g h * (A.V p 1 g h * A.u p 1 (g*h))⁻¹) *
          ((A.V p 1 g h * A.u p 1 (g*h)) * x * (A.V p 1 g h * A.u p 1 (g*h))⁻¹) *
          (A.V p 1 g h * A.u p 1 (g*h)) * (A.u p 1 g * A.u p g h)⁻¹ * A.V p 1 g h := by group
    _ = _ := by rw [he]; group

end ToralData
end Langlands.Stabilization.TwistedElliptic.Neutralization
