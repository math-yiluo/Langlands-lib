import Langlands.Stabilization.TwistedElliptic.ApproximationCycles
import Langlands.ClassFieldTheory.Global.IdeleArchimedean

/-! # Archimedean coordinates and the norm over the complex embeddings -/

noncomputable section

open NumberField
open scoped NumberField ComplexConjugate Classical

namespace Langlands.Stabilization.TwistedElliptic.Approximation

open Langlands.Global.AdelicFunctoriality Langlands.ClassFieldTheory.Global

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {Γ Ω : Type u} [Group Γ]

theorem exists_pos (m : Ω → Γ → Ω) (h₁ : ∀ i, m i 1 = i)
    (hm : ∀ i s t, m (m i s) t = m i (s*t)) (hf : ∀ i, Function.Injective (m i)) :
    ∃ p : Ω → Γ, ∀ i s, p (m i s) = p i * s := by
  let r : Setoid Ω := {
    r := fun i j => ∃ s, m i s = j
    iseqv := {
      refl := fun i => ⟨1,h₁ i⟩
      symm := by rintro i _ ⟨s,rfl⟩; exact ⟨s⁻¹, by rw [hm, mul_inv_cancel, h₁]⟩
      trans := by rintro i _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨s*t, (hm _ _ _).symm⟩ } }
  let b (i : Ω) := (Quotient.mk r i).out
  have hb (i : Ω) : ∃ s, m (b i) s = i :=
    Quotient.exact (Quotient.out_eq (Quotient.mk r i))
  choose p hp using hb
  refine ⟨p, fun i s => ?_⟩
  have he : b i = b (m i s) := congrArg Quotient.out
    (show Quotient.mk r i = Quotient.mk r (m i s) from Quotient.sound ⟨s,rfl⟩)
  apply hf (b i)
  rw [← hm, hp, he, hp]

namespace Arch

variable (F E : Type u) [Field F] [Field E] [Algebra F E]

abbrev Emb (E : Type u) [Field E] := E →+* ℂ

def idx : Index (E ≃ₐ[F] E) := by
  let m (i : Emb E) (s : E ≃ₐ[F] E) := i.comp s.toRingEquiv.toRingHom
  have h₁ (i : Emb E) : m i 1 = i := rfl
  have hm (i : Emb E) (s t : E ≃ₐ[F] E) : m (m i s) t = m i (s*t) := rfl
  have hf (i : Emb E) : Function.Injective (m i) :=
    fun s t h => AlgEquiv.ext fun x => i.injective (DFunLike.congr_fun h x)
  let h := exists_pos m h₁ hm hf
  exact ⟨Emb E, m, h₁, hm, h.choose, h.choose_spec⟩

def fieldUnits : Coeff (E ≃ₐ[F] E) where
  V := Eˣ
  act := {
    toFun s := Units.map s.toAlgHom.toMonoidHom
    map_one' := by apply MonoidHom.ext; intro x; exact Units.ext rfl
    map_mul' := by intros; apply MonoidHom.ext; intro x; exact Units.ext rfl }

variable [NumberField E]

def ideles : Coeff (E ≃ₐ[F] E) where
  V := IdeleGroup (𝓞 E) E
  act := {
    toFun s := (relativeIdeleAut F E s).toMonoidHom
    map_one' := by apply MonoidHom.ext; intro x; simp only [MulEquiv.coe_toMonoidHom, map_one]; rfl
    map_mul' := by intros; apply MonoidHom.ext; intro x; exact relativeIdeleAut_mul_apply _ _ x }

def principal : Arrow (fieldUnits F E) (ideles F E) where
  toMonoidHom := IdeleGroup.unitEmbedding (𝓞 E) E
  comm s x := Units.ext (adeleEquiv_diagonal s.toRingEquiv x.val).symm

variable {E}

open InfinitePlace InfinitePlace.Completion

omit [NumberField E] in
/-- Extend each embedding separately to the infinite adele ring. -/
theorem exists_eval (i : Emb E) : ∃ h : InfiniteAdeleRing E →+* ℂ,
    Continuous h ∧ ∀ x, h (algebraMap E (InfiniteAdeleRing E) x) = i x := by
  let w := InfinitePlace.mk i
  let e := (extensionEmbedding w).comp (Pi.evalRingHom (fun v : InfinitePlace E => v.Completion) w)
  have hc : Continuous e := (isometry_extensionEmbedding w).continuous.comp (continuous_apply w)
  have he (x : E) : e (algebraMap E (InfiniteAdeleRing E) x) = w.embedding x :=
    extensionEmbedding_algebraMap w x
  rcases embedding_mk_eq i with h | h
  · exact ⟨e,hc,fun x => (he x).trans (DFunLike.congr_fun h x)⟩
  · refine ⟨(starRingEnd ℂ).comp e, continuous_star.comp hc, fun x => ?_⟩
    change star (e _) = _
    rw [he, show w.embedding = _ from h]
    exact star_star _

def eval (i : Emb E) := (exists_eval i).choose

omit [NumberField E] in
theorem cont_eval (i : Emb E) : Continuous (eval i) := (exists_eval i).choose_spec.1

omit [NumberField E] in
@[simp] theorem eval_diag (i : Emb E) (x : E) :
    eval i (algebraMap E (InfiniteAdeleRing E) x) = i x := (exists_eval i).choose_spec.2 x

theorem eval_embedding (w : InfinitePlace E) (x : InfiniteAdeleRing E) :
    eval w.embedding x = extensionEmbedding w (x w) := by
  have h : (eval w.embedding : InfiniteAdeleRing E → ℂ) = fun y => extensionEmbedding w (y w) := by
    apply (InfiniteAdeleRing.denseRange_algebraMap E).equalizer (cont_eval _)
      ((isometry_extensionEmbedding w).continuous.comp (continuous_apply w))
    funext y
    exact (eval_diag _ _).trans (extensionEmbedding_algebraMap w y).symm
  exact congrFun h x

theorem eval_conj (i : Emb E) (x : InfiniteAdeleRing E) :
    eval (ComplexEmbedding.conjugate i) x = conj (eval i x) := by
  have h : (eval (ComplexEmbedding.conjugate i) : InfiniteAdeleRing E → ℂ) =
      fun y => conj (eval i y) := by
    apply (InfiniteAdeleRing.denseRange_algebraMap E).equalizer (cont_eval _)
      (continuous_star.comp (cont_eval i))
    funext y
    simp only [Function.comp_apply, eval_diag, ComplexEmbedding.conjugate_coe_eq]
    rfl
  exact congrFun h x

theorem eval_move (s : E ≃ₐ[F] E) (i : Emb E) (x : InfiniteAdeleRing E) :
    eval i (infiniteAdeleEquiv s.toRingEquiv x) = eval ((idx F E).move i s) x := by
  have h : (fun y : InfiniteAdeleRing E => eval i (infiniteAdeleEquiv s.toRingEquiv y)) =
      eval ((idx F E).move i s) := by
    apply (InfiniteAdeleRing.denseRange_algebraMap E).equalizer
      ((cont_eval i).comp (continuous_infiniteAdeleEquiv s.toRingEquiv)) (cont_eval _)
    funext y
    simp only [Function.comp_apply, infiniteAdeleEquiv_diagonal, eval_diag]
    rfl
  exact congrFun h x

variable (E)

def infinity : Arrow (ideles F E) (idx F E).units where
  toFun x i := Units.mk0 (eval i (x.val.1)) (by
    intro h
    have e := congrArg (fun a : AdeleRing (𝓞 E) E => eval i a.1) x.val_inv
    change eval i (x.val.1 * x.inv.1) = eval i 1 at e
    simp [h] at e)
  map_one' := funext fun i => Units.ext (map_one (eval i))
  map_mul' _ _ := funext fun i => Units.ext (map_mul (eval i) _ _)
  comm s x := funext fun i => Units.ext (eval_move F s i x.val.1)

variable {E}

theorem infinity_ext {x y : (ideles F E).V} (h : (infinity F E).toMonoidHom x =
    (infinity F E).toMonoidHom y) : x.val.1 = y.val.1 := by
  funext w
  apply (extensionEmbedding w).injective
  rw [← eval_embedding, ← eval_embedding]
  exact congrArg Units.val (congrFun h w.embedding)

omit [NumberField E] in
theorem exists_scalar (w : InfinitePlace E) (z : ℂ) (hz : z ≠ 0)
    (hr : w.IsReal → conj z = z) : ∃ y : w.Completionˣ, extensionEmbedding w y = z := by
  have h : ∃ y : w.Completion, extensionEmbedding w y = z := by
    by_cases hw : w.IsReal
    · obtain ⟨y,hy⟩ := surjective_extensionEmbeddingOfIsReal hw z.re
      refine ⟨y, ?_⟩
      rw [← extensionEmbeddingOfIsReal_apply hw, hy]
      exact Complex.conj_eq_iff_re.mp (hr hw)
    exact surjective_extensionEmbedding_of_isComplex (not_isReal_iff_isComplex.mp hw) z
  obtain ⟨y,hy⟩ := h
  exact ⟨Units.mk0 y (by intro e; rw [e,map_zero] at hy; exact hz hy.symm), hy⟩

theorem exists_idele (f : Emb E → ℂˣ)
    (hf : ∀ i, (f (ComplexEmbedding.conjugate i) : ℂ) = conj (f i : ℂ)) :
    ∃ y : (ideles F E).V, y.val.2 = 1 ∧ (infinity F E).toMonoidHom y = f := by
  choose a ha using fun w : InfinitePlace E => exists_scalar w (f w.embedding) (f w.embedding).ne_zero
    (fun hw => by rw [← hf, conjugate_embedding_eq_of_isReal hw])
  let y := ideleOfInfiniteCoordinates a
  have he (w : InfinitePlace E) : eval w.embedding y.val.1 = (f w.embedding : ℂ) := by
    rw [eval_embedding]; exact ha w
  refine ⟨y,rfl,?_⟩
  funext i
  apply Units.ext
  change eval i y.val.1 = (f i : ℂ)
  have hi := he (InfinitePlace.mk i)
  rcases embedding_mk_eq i with h | h
  · rwa [h] at hi
  · rw [h, eval_conj, hf] at hi
    exact (starRingEnd ℂ).injective hi

variable (E)

def normAt (f : (idx F E).units.V) : (idx F E).units.V := fun i =>
  f i * Units.map (starRingEnd ℂ).toMonoidHom (f (ComplexEmbedding.conjugate i))

theorem norm_exists (f : (idx F E).units.V) :
    ∃ y : (ideles F E).V, y.val.2 = 1 ∧ (infinity F E).toMonoidHom y = normAt F E f := by
  apply exists_idele
  intro i
  have h : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate i) = i := by
    ext; simp
  change (f _ : ℂ) * conj (f _ : ℂ) = conj ((f i : ℂ) * conj (f _ : ℂ))
  rw [h, map_mul, starRingEnd_apply, starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]

def norm : Arrow (idx F E).units (ideles F E) where
  toFun f := (norm_exists F E f).choose
  map_one' := by
    apply Units.ext
    apply Prod.ext
    · apply infinity_ext F
      rw [(norm_exists F E _).choose_spec.2, map_one]
      funext i
      exact one_mul _ |>.trans (map_one _)
    · exact (norm_exists F E _).choose_spec.1
  map_mul' f g := by
    apply Units.ext
    apply Prod.ext
    · apply infinity_ext F
      rw [map_mul, (norm_exists F E f).choose_spec.2, (norm_exists F E g).choose_spec.2,
        (norm_exists F E _).choose_spec.2]
      funext i
      let j := ComplexEmbedding.conjugate i
      let k := Units.map (starRingEnd ℂ).toMonoidHom
      change f i * g i * k (f j * g j) = f i * k (f j) * (g i * k (g j))
      rw [map_mul, mul_mul_mul_comm]
    · change _ = _ * _
      rw [(norm_exists F E f).choose_spec.1, (norm_exists F E g).choose_spec.1,
        (norm_exists F E _).choose_spec.1, one_mul]
  comm s f := by
    apply Units.ext
    apply Prod.ext
    · apply infinity_ext F
      change (infinity F E).toMonoidHom (norm_exists F E ((idx F E).units.act s f)).choose =
        (infinity F E).toMonoidHom ((ideles F E).act s (norm_exists F E f).choose)
      rw [(infinity F E).comm, (norm_exists F E f).choose_spec.2,
        (norm_exists F E _).choose_spec.2]
      rfl
    · exact (norm_exists F E _).choose_spec.1.trans
        (relativeIdeleAut_finite_eq_one s (norm_exists F E f).choose_spec.1).symm

end Arch
end Langlands.Stabilization.TwistedElliptic.Approximation
