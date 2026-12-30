import Langlands.TraceFormula.Ordinary.SectionRank

/-! # A common finite image space in the compact picture -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 7500000

open MeasureTheory Langlands.Analysis
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily

open TwistedDiscrete TwistedDiscrete.SelectedTrace
open private InducingSections.action_mem from Langlands.TraceFormula.Ordinary.InducingProfiles

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M : S.Levi}
  (A : SectionFamily.{v,w} C N) (h : M ≤ N) (π : (C.component M).unrestricted t)

/-- Identification with one space of compact restrictions. The unitary
maps need only preserve section values on the compact subgroup. -/
structure CommonPicture where
  base : L.RelativeTwists h
  identify : ∀ η, (A.model M h π η).E ≃ₗᵢ[ℂ] (A.model M h π base).E
  transfer : ∀ η (s : (A.model M h π η).sections), ∃ u : (A.model M h π base).sections,
    u.val = identify η s.val ∧ ∀ x ∈ (B.group N).A.D.compactPoints,
      (A.model M h π base).eval u x = (A.model M h π η).eval s x

namespace CommonPicture

variable {A h π} (X : A.CommonPicture h π) (U : A.CompactModel M h)
  (hp : (C.component M).FiniteProfiles t) (g : (B.group N).A.D.normOne)

/-- The span of the images for all relative twists, transported to the base. -/
def commonRange : Submodule ℂ (A.model M h π X.base).E :=
  ⨆ η, (((A.family M h).op π η).action g).range.map (X.identify η).toLinearEquiv.toLinearMap

theorem mem_commonRange (η : L.RelativeTwists h) (x : (A.model M h π η).E) :
    X.identify η (((A.family M h).op π η).action g x) ∈ X.commonRange g :=
  (le_iSup (fun ω => (((A.family M h).op π ω).action g).range.map
    (X.identify ω).toLinearEquiv.toLinearMap) η) ⟨_, ⟨x, rfl⟩, rfl⟩

include U hp in
/-- The same finite sample space controls even the sum of these ranges. -/
theorem finite_commonRange : FiniteDimensional ℂ (X.commonRange g) := by
  obtain ⟨n,p,hs⟩ := (B.group N).A.D.exists_samples g
  obtain ⟨b,hb⟩ := (B.group N).A.D.exists_profileBound (B.between h) (C.component M)
    U.compatible g
  choose c hc using hs
  let K := (B.group N).A.D.compactPoints
  let R := A.model M h π X.base
  let V := (C.component M).profileVectors b π
  have hV : FiniteDimensional ℂ V := (C.component M).finite_profileVectors b π hp
  let I : (Fin n → V) →ₗ[ℂ] (K → π.val.model.P.space) := LinearMap.pi fun x =>
    ∑ j, c x j • (V.subtype.comp (LinearMap.proj j))
  let r : R.sections →ₗ[ℂ] (K → π.val.model.P.space) :=
    LinearMap.pi fun x => (LinearMap.proj x.val).comp R.eval
  have hr : Function.Injective r := by
    refine (injective_iff_map_eq_zero r).mpr fun s hzero => ?_
    exact U.determined π X.base s fun x hx => congrFun hzero ⟨x,hx⟩
  let Z := I.range.comap r
  let j : Z →ₗ[ℂ] I.range := r.restrict (q := I.range) (fun _ hz => hz)
  have hZ : FiniteDimensional ℂ Z := FiniteDimensional.of_injective j
    (fun _ _ e => Subtype.ext (hr (congrArg Subtype.val e)))
  suffices X.commonRange g ≤ Z.map R.sections.subtype from Submodule.finiteDimensional_of_le this
  apply iSup_le
  intro η
  rintro _ ⟨_, ⟨y,rfl⟩, rfl⟩
  let Q := A.model M h π η
  let s : Q.sections := ⟨_, U.smooth π η g y⟩
  obtain ⟨u,hu,he⟩ := X.transfer η s
  refine ⟨u, ?_, hu⟩
  have ht : s.val ∈ translateSpace Q.ρ ⊤ g.val :=
    InducingSections.action_mem (π := π) Q (C.component N).dg y
  let v : Fin n → V := fun a =>
    ⟨_, Q.eval_mem_profileVectors (π := π) s ht hb _ (p a).property⟩
  refine ⟨v, ?_⟩
  funext x
  let w (a : K) : Q.sections := ⟨_, Q.stable a.val s⟩
  have hw : w x = ∑ a, c x a • w (p a) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul]
    exact translateSpace_relation ht x.val (fun a => (p a).val) (c x) (hc x)
  let e := (LinearMap.proj 1).comp Q.eval
  have ev (a : K) : e (w a) = Q.eval s a.val := by
    change Q.eval ⟨_, Q.stable a.val s⟩ 1 = _
    rw [Q.translate, one_mul]
  change (∑ a, c x a • (V.subtype.comp (LinearMap.proj a)) :
    (Fin n → V) →ₗ[ℂ] π.val.model.P.space) v = R.eval u x.val
  rw [he x.val x.property, ← ev, hw, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, ev]; rfl

end CommonPicture
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily
