import Langlands.Stabilization.StandardModel.WeylDisplacement

/-! The stabilizer of a torus translate in a component. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceNormalizer

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair TorsionCoset
  NormalizerOrbit CentralQuotientReduction

variable {n : ℕ} {G T : Subgroup (ComplexGL n)} {s t a : ComplexGL n}

def group (G : Subgroup (ComplexGL n)) (s : ComplexGL n) (T : Subgroup (ComplexGL n)) :
    Subgroup (ComplexGL n) where
  carrier := {x | x ∈ neutral G ∧ x ∈ Subgroup.normalizer (T : Set _) ∧
    ∀ y, y ∈ coset s T ↔ x*y*x⁻¹ ∈ coset s T}
  one_mem' := ⟨(neutral G).one_mem,Subgroup.one_mem _,by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,hx',ex⟩ ⟨hy,hy',ey⟩
    exact ⟨(neutral G).mul_mem hx hy,Subgroup.mul_mem _ hx' hy',
      fun z => by simpa [mul_assoc] using (ey z).trans (ex _)⟩
  inv_mem' := by
    rintro x ⟨hx,hx',ex⟩
    exact ⟨(neutral G).inv_mem hx,Subgroup.inv_mem _ hx',
      fun z => by simpa [mul_assoc] using (ex (x⁻¹*z*x)).symm⟩

theorem mem (ha : a ∈ group G s T) (ht : t ∈ coset s T) : a*t*a⁻¹ ∈ coset s T :=
  (ha.2.2 _).mp ht

theorem self (T : Subgroup (ComplexGL n)) (s : ComplexGL n) : s ∈ coset s T :=
  ⟨1,T.one_mem,mul_one _⟩

theorem same (ht : t ∈ coset s T) : coset t T = coset s T := by
  obtain ⟨u,hu,rfl⟩ := ht
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨u*v,T.mul_mem hu hv,(mul_assoc _ _ _).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨u⁻¹*v,T.mul_mem (T.inv_mem hu) hv,by simp [mul_assoc]⟩

theorem of_normalizes (ha : a ∈ neutral G) (hn : a ∈ Subgroup.normalizer (T : Set _))
    (ht : t ∈ coset s T) (he : a*t*a⁻¹ ∈ coset s T) : a ∈ group G s T := by
  refine ⟨ha,hn,fun y => ?_⟩
  conv_lhs => rw [← same ht]
  conv_rhs => rw [← same he]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,(Subgroup.mem_normalizer_iff.mp hn _).mp hv,by simp [mul_assoc]⟩
  · rintro ⟨v,hv,ev⟩
    refine ⟨a⁻¹*v*a,(Subgroup.mem_normalizer_iff.mp hn _).mpr (by simpa [mul_assoc]),?_⟩
    calc
      _ = a⁻¹*(a*t*a⁻¹*v)*a := by group
      _ = y := by rw [ev]; group

theorem stabilizer (G : Subgroup (ComplexGL n)) (ht : t ∈ coset s T) :
    full (group G s T) t = TorusNormalizer.N (cent G t) T := by
  ext x
  constructor
  · exact fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.1⟩
  · intro h
    refine ⟨of_normalizes h.1.1 h.2 ht ?_,h.1.2⟩
    rw [Subgroup.mem_centralizer_singleton_iff.mp h.1.2,mul_inv_cancel_right]
    exact ht

theorem contains (hl : T ≤ neutral (cent G s)) : T ≤ group G s T := by
  intro a ha
  have h := neutral_le_self _ (hl ha)
  apply of_normalizes h.1 (Subgroup.le_normalizer ha) (self T s)
  rw [Subgroup.mem_centralizer_singleton_iff.mp h.2,mul_inv_cancel_right]
  exact self T s

theorem finite (hf : IsOfFinOrder s) (c : TorusChart T) (hl : T ≤ neutral (cent G s)) :
    (points (group G s T) s).Finite := by
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  let E := {z : Fin c.rank → ℂˣ | z^k = 1}
  have hE : E.Finite := ComponentTransversal.power_fibres hk
    ((Set.finite_singleton 1).subset (by rintro _ ⟨z,hz,rfl⟩; exact hz))
  refine (hE.image (fun z => s*(c.coord z).val)).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨t,ht,he⟩ := mem x.property (self T s)
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨t,ht⟩
  refine ⟨z,?_,by simpa only [hz] using he⟩
  have hc : Commute s t := (Subgroup.mem_centralizer_singleton_iff.mp
    (neutral_le_self _ (hl ht)).2).symm
  have ht' : t^k = 1 := by
    have h := congrArg (fun u => u^k) he
    simpa [hc.mul_pow,conj_pow,hp] using h
  apply c.coord.injective
  rw [map_pow,map_one,hz]
  exact Subtype.ext ht'

theorem central (hf : IsOfFinOrder s) (c : TorusChart T) (hl : T ≤ neutral (cent G s)) :
    neutral (group G s T) ≤ Subgroup.centralizer {s} := by
  let A := neutral (group G s T)
  let f (x : A) := x.val*s*x.val⁻¹
  have hs : Set.range f ⊆ points (group G s T) s := by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨_,neutral_le_self _ a.property⟩,rfl⟩
  have hcont : Continuous f :=
    (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv
  let _ : PreconnectedSpace A := NeutralBaire.preconnected _
  have h := ((finite hf c hl).countable.mono hs).isTotallyDisconnected _ Set.Subset.rfl
    (isPreconnected_range hcont)
  intro x hx
  have he := h (Set.mem_range_self (f := f) ⟨x,hx⟩) (Set.mem_range_self (f := f) (1 : A))
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  simpa [f,mul_inv_eq_iff_eq_mul] using he

theorem red (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s) :
    Reductive (cent G s) := by
  apply reductive_of_neutral (ComponentCentralizer.algebraic hr.1 s)
  rw [← CommutingPair.connected]
  exact TorusCentralizer.neutral_reductive (CommutingPair.reductive hr hs hf)

theorem identity (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) : neutral (group G s P.T) = P.T := by
  refine le_antisymm ?_ (ComponentSlice.torus_neutral P.chart (contains P.le))
  have h : neutral (group G s P.T) ≤ TorusNormalizer.N (neutral (cent G s)) P.T := by
    have h' : neutral (group G s P.T) ≤ cent G s :=
      le_inf (fun _ hx => (neutral_le_self _ hx).1) (central hf P.chart P.le)
    exact le_inf ((neutral_idem _).ge.trans (InfiniteCenter.neutral_mono h'))
      (fun _ hx => (neutral_le_self _ hx).2.1)
  exact (neutral_idem _).ge.trans ((InfiniteCenter.neutral_mono h).trans
    (neutral_N (red hr hs hf) P).le)

theorem positive (ha : Algebraic G) (hf : IsOfFinOrder s)
    (c : TorusChart T) (hl : T ≤ neutral (cent G s)) : 0 < componentOrder (group G s T) := by
  have h : ∀ x ∈ neutral (group G s T), x*s = s*x :=
    fun _ hx => Subgroup.mem_centralizer_singleton_iff.mp (central hf c hl hx)
  rw [← cardinal h,stabilizer G (self T s)]
  let _ := (finite hf c hl).to_subtype
  let _ : Nonempty (points (group G s T) s) := ⟨⟨s,1,by simp⟩⟩
  exact Nat.mul_pos Nat.card_pos (Nat.pos_of_ne_zero (FiniteComponents.order_ne_zero
    (TorusNormalizer.algebraic (ComponentCentralizer.algebraic ha s) c.closed)))

theorem classes_finite {A : Subgroup (ComplexGL n)} (h : 0 < componentOrder A)
    (he : neutral A = T) : Finite (NormalizerEnumeration.classes A T) := by
  change 0 < Nat.card (OrbitCount.Components A) at h
  have := (Nat.card_pos_iff.mp h).2
  choose f hf hn heq using fun i : NormalizerEnumeration.classes A T => i.property
  let u (i) : A := ⟨f i,hf i⟩
  apply Finite.of_injective (fun i => OrbitCount.projection A (u i))
  intro i j hij
  apply Subtype.ext
  rw [← heq i,← heq j,NormalizerEnumeration.same,← he]
  change ((u i)⁻¹ * u j).val ∈ neutral A
  rw [← OrbitCount.mem,map_mul,map_inv,inv_mul_eq_one]
  exact hij

theorem enumeration (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) :
    ∃ D : WeylFibre (group G s P.T) (group G s P.T), D.base.T = P.T := by
  have he := identity hr hs hf P
  let _ := classes_finite (positive hr.1 hf P.chart P.le) he
  exact NormalizerEnumeration.exists_fibre P.chart he.ge

end Langlands.Stabilization.StandardModel.SliceNormalizer
