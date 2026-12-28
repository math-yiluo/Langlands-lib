import Langlands.Stabilization.StandardModel.TranslationRepresentation
import Langlands.Stabilization.StandardModel.MatrixImage

/-! Matrix realizations of all algebraic central quotients of reductive groups. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.QuotientComponents

open Endoscopy.Parameter Coefficient TranslationRepresentation

theorem realizations : CentralQuotientRealizations := by
  intro n G hr Z hz ha
  let K := Z.map G.subtype
  have hl : K ≤ G := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have hc : ∀ z ∈ K, ∀ g ∈ G, g*z = z*g := by
    rintro _ ⟨z,hm,rfl⟩ g hg
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp (hz hm) ⟨g,hg⟩)
  obtain ⟨c⟩ := CosetSeparation.chart hr ha hl hc
  obtain ⟨E,hi,he⟩ := CosetSeparation.equations ha c
  obtain ⟨m,ρ,hρ,hker⟩ := matrix G E
  have hb := hr.1.range ρ hρ
  let q := ρ.rangeRestrict
  have hk : q.ker = Z := by
    ext g
    have h : g.val ∈ K ↔ g ∈ Z := by
      refine ⟨?_,fun h => ⟨g,h,rfl⟩⟩
      rintro ⟨z,hm,h⟩
      exact (show z = g from Subtype.ext h) ▸ hm
    rw [← h,← kernel G E hc hi he,← hker]
    exact ⟨fun he => congrArg Subtype.val (show q g = 1 from he),fun he => Subtype.ext he⟩
  have hq : CentralQuotient q := by
    refine ⟨?_,hk.symm ▸ hz,hρ⟩
    rintro ⟨x,g,rfl⟩
    exact ⟨g,rfl⟩
  exact ⟨⟨m,ρ.range,q,hq,by rw [hk],reductive hr hb hq,image hr.1 hb hq⟩⟩

theorem reduce (t : TorusComparisonStatement)
    (hd : SigmaConnected.Disconnected ConnectedTransversal.constants) : SigmaStatement :=
  ConnectedTransversal.reduce t realizations hd

end Langlands.Stabilization.StandardModel.QuotientComponents
