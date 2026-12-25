/-
The main theorem: `H_Z`, its tier-bounded fragment `H_Z^-`, and `NF` are equiconsistent.
-/
import InternalZ.Model
import InternalZ.Interpretation
namespace IZ
universe u

/-- A model of `NF` carries a model of `H_Z` on the same universe. -/
theorem nf_to_hz {K : Type u} {E : K → K → Prop} (h : IsNF K E) : ∃ A : Str K, IsHZ A :=
  letI : NFM K := ⟨E, h⟩
  ⟨str K, isHZ_str⟩

/-- A model of the fragment `H_Z^-` contains a model of `NF` on each of its tiers. -/
theorem hzb_to_nf {U : Type u} {A : Str U} (h : IsHZb A) :
    ∃ q, A.Tier q ∧ IsNF (Dom A q) (Col A q) := by
  obtain ⟨a, ha⟩ := h.J_ne
  obtain ⟨q, hq, _⟩ := h.P_fun.2.2 a ha
  exact ⟨q, ⟨a, ha, hq⟩, isNF_tier h.toC ⟨a, ha, hq⟩⟩

/-- **Main theorem.**  `H_Z` has a model iff `H_Z^-` has a model iff `NF` has a model. -/
theorem main :
    ((∃ (U : Type u) (A : Str U), IsHZ A) ↔ ∃ (K : Type u) (E : K → K → Prop), IsNF K E) ∧
    ((∃ (U : Type u) (A : Str U), IsHZb A) ↔ ∃ (K : Type u) (E : K → K → Prop), IsNF K E) := by
  have h1 : (∃ (K : Type u) (E : K → K → Prop), IsNF K E) → ∃ (U : Type u) (A : Str U), IsHZ A :=
    fun ⟨K, _, h⟩ => ⟨K, nf_to_hz h⟩
  have h2 : (∃ (U : Type u) (A : Str U), IsHZb A) → ∃ (K : Type u) (E : K → K → Prop), IsNF K E :=
    fun ⟨_, _, h⟩ => by obtain ⟨q, _, hq⟩ := hzb_to_nf h; exact ⟨_, _, hq⟩
  exact ⟨⟨fun ⟨U, A, h⟩ => h2 ⟨U, A, h.toHZb⟩, h1⟩,
    ⟨h2, fun h => by obtain ⟨U, A, h⟩ := h1 h; exact ⟨U, A, h.toHZb⟩⟩⟩

/-- `NF` proves Infinity: no model of `NF` thinks that its universe is finite. -/
theorem nf_infinity {K : Type u} [NFM K] : ¬ Fin (univ : K) := infinity
end IZ
