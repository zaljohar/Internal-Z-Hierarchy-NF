/-
The results, collected in one statement: first the acyclic theory, then the results of the paper.
-/
import InternalZ.Hartogs
import InternalZ.Tiers
import InternalZ.Shift
import InternalZ.Interpretability
import InternalZ.Acyclic
namespace IZ
open FOL
universe u

/-- **The acyclicity theorem and the results of the paper.** -/
theorem results :
    -- the acyclic theory (internal integer sequence, all objects acyclic) has a model iff `NF` has
    ((∃ (U : Type u) (A : Str U), IsHZA A) ↔ ∃ (K : Type u) (E : K → K → Prop), IsNF K E) ∧
    -- in it there is no universal set, no self-membership, and no set includes its power set
    (∀ (U : Type u) (A : Str U), IsHZA A → (¬ ∃ V, ∀ x, A.mem x V) ∧ (∀ x, ¬ A.mem x x) ∧
      ∀ x, ¬ ∀ z, A.Sub z x → A.mem z x) ∧
    -- `H_Z`, `H_Z^-` and `NF` are equiconsistent
    ((Con HZ ↔ Con NF) ∧ (Con HZb ↔ Con NF)) ∧
    -- `NF` interprets `H_Z`, and `H_Z^-` interprets `NF`
    (∃ I : Trans, ∀ p, Proves HZ p → Proves NF (p.tr I)) ∧
    (∀ p, Proves NF p → Proves HZb p.rel) ∧
    -- unrestricted Separation and Replacement refute the hierarchy
    (∀ (U : Type u) (A : Str U), A.ZFU → A.PowerChain → False) ∧
    -- `F` is a permutation of the universe
    (∀ (U : Type u) (A : Str U), A.Base →
      (∀ x y, A.F x = A.F y → x = y) ∧ ∀ y, ∃ x, A.F x = y) ∧
    -- the union and the intersection of the tiers
    (∀ (U : Type u) (A : Str U), IsHZ A → ∃ T h i,
      (A.IsSet T ∧ ∀ y, A.mem y T ↔ A.Tier y) ∧
      (A.IsSet h ∧ ∀ x, A.mem x h ↔ A.Hier x) ∧
      (A.IsSet i ∧ ∀ x, A.mem x i ↔ ∀ y, A.mem y T → A.mem x y) ∧
      i = A.emp ∧ ∃ x, A.IsSet x ∧ A.Sub x h ∧ ¬ A.mem x h) ∧
    -- on a tier, tier-bounded Separation needs no stratification
    (∀ (U : Type u) (A : Str U), IsHZb A → ∀ (φ : Fm) (Q : Nat → Prop), φ.TB Q → ¬ Q 0 →
      ∀ v : Nat → U, (∀ n, n ≠ 0 → A.Hier (v n)) → (∀ n, Q n → A.Tier (v n)) → ∀ q, A.Tier q →
        ∃ b, A.IsSet b ∧ ∀ x, A.mem x b ↔ A.mem x q ∧ φ.sat A.mem (upd v 0 x)) ∧
    -- in the model built from `NF`, `F` is a set iff the Axiom of Counting holds
    (∀ (K : Type u) [NFM K], (∃ f, ∀ x y, (str K).App f x y ↔ y = FF x) ↔ Counting K) :=
  ⟨acyclic_iff_nf, fun _ _ h => ⟨no_univ h.acyc, no_self h.acyc, no_pow h.acyc⟩, con_main, nf_interprets_hz, fun _ => hzb_interprets_nf, fun _ _ => hartogs, fun _ _ => F_perm,
    fun _ _ => union_inter, fun _ _ h φ Q h1 h2 v h3 h4 _ h5 => sep_tier h φ Q h1 h2 v h3 h4 h5,
    fun _ _ => F_set_iff⟩
end IZ
