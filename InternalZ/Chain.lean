/-
The integers of a model of `NF`, the type-raising bijection `S z = T z + 1`,
and the fact that no proper nonempty set of integers is closed under `S` in both directions.
-/
import InternalZ.Infinity
namespace IZ
universe u
variable {K : Type u} [M : NFM K]

theorem suc_inj_nn {n m : K} (hn : n ε NN) (hm : m ε NN) (h : suc n = suc m) : n = m :=
  suc_inj' hn hm (nn_ne (nn_suc hn)) h
theorem T_nn {n : K} (h : n ε NN) : T n ε NN := (T_spec h (nn_ne h).choose_spec).1
theorem T_suc' {n : K} (h : n ε NN) : T (suc n) = suc (T n) :=
  T_suc h (nn_ne (nn_suc h)).choose_spec
theorem T_surj {n : K} (h : n ε NN) : ∃ m, m ε NN ∧ T m = n := by
  refine ind 3 (p := fun n => ∃ m, m ε NN ∧ T m = n) (by strat) ⟨zero, nn_zero, T_zero⟩ ?_ h
  rintro n hn ⟨m, hm, rfl⟩
  exact ⟨suc m, nn_suc hm, T_suc' hm⟩
theorem le_rfl {n : K} (h : n ε NN) : Le n n := le_refl (nn_ne h).choose_spec
theorem le_suc' {n m : K} (hn : n ε NN) (hm : m ε NN) (h : Le n m) : Le n (suc m) :=
  le_suc hn hm (nn_ne (nn_suc hm)) h

theorem le_lt {a n : K} (ha : a ε NN) (hn : n ε NN) (h : Le a n) : a = n ∨ Le (suc a) n := by
  obtain ⟨x, y, hx, hy, hs⟩ := h
  by_cases hh : ∃ z, z ε y ∧ ¬ z ε x
  · obtain ⟨z, h1, h2⟩ := hh
    exact .inr ⟨_, y, ins_mem_suc hx h2, hy, fun t ht => by have := hs t; grind⟩
  · have : x = y := ext' fun t => ⟨hs t, fun h => Classical.byContradiction fun h' => hh ⟨t, h, h'⟩⟩
    subst this; exact .inl (uniq ha n x hn hx hy)

theorem le_total {n : K} (h : n ε NN) : ∀ m, m ε NN → Le n m ∨ Le (suc m) n := by
  refine ind 2 (p := fun n => ∀ m, m ε NN → Le n m ∨ Le (suc m) n) (by strat) ?_ ?_ h
  · intro m hm
    obtain ⟨c, hc⟩ := nn_ne hm
    exact .inl ⟨emp, c, mem_zero.2 rfl, hc, fun t ht => absurd ht not_mem_emp⟩
  · intro n hn ih m hm
    rcases ih m hm with h | h
    · rcases le_lt hn hm h with rfl | h
      · exact .inr (le_rfl (nn_suc hn))
      · exact .inl h
    · exact .inr (le_suc' (nn_suc hm) hn h)

theorem T_mono {a b : K} (ha : a ε NN) (hb : b ε NN) (h : Le a b) : Le (T a) (T b) := by
  obtain ⟨x, y, hx, hy, hs⟩ := h
  refine ⟨usc x, usc y, (T_spec ha hx).2, (T_spec hb hy).2, fun t ht => ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_usc.1 ht
  exact sing_mem_usc.2 (hs u hu)
theorem T_refl {a b : K} (ha : a ε NN) (hb : b ε NN) (h : Le (T a) (T b)) : Le a b := by
  rcases le_total ha b hb with h1 | h1
  · exact h1
  · have := T_mono (nn_suc hb) ha h1
    rw [T_suc' hb] at this
    exact absurd (le_trans (nn_suc (T_nn hb)) (T_nn ha) this h) (not_suc_le (T_nn hb))
theorem T_inj {a : K} (h : a ε NN) : ∀ b, b ε NN → T a = T b → a = b := by
  refine ind 2 (p := fun a => ∀ b, b ε NN → T a = T b → a = b) (by strat) ?_ ?_ h
  · intro b hb e
    rcases nn_cases hb with rfl | ⟨b, hb', rfl⟩
    · rfl
    · rw [T_suc' hb', T_zero] at e; exact absurd e.symm suc_ne_zero
  · intro a ha ih b hb e
    rcases nn_cases hb with rfl | ⟨b, hb', rfl⟩
    · rw [T_suc' ha, T_zero] at e; exact absurd e suc_ne_zero
    · rw [T_suc' ha, T_suc' hb'] at e
      rw [ih b hb' (suc_inj_nn (T_nn ha) (T_nn hb') e)]

/-- Parity: `m ≠ T m + 1`. -/
theorem noFix {m : K} (hm : m ε NN) (e : m = suc (T m)) : False := by
  obtain ⟨k, hk, h | ⟨m', hm', rfl, h⟩⟩ := dbl_total hm (nn_ne hm)
  · have h' := dbl_T hk hm h
    rw [e] at h
    exact dbl_parity hk (T k) (T m) (T_nn hk) (T_nn hm) h h'
  · have h' := dbl_T hk hm' h
    have e1 := suc_inj_nn hm' (T_nn hm) e
    rw [T_suc' hm'] at e1; rw [e1] at h
    exact dbl_parity hk (T k) (T m') (T_nn hk) (T_nn hm') h h'
/-- Parity: `T m ≠ m + 1`. -/
theorem noFix' {m : K} (hm : m ε NN) (e : T m = suc m) : False := by
  obtain ⟨k, hk, h | ⟨m', hm', rfl, h⟩⟩ := dbl_total hm (nn_ne hm)
  · have h' := dbl_T hk hm h
    rw [e] at h'
    exact dbl_parity (T_nn hk) k m hk hm h' h
  · have h' := dbl_T hk hm' h
    rw [T_suc' hm'] at e
    have e1 := suc_inj_nn (T_nn hm') hm e
    rw [e1] at h'
    exact dbl_parity (T_nn hk) k m' hk hm' h' h

/-! ### Integers -/
/-- The integer `n`. -/
noncomputable def pos (n : K) : K := kp n emp
/-- The integer `-(n+1)`. -/
noncomputable def neg (n : K) : K := kp n univ
theorem Fn.pos {Γ i} {f : Env K Γ → K} (h : Fn Γ f i) : Fn Γ (fun e => pos (f e)) (i+2) := by
  unfold IZ.pos; strat
theorem Fn.neg {Γ i} {f : Env K Γ → K} (h : Fn Γ f i) : Fn Γ (fun e => neg (f e)) (i+2) := by
  unfold IZ.neg; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.pos)
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.neg)

theorem emp_ne_univ : (emp : K) ≠ univ := fun h => by
  have : (emp : K) ε univ := mem_univ _
  rw [← h] at this; exact not_mem_emp this
theorem pos_inj {a b : K} (h : pos a = pos b) : a = b := (kp_inj h).1
theorem neg_inj {a b : K} (h : neg a = neg b) : a = b := (kp_inj h).1
theorem pos_ne_neg {a b : K} : pos a ≠ neg b := fun h => emp_ne_univ (kp_inj h).2

def ZZ (z : K) : Prop := ∃ n, n ε NN ∧ (z = pos n ∨ z = neg n)
theorem Def.zzF {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+4)) : D Γ (fun e => ZZ (f e)) := by
  unfold ZZ; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.zzF)

/-- `Sr z z'` means `z' = T z + 1`; here `z'` is one type higher than `z`. -/
def Sr (z z' : K) : Prop := ∃ n, n ε NN ∧
  ((z = pos n ∧ z' = pos (suc (T n))) ∨ (z = neg zero ∧ z' = pos zero) ∨
   (z = neg (suc n) ∧ z' = neg (T n)))
theorem Def.srF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+4)) (h' : Fn Γ g (i+5)) :
    D Γ (fun e => Sr (f e) (g e)) := by unfold Sr; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.srF)

theorem sr_zz {z z' : K} (h : Sr z z') : ZZ z ∧ ZZ z' := by
  obtain ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨⟨n, hn, .inl rfl⟩, _, nn_suc (T_nn hn), .inl rfl⟩
  · exact ⟨⟨_, nn_zero, .inr rfl⟩, _, nn_zero, .inl rfl⟩
  · exact ⟨⟨_, nn_suc hn, .inr rfl⟩, _, T_nn hn, .inr rfl⟩
theorem sr_ex {z : K} (h : ZZ z) : ∃ z', Sr z z' := by
  obtain ⟨n, hn, rfl | rfl⟩ := h
  · exact ⟨_, n, hn, .inl ⟨rfl, rfl⟩⟩
  · rcases nn_cases hn with rfl | ⟨m, hm, rfl⟩
    · exact ⟨_, zero, hn, .inr (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨_, m, hm, .inr (.inr ⟨rfl, rfl⟩)⟩
theorem sr_ex' {z' : K} (h : ZZ z') : ∃ z, Sr z z' := by
  obtain ⟨n, hn, rfl | rfl⟩ := h
  · rcases nn_cases hn with rfl | ⟨m, hm, rfl⟩
    · exact ⟨_, zero, hn, .inr (.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨k, hk, rfl⟩ := T_surj hm
      exact ⟨_, k, hk, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨k, hk, rfl⟩ := T_surj hn
    exact ⟨_, k, hk, .inr (.inr ⟨rfl, rfl⟩)⟩
theorem sr_fun {z a b : K} (h : Sr z a) (h' : Sr z b) : a = b := by
  obtain ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
  obtain ⟨m, hm, ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩⟩ := h'
  · rw [pos_inj e]
  · exact absurd e pos_ne_neg
  · exact absurd e pos_ne_neg
  · exact absurd e.symm pos_ne_neg
  · rfl
  · exact absurd (neg_inj e).symm suc_ne_zero
  · exact absurd e.symm pos_ne_neg
  · exact absurd (neg_inj e) suc_ne_zero
  · rw [suc_inj_nn hn hm (neg_inj e)]
theorem sr_inj {z a b : K} (h : Sr a z) (h' : Sr b z) : a = b := by
  obtain ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
  obtain ⟨m, hm, ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := h'
  · rw [T_inj hn m hm (suc_inj_nn (T_nn hn) (T_nn hm) (pos_inj e))]
  · exact absurd (pos_inj e) suc_ne_zero
  · exact absurd e pos_ne_neg
  · exact absurd (pos_inj e).symm suc_ne_zero
  · rfl
  · exact absurd e pos_ne_neg
  · exact absurd e.symm pos_ne_neg
  · exact absurd e.symm pos_ne_neg
  · rw [T_inj hn m hm (neg_inj e)]

/-- A set of integers closed under `S` in both directions and containing `0` is everything. -/
theorem chain0 (C : K) (hC : ∀ z z', Sr z z' → (z ε C ↔ z' ε C)) (h0 : pos zero ε C) :
    ∀ z, ZZ z → z ε C := by
  have hp : ∀ n : K, n ε NN → ∀ k, k ε NN → Le k n → pos k ε C := by
    intro n hn
    refine ind 2 (p := fun n => ∀ k, k ε NN → Le k n → pos k ε C) (by strat) ?_ ?_ hn
    · intro k hk h; rw [le_zero hk h]; exact h0
    · intro n hn ih k hk h
      rcases le_suc_cases hk hn h with h | rfl
      · exact ih k hk h
      · refine Classical.byContradiction fun hc => ?_
        have h1 : ¬ pos (suc (T (suc n))) ε C := fun h =>
          hc ((hC _ _ ⟨suc n, hk, .inl ⟨rfl, rfl⟩⟩).2 h)
        have h2 : ¬ Le (suc (T (suc n))) n := fun h => h1 (ih _ (nn_suc (T_nn hk)) h)
        obtain ⟨j, hj, rfl⟩ := T_surj hn
        have h3 : ¬ pos j ε C := fun h => hc ((hC _ _ ⟨j, hj, .inl ⟨rfl, rfl⟩⟩).1 h)
        have h4 : ¬ Le j (T j) := fun h => h3 (ih _ hj h)
        have h5 := (le_total hj _ hn).resolve_left h4
        have h6 := T_mono hk hj h5
        rcases le_lt (T_nn hk) hn h6 with h7 | h7
        · exact noFix hk (by rw [h7])
        · exact h2 h7
  have hneg : ∀ n : K, n ε NN → ∀ k, k ε NN → Le k n → neg k ε C := by
    intro n hn
    refine ind 2 (p := fun n => ∀ k, k ε NN → Le k n → neg k ε C) (by strat) ?_ ?_ hn
    · intro k hk h; rw [le_zero hk h]
      exact (hC _ _ ⟨zero, nn_zero, .inr (.inl ⟨rfl, rfl⟩)⟩).2 h0
    · intro n hn ih k hk h
      rcases le_suc_cases hk hn h with h | rfl
      · exact ih k hk h
      · refine Classical.byContradiction fun hc => ?_
        have h1 : ¬ neg (T n) ε C := fun h => hc ((hC _ _ ⟨n, hn, .inr (.inr ⟨rfl, rfl⟩)⟩).2 h)
        have h2 : ¬ Le (T n) n := fun h => h1 (ih _ (T_nn hn) h)
        have h2' := (le_total (T_nn hn) _ hn).resolve_left h2
        obtain ⟨j, hj, hjn⟩ := T_surj hk
        have h3 : ¬ neg (suc j) ε C := fun h =>
          hc (hjn ▸ (hC _ _ ⟨j, hj, .inr (.inr ⟨rfl, rfl⟩)⟩).1 h)
        have h4 : ¬ Le (suc j) n := fun h => h3 (ih _ (nn_suc hj) h)
        rw [← hjn] at h2'
        rcases le_lt hj hn (T_refl hj hn h2') with rfl | h5
        · exact noFix' hj hjn
        · exact h4 h5
  rintro z ⟨n, hn, rfl | rfl⟩
  · exact hp n hn n hn (le_rfl hn)
  · exact hneg n hn n hn (le_rfl hn)

theorem chain (C : K) (hC : ∀ z z', Sr z z' → (z ε C ↔ z' ε C)) :
    (∀ z, ZZ z → z ε C) ∨ (∀ z, ZZ z → ¬ z ε C) := by
  by_cases h : pos zero ε C
  · exact .inl (chain0 C hC h)
  · let C' : K := mk fun x => ¬ x ε C
    have hC' : ∀ x, x ε C' ↔ ¬ x ε C := mem_mk 0 (by strat)
    refine .inr fun z hz => (hC' z).1 (chain0 C' (fun z z' h => ?_) ((hC' _).2 h) z hz)
    rw [hC', hC', hC z z' h]
end IZ
