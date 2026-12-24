/-
The type-raising operation `T` on natural numbers, doubling, and order.
Nothing here assumes that the universe is infinite.
-/
import InternalZ.Sets
namespace IZ
universe u
variable {K : Type u} [M : NFM K]

theorem usc_emp : usc (emp : K) = emp := ext' fun t => by simp
theorem usc_ins {a x : K} : usc (ins a x) = ins (usc a) (sing x) := ext' fun t => by grind
theorem sing_mem_usc {a x : K} : sing x ε usc a ↔ x ε a := by
  rw [mem_usc]; exact ⟨fun ⟨y, h, e⟩ => sing_inj e ▸ h, fun h => ⟨x, h, rfl⟩⟩
theorem usc_uni {a b : K} : usc (uni a b) = uni (usc a) (usc b) := ext' fun t => by grind

theorem usc_card {n : K} (h : n ε NN) : ∃ m, m ε NN ∧ ∀ a, a ε n → usc a ε m := by
  refine ind 3 (p := fun n => ∃ m, m ε NN ∧ ∀ a, a ε n → usc a ε m) (by strat) ?_ ?_ h
  · refine ⟨zero, nn_zero, fun a ha => ?_⟩
    rw [mem_zero.1 ha, usc_emp]; exact mem_zero.2 rfl
  · intro n _ ⟨m, hm, ih⟩
    refine ⟨suc m, nn_suc hm, fun a ha => ?_⟩
    obtain ⟨b, x, hb, hx, rfl⟩ := mem_suc.1 ha
    rw [usc_ins]
    exact ins_mem_suc (ih b hb) (fun h => hx (sing_mem_usc.1 h))

/-- `T |a| = |usc a|`. -/
noncomputable def T (n : K) : K := mk fun b => ∃ m a, m ε NN ∧ a ε n ∧ usc a ε m ∧ b ε m
theorem mem_T {n b : K} : b ε T n ↔ ∃ m a, m ε NN ∧ a ε n ∧ usc a ε m ∧ b ε m := mem_mk 2 (by strat) b
theorem Fn.T {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+2)) : Fn Γ (fun e => T (f e)) (i+3) := by
  unfold IZ.T; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.T)

theorem T_eq {n m a : K} (hn : n ε NN) (hm : m ε NN) (ha : a ε n) (h : usc a ε m) : T n = m := by
  obtain ⟨k, hk, hk'⟩ := usc_card hn
  refine ext' fun b => ⟨fun hb => ?_, fun hb => mem_T.2 ⟨m, a, hm, ha, h, hb⟩⟩
  obtain ⟨m', a', hm', ha', h1, h2⟩ := mem_T.1 hb
  have e1 := uniq hk m' _ hm' (hk' _ ha') h1
  have e2 := uniq hk m _ hm (hk' _ ha) h
  rw [← e2, e1]; exact h2
theorem T_spec {n a : K} (hn : n ε NN) (ha : a ε n) : T n ε NN ∧ usc a ε T n := by
  obtain ⟨k, hk, hk'⟩ := usc_card hn
  rw [T_eq hn hk ha (hk' _ ha)]; exact ⟨hk, hk' _ ha⟩
theorem T_zero : T (zero : K) = zero :=
  T_eq nn_zero nn_zero (mem_zero.2 rfl) (by rw [usc_emp]; exact mem_zero.2 rfl)
theorem T_suc {n a : K} (hn : n ε NN) (ha : a ε suc n) : T (suc n) = suc (T n) := by
  obtain ⟨b, x, hb, hx, rfl⟩ := mem_suc.1 ha
  obtain ⟨h1, h2⟩ := T_spec hn hb
  refine T_eq (nn_suc hn) (nn_suc h1) ha ?_
  rw [usc_ins]; exact ins_mem_suc h2 (fun h => hx (sing_mem_usc.1 h))
theorem T_ne_zero {n a : K} (hn : n ε NN) (ha : a ε n) (h : n ≠ zero) : T n ≠ zero := fun e => by
  have := (T_spec hn ha).2
  rw [e, mem_zero] at this
  refine h (uniq hn zero a nn_zero ha (mem_zero.2 (ext' fun t => ⟨fun ht => ?_, fun ht => absurd ht not_mem_emp⟩)))
  have h2 := sing_mem_usc.2 ht
  rw [this] at h2; exact absurd h2 not_mem_emp

/-! ### Doubling -/
/-- `m` contains the union of two disjoint members of `n`. -/
def Dbl (n m : K) : Prop := ∃ a b, a ε n ∧ b ε n ∧ (∀ x, x ε a → ¬ x ε b) ∧ uni a b ε m
theorem Def.dblF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+2)) (h' : Fn Γ g (i+2)) :
    D Γ (fun e => Dbl (f e) (g e)) := by unfold Dbl; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.dblF)

theorem dbl_zero {m : K} (hm : m ε NN) (h : Dbl zero m) : m = zero := by
  obtain ⟨a, b, ha, hb, _, h⟩ := h
  rw [mem_zero] at ha hb; subst ha hb
  refine uniq hm zero _ nn_zero h (mem_zero.2 (ext' fun t => by simp))
theorem dbl_suc {n m : K} (hn : n ε NN) (hm : m ε NN) (h : Dbl (suc n) m) :
    ∃ m', m' ε NN ∧ Dbl n m' ∧ m = suc (suc m') := by
  obtain ⟨a, b, ha, hb, hd, h⟩ := h
  obtain ⟨a, x, ha', hx, rfl⟩ := mem_suc.1 ha
  obtain ⟨b, y, hb', hy, rfl⟩ := mem_suc.1 hb
  have h1 := hd x (by grind)
  have h2 := fun hh => hd y hh (by grind)
  obtain ⟨m1, hm1, rfl, h3⟩ := del_mem hm h (x := x) (by grind)
  obtain ⟨m2, hm2, rfl, h4⟩ := del_mem hm1 h3 (x := y) (by grind)
  refine ⟨m2, hm2, ⟨a, b, ha', hb', fun t ht hb => hd t (by grind) (by grind), ?_⟩, rfl⟩
  have : del (del (uni (ins a x) (ins b y)) x) y = uni a b := ext' fun t => by grind
  exact this ▸ h4
theorem Dbl.ne {n m : K} (h : Dbl n m) : ∃ c, c ε m := by
  obtain ⟨a, b, _, _, _, h⟩ := h; exact ⟨_, h⟩
theorem ne_of_suc {n : K} (h : ∃ c, c ε suc n) : ∃ c, c ε n := by
  obtain ⟨c, h⟩ := h; obtain ⟨b, x, hb, _⟩ := mem_suc.1 h; exact ⟨b, hb⟩
theorem suc_inj' {n m : K} (hn : n ε NN) (hm : m ε NN) (h : ∃ a, a ε suc n) (e : suc n = suc m) :
    n = m := h.elim fun _ h => suc_inj hn hm h e

theorem dbl_inj {n : K} (h : n ε NN) : ∀ k m, k ε NN → m ε NN → Dbl n m → Dbl k m → n = k := by
  refine ind 2 (p := fun n => ∀ k m, k ε NN → m ε NN → Dbl n m → Dbl k m → n = k) (by strat) ?_ ?_ h
  · intro k m hk hm h1 h2
    rcases nn_cases hk with rfl | ⟨k, hk', rfl⟩
    · rfl
    · obtain ⟨_, _, _, e⟩ := dbl_suc hk' hm h2
      exact absurd (e.symm.trans (dbl_zero hm h1)) suc_ne_zero
  · intro n hn ih k m hk hm h1 h2
    obtain ⟨m1, hm1, d1, e1⟩ := dbl_suc hn hm h1
    rcases nn_cases hk with rfl | ⟨k, hk', rfl⟩
    · exact absurd (e1.symm.trans (dbl_zero hm h2)) suc_ne_zero
    · obtain ⟨m2, hm2, d2, e2⟩ := dbl_suc hk' hm h2
      have ne := h1.ne
      rw [e1] at ne
      have e3 := suc_inj' (nn_suc hm1) (nn_suc hm2) ne (e1.symm.trans e2)
      have e4 := suc_inj' hm1 hm2 (ne_of_suc ne) e3
      subst e4; rw [ih k m1 hk' hm1 d1 d2]
theorem dbl_parity {n : K} (h : n ε NN) :
    ∀ k m, k ε NN → m ε NN → Dbl n (suc m) → Dbl k m → False := by
  refine ind 2 (p := fun n => ∀ k m, k ε NN → m ε NN → Dbl n (suc m) → Dbl k m → False)
    (by strat) ?_ ?_ h
  · intro k m hk hm h1 h2; exact suc_ne_zero (dbl_zero (nn_suc hm) h1)
  · intro n hn ih k m hk hm h1 h2
    obtain ⟨m1, hm1, d1, e1⟩ := dbl_suc hn (nn_suc hm) h1
    have e2 := suc_inj' hm (nn_suc hm1) h1.ne e1
    rcases nn_cases hk with rfl | ⟨k, hk', rfl⟩
    · exact suc_ne_zero (e2.symm.trans (dbl_zero hm h2))
    · obtain ⟨m2, hm2, d2, e3⟩ := dbl_suc hk' hm h2
      have ne := h2.ne; rw [e2] at ne
      have e4 := suc_inj' hm1 (nn_suc hm2) ne (e2.symm.trans e3)
      subst e4
      exact ih k m2 hk' hm2 d1 d2
theorem dbl_T {n m : K} (hn : n ε NN) (hm : m ε NN) (h : Dbl n m) : Dbl (T n) (T m) := by
  obtain ⟨a, b, ha, hb, hd, h⟩ := h
  refine ⟨usc a, usc b, (T_spec hn ha).2, (T_spec hn hb).2, ?_, ?_⟩
  · intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_usc.1 hx
    exact hd y hy (sing_mem_usc.1 hx')
  · rw [← usc_uni]; exact (T_spec hm h).2

/-! ### Comparison of finite sets -/
theorem pig {n : K} (h : n ε NN) : ∀ a b, a ε n → b ε n → Sub b a → Sub a b := by
  refine ind 2 (p := fun n => ∀ a b, a ε n → b ε n → Sub b a → Sub a b) (by strat) ?_ ?_ h
  · intro a b ha hb _; rw [mem_zero.1 ha, mem_zero.1 hb]; exact fun _ h => h
  · intro n hn ih a b ha hb hs
    obtain ⟨b, x, hb', hx, rfl⟩ := mem_suc.1 hb
    obtain ⟨m, hm, e, h1⟩ := del_mem (nn_suc hn) ha (hs x (by grind))
    have := suc_inj hn hm ha e; subst this
    have := ih _ b h1 hb' (fun t ht => by have := hs t; grind)
    intro t ht; have := this t; grind
theorem tr {m : K} (h : m ε NN) : ∀ b b' a n, b ε m → b' ε m → n ε NN → a ε n → Sub a b →
    ∃ a', a' ε n ∧ Sub a' b' := by
  refine ind 2 (p := fun m => ∀ b b' a n, b ε m → b' ε m → n ε NN → a ε n → Sub a b →
    ∃ a', a' ε n ∧ Sub a' b') (by strat) ?_ ?_ h
  · intro b b' a n hb hb' _ ha hs
    exact ⟨a, ha, by rw [mem_zero.1 hb', ← mem_zero.1 hb]; exact hs⟩
  · intro m hm ih b b' a n hb hb' hn ha hs
    obtain ⟨c, x, hc, hx, rfl⟩ := mem_suc.1 hb
    obtain ⟨c', x', hc', hx', rfl⟩ := mem_suc.1 hb'
    by_cases hxa : x ε a
    · obtain ⟨k, hk, rfl, h1⟩ := del_mem hn ha hxa
      obtain ⟨a', h2, h3⟩ := ih c c' _ k hc hc' hk h1 (fun t ht => by have := hs t; grind)
      exact ⟨ins a' x', ins_mem_suc h2 (fun h => hx' (h3 _ h)), fun t ht => by have := h3 t; grind⟩
    · obtain ⟨a', h2, h3⟩ := ih c c' a n hc hc' hn ha (fun t ht => by have := hs t; grind)
      exact ⟨a', h2, fun t ht => by have := h3 t; grind⟩

def Le (n m : K) : Prop := ∃ a b, a ε n ∧ b ε m ∧ Sub a b
theorem Def.leF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+2)) (h' : Fn Γ g (i+2)) :
    D Γ (fun e => Le (f e) (g e)) := by unfold Le; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.leF)

theorem le_refl {n a : K} (h : a ε n) : Le n n := ⟨a, a, h, h, fun _ h => h⟩
theorem le_trans {n m k : K} (hn : n ε NN) (hm : m ε NN) (h1 : Le n m) (h2 : Le m k) : Le n k := by
  obtain ⟨a, b, ha, hb, hs⟩ := h1
  obtain ⟨c, d, hc, hd, hs'⟩ := h2
  obtain ⟨a', h3, h4⟩ := tr hm b c a n hb hc hn ha hs
  exact ⟨a', d, h3, hd, fun t ht => hs' t (h4 t ht)⟩
theorem not_suc_le {n : K} (hn : n ε NN) : ¬ Le (suc n) n := fun ⟨a, b, ha, hb, hs⟩ => by
  obtain ⟨c, x, hc, hx, rfl⟩ := mem_suc.1 ha
  exact hx (pig hn b c hb hc (fun t ht => hs t (by grind)) x (hs x (by grind)))
theorem le_suc_cases {k n : K} (hk : k ε NN) (hn : n ε NN) (h : Le k (suc n)) :
    Le k n ∨ k = suc n := by
  obtain ⟨a, b, ha, hb, hs⟩ := h
  by_cases hh : ∃ y, y ε b ∧ ¬ y ε a
  · obtain ⟨y, hy, hy'⟩ := hh
    obtain ⟨m, hm, e, h1⟩ := del_mem (nn_suc hn) hb hy
    have := suc_inj hn hm hb e; subst this
    exact .inl ⟨a, _, ha, h1, fun t ht => by have := hs t; grind⟩
  · have : a = b := ext' fun t => ⟨hs t, fun h => Classical.byContradiction fun h' => hh ⟨t, h, h'⟩⟩
    subst this; exact .inr (uniq hk _ a (nn_suc hn) ha hb)
theorem le_suc {n m : K} (hn : n ε NN) (hm : m ε NN) (hs : ∃ c, c ε suc m) (h : Le n m) :
    Le n (suc m) := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨d, x, hd, hx, rfl⟩ := mem_suc.1 hc
  exact le_trans hn hm h ⟨d, _, hd, hc, fun t ht => by grind⟩
theorem le_of_suc {l n : K} (hl : l ε NN) (hn : n ε NN) (h : Le (suc l) (suc n)) : Le l n := by
  obtain ⟨a, b, ha, hb, hs⟩ := h
  obtain ⟨c, x, hc, hx, rfl⟩ := mem_suc.1 ha
  obtain ⟨m, hm, e, h1⟩ := del_mem (nn_suc hn) hb (hs x (by grind))
  have := suc_inj hn hm hb e; subst this
  exact ⟨c, _, hc, h1, fun t ht => by have := hs t; grind⟩
theorem le_zero {k : K} (hk : k ε NN) (h : Le k zero) : k = zero := by
  obtain ⟨a, b, ha, hb, hs⟩ := h
  rw [mem_zero.1 hb] at hs
  exact uniq hk zero a nn_zero ha (mem_zero.2 (ext' fun t => ⟨hs t, fun h => absurd h not_mem_emp⟩))

/-- Strong induction on inhabited numbers. -/
theorem sind (i : Nat) {p : K → Prop} (hp : D [i+2] (fun e => p e.1))
    (hs : ∀ k, k ε NN → (∃ c, c ε k) → (∀ l, l ε NN → Le (suc l) k → p l) → p k)
    {k : K} (h : k ε NN) (hc : ∃ c, c ε k) : p k := by
  have key : ∀ n : K, n ε NN → ((∃ c, c ε n) → ∀ k, k ε NN → Le k n → p k) := by
    intro n hn
    refine ind (i+2) (p := fun n => (∃ c, c ε n) → ∀ k, k ε NN → Le k n → p k) ?_ ?_ ?_ hn
    · refine Def.imp (by strat) (Def.all (i+2) (Def.imp (by strat) (Def.imp (by strat) ?_)))
      exact Def.wk1 _ hp
    · intro _ k hk hle
      rw [le_zero hk hle]
      refine hs _ nn_zero ⟨emp, mem_zero.2 rfl⟩ fun l hl hle => ?_
      exact absurd (le_zero (nn_suc hl) hle) suc_ne_zero
    · intro n hn ih hc k hk hle
      rcases le_suc_cases hk hn hle with h | rfl
      · exact ih (ne_of_suc hc) k hk h
      · exact hs _ hk hc fun l hl hle => ih (ne_of_suc hc) l hl (le_of_suc hl hn hle)
  obtain ⟨c, hc⟩ := hc
  exact key k h ⟨c, hc⟩ k h (le_refl hc)

/-- Every inhabited number is even or odd. -/
theorem dbl_total {m : K} (h : m ε NN) : (∃ c, c ε m) →
    ∃ k, k ε NN ∧ (Dbl k m ∨ ∃ m', m' ε NN ∧ m = suc m' ∧ Dbl k m') := by
  refine ind 2 (p := fun m => (∃ c, c ε m) →
    ∃ k, k ε NN ∧ (Dbl k m ∨ ∃ m', m' ε NN ∧ m = suc m' ∧ Dbl k m')) (by strat) ?_ ?_ h
  · intro _
    exact ⟨zero, nn_zero, .inl ⟨emp, emp, mem_zero.2 rfl, mem_zero.2 rfl, by simp,
      mem_zero.2 (ext' fun t => by simp)⟩⟩
  · intro m hm ih hc
    obtain ⟨k, hk, h | ⟨m', hm', rfl, a, b, ha, hb, hd, hu⟩⟩ := ih (ne_of_suc hc)
    · exact ⟨k, hk, .inr ⟨m, hm, rfl, h⟩⟩
    · obtain ⟨c, hc⟩ := hc
      -- two fresh elements exist
      have fresh : ∀ n d : K, n ε NN → d ε n → (∃ c, c ε suc n) → ∃ x, ¬ x ε d := by
        intro n d hn hd ⟨c, hc⟩
        obtain ⟨e, x, he, hx, rfl⟩ := mem_suc.1 hc
        refine Classical.byContradiction fun h => hx (pig hn d e hd he (fun t _ => ?_) x ?_)
        · exact Classical.byContradiction fun h' => h ⟨t, h'⟩
        · exact Classical.byContradiction fun h' => h ⟨x, h'⟩
      obtain ⟨x, hx⟩ := fresh m' _ hm' hu (ne_of_suc ⟨c, hc⟩)
      have h1 := ins_mem_suc hu hx
      obtain ⟨y, hy⟩ := fresh _ _ hm h1 ⟨c, hc⟩
      have h2 := ins_mem_suc h1 hy
      refine ⟨suc k, nn_suc hk, .inl ⟨ins a x, ins b y, ins_mem_suc ha (by grind),
        ins_mem_suc hb (by grind), fun t h1 h2 => ?_, ?_⟩⟩
      · have := hd t; grind
      · have : ins (ins (uni a b) x) y = uni (ins a x) (ins b y) := ext' fun t => by grind
        exact this ▸ h2
end IZ
