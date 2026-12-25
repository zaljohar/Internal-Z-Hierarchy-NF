/-
A type-level pair, and a membership on a model of `NF` whose sets are exactly the subsets of a
definable ideal.  There is no universal set; the integer-indexed tiers lie at the bottom.
-/
import InternalZ.Model
namespace IZ.Sm
universe u
variable {K : Type u} [M : NFM K]

/-! ### Quine's pair -/
/-- Replace each natural number in `u` by its successor. -/
noncomputable def sh (u : K) : K := mk fun m => (∃ n, n ε NN ∧ n ε u ∧ m = suc n) ∨ (¬ m ε NN ∧ m ε u)
theorem mem_sh {u m : K} : m ε sh u ↔ (∃ n, n ε NN ∧ n ε u ∧ m = suc n) ∨ (¬ m ε NN ∧ m ε u) :=
  mem_mk 2 (by strat) m
theorem Fn.sh {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+3)) : Fn Γ (fun e => sh (f e)) (i+3) := by
  unfold Sm.sh; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.sh)
theorem zero_sh {u : K} : ¬ zero ε sh u := fun h => by
  rcases mem_sh.1 h with ⟨n, _, _, e⟩ | ⟨h, _⟩
  · exact suc_ne_zero e.symm
  · exact h nn_zero
theorem sh_sub {u v : K} (h : ∀ m, m ε sh u → m ε sh v) {t : K} (ht : t ε u) : t ε v := by
  by_cases hn : t ε NN
  · rcases mem_sh.1 (h _ (mem_sh.2 (.inl ⟨t, hn, ht, rfl⟩))) with ⟨n, hn', hv, e⟩ | ⟨h, _⟩
    · rw [suc_inj_nn hn hn' e]; exact hv
    · exact absurd (nn_suc hn) h
  · rcases mem_sh.1 (h _ (mem_sh.2 (.inr ⟨hn, ht⟩))) with ⟨n, hn', _, e⟩ | ⟨_, h⟩
    · exact absurd (e ▸ nn_suc hn') hn
    · exact h
theorem sh_inj {u v : K} (h : sh u = sh v) : u = v :=
  ext' fun _ => ⟨sh_sub (h ▸ fun _ h => h), sh_sub (h ▸ fun _ h => h)⟩
theorem sh0_inj {u v : K} (h : ins (sh u) zero = ins (sh v) zero) : u = v := by
  refine sh_inj (ext' fun t => ?_)
  have h1 : t ε ins (sh u) zero ↔ t ε ins (sh v) zero := by rw [h]
  rw [mem_ins, mem_ins] at h1
  by_cases ht : t = zero
  · subst ht; exact ⟨fun h => absurd h zero_sh, fun h => absurd h zero_sh⟩
  · simpa [ht] using h1
theorem sh_ne {u v : K} : sh u ≠ ins (sh v) zero := fun h =>
  zero_sh (h ▸ mem_ins.2 (.inr rfl))

/-- The type-level pair. -/
noncomputable def qp (a b : K) : K :=
  mk fun p => (∃ u, u ε a ∧ p = sh u) ∨ ∃ u, u ε b ∧ p = ins (sh u) zero
theorem mem_qp {a b p : K} : p ε qp a b ↔ (∃ u, u ε a ∧ p = sh u) ∨ ∃ u, u ε b ∧ p = ins (sh u) zero :=
  mem_mk 3 (by strat) p
theorem Fn.qp {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+4)) (h' : Fn Γ g (i+4)) :
    Fn Γ (fun e => qp (f e) (g e)) (i+4) := by unfold Sm.qp; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.qp)
theorem qp_inj {a b c d : K} (h : qp a b = qp c d) : a = c ∧ b = d := by
  have h1 : ∀ a b u : K, sh u ε qp a b ↔ u ε a := fun a b u => by
    rw [mem_qp]; constructor
    · rintro (⟨v, hv, e⟩ | ⟨v, _, e⟩)
      · rw [sh_inj e]; exact hv
      · exact absurd e sh_ne
    · exact fun h => .inl ⟨u, h, rfl⟩
  have h2 : ∀ a b u : K, ins (sh u) zero ε qp a b ↔ u ε b := fun a b u => by
    rw [mem_qp]; constructor
    · rintro (⟨v, _, e⟩ | ⟨v, hv, e⟩)
      · exact absurd e.symm sh_ne
      · rw [sh0_inj e]; exact hv
    · exact fun h => .inr ⟨u, h, rfl⟩
  exact ⟨ext' fun u => by rw [← h1 a b, h, h1], ext' fun u => by rw [← h2 a b, h, h2]⟩

/-! ### Objects -/
noncomputable def tt (x z : K) : K := qp emp (qp x z)
noncomputable def bb (z : K) : K := qp univ (qp z z)
noncomputable def ob (x n : K) : K := qp cE (qp x n)
theorem Fn.tt {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+4)) (h' : Fn Γ g (i+4)) :
    Fn Γ (fun e => tt (f e) (g e)) (i+4) := by unfold Sm.tt; strat
theorem Fn.bb {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+4)) :
    Fn Γ (fun e => bb (f e)) (i+4) := by unfold Sm.bb; strat
theorem Fn.ob {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+4)) (h' : Fn Γ g (i+4)) :
    Fn Γ (fun e => ob (f e) (g e)) (i+4) := by unfold Sm.ob; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.tt)
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.bb)
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.ob)
theorem tt_inj {x z x' z' : K} (h : tt x z = tt x' z') : x = x' ∧ z = z' := qp_inj (qp_inj h).2
theorem bb_inj {z z' : K} (h : bb z = bb z') : z = z' := (qp_inj (qp_inj h).2).1
theorem ob_inj {x n x' n' : K} (h : ob x n = ob x' n') : x = x' ∧ n = n' := qp_inj (qp_inj h).2
theorem tt_ne_bb {x z z' : K} : tt x z ≠ bb z' := fun h => emp_ne_univ (qp_inj h).1
theorem tt_ne_ob {x z y n : K} : tt x z ≠ ob y n := fun h => emp_ne_cE (qp_inj h).1
theorem bb_ne_ob {z y n : K} : bb z ≠ ob y n := fun h => univ_ne_cE (qp_inj h).1

/-- Base objects: tier objects and indices. -/
def inD (v : K) : Prop := (∃ x z, ZZ z ∧ v = tt x z) ∨ ∃ z, ZZ z ∧ v = bb z
theorem Def.inDF {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+4)) : D Γ (fun e => inD (f e)) := by
  unfold inD; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.inDF)
theorem ob_not_D {x n : K} : ¬ inD (ob x n) := by
  rintro (⟨_, _, _, e⟩ | ⟨_, _, e⟩)
  · exact tt_ne_ob e.symm
  · exact bb_ne_ob e.symm

/-- The object `v` has label at most `m`. -/
def Lb (v m : K) : Prop := inD v ∨ ∃ x n, n ε NN ∧ Le n m ∧ v = ob x n
theorem Def.lbF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+4)) (h' : Fn Γ g (i+4)) :
    D Γ (fun e => Lb (f e) (g e)) := by unfold Lb; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.lbF)
def Obj (v : K) : Prop := inD v ∨ ∃ x n, n ε NN ∧ v = ob x n
theorem Def.objF {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+4)) : D Γ (fun e => Obj (f e)) := by
  unfold Obj; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.objF)
theorem Lb.obj {v m : K} (h : Lb v m) : Obj v := by
  rcases h with h | ⟨x, n, hn, _, e⟩
  · exact .inl h
  · exact .inr ⟨x, n, hn, e⟩
theorem Obj.lb {v : K} (h : Obj v) : ∃ m, m ε NN ∧ Lb v m := by
  rcases h with h | ⟨x, n, hn, e⟩
  · exact ⟨zero, nn_zero, .inl h⟩
  · exact ⟨n, hn, .inr ⟨x, n, hn, le_rfl hn, e⟩⟩
theorem lb_ob {x n m : K} (h : Lb (ob x n) m) : Le n m := by
  rcases h with h | ⟨x', n', _, h, e⟩
  · exact absurd h ob_not_D
  · rw [(ob_inj e).2]; exact h
theorem Lb.mono {v m k : K} (hm : m ε NN) (h : Lb v m) (h' : Le m k) : Lb v k := by
  rcases h with h | ⟨x, n, hn, h, e⟩
  · exact .inl h
  · exact .inr ⟨x, n, hn, le_trans hn hm h h', e⟩
theorem le_antisymm {m n : K} (hm : m ε NN) (hn : n ε NN) (h : Le m n) (h' : Le n m) : m = n := by
  rcases le_lt hm hn h with h | h
  · exact h
  · exact absurd (le_trans (nn_suc hm) hn h h') (not_suc_le hm)
theorem le_max {m n : K} (hm : m ε NN) (hn : n ε NN) : ∃ k, k ε NN ∧ Le m k ∧ Le n k := by
  rcases le_total hm n hn with h | h
  · exact ⟨n, hn, h, le_rfl hn⟩
  · exact ⟨m, hm, le_rfl hm, le_trans hn (nn_suc hn) (le_suc' hn hn (le_rfl hn)) h⟩

/-- `m` is the least bound for the labels of the elements of `Y`. -/
def Fb (Y m : K) : Prop := m ε NN ∧ (∀ u, u ε Y → Lb u m) ∧
  ∀ k, k ε NN → (∀ u, u ε Y → Lb u k) → Le m k
theorem Def.fbF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+5)) (h' : Fn Γ g (i+4)) :
    D Γ (fun e => Fb (f e) (g e)) := by unfold Fb; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.fbF)
theorem fb_uniq {Y m k : K} (h : Fb Y m) (h' : Fb Y k) : m = k :=
  le_antisymm h.1 h'.1 (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)
theorem fb_ex {Y m : K} (hm : m ε NN) (h : ∀ u, u ε Y → Lb u m) : ∃ k, Fb Y k := by
  have : ∀ n : K, n ε NN → (∃ k, Fb Y k) ∨ ∀ k, k ε NN → (∀ u, u ε Y → Lb u k) → Le n k := by
    intro n hn
    refine ind 4 (p := fun n => (∃ k, Fb Y k) ∨ ∀ k, k ε NN → (∀ u, u ε Y → Lb u k) → Le n k)
      (by strat) ?_ ?_ hn
    · refine .inr fun k hk _ => ?_
      rcases le_total nn_zero k hk with h | h
      · exact h
      · exact absurd (le_zero (nn_suc hk) h) suc_ne_zero
    · rintro n hn (h | h)
      · exact .inl h
      · by_cases hb : ∀ u, u ε Y → Lb u n
        · exact .inl ⟨n, hn, hb, h⟩
        · refine .inr fun k hk hu => ?_
          rcases le_lt hn hk (h k hk hu) with rfl | h'
          · exact absurd hu hb
          · exact h'
  rcases this _ (nn_suc hm) with h' | h'
  · exact h'
  · exact absurd (h' m hm h) (not_suc_le hm)

noncomputable def z0 : K := pos zero
noncomputable def z1 : K := neg zero
theorem zz0 : ZZ (z0 : K) := ⟨_, nn_zero, .inl rfl⟩
theorem zz1 : ZZ (z1 : K) := ⟨_, nn_zero, .inr rfl⟩
theorem z01 : (z0 : K) ≠ z1 := pos_ne_neg

noncomputable def im (x z : K) : K := mk fun y => ∃ u, u ε x ∧ y = tt u z
theorem mem_im {x z y : K} : y ε im x z ↔ ∃ u, u ε x ∧ y = tt u z := mem_mk 4 (by strat) y
theorem Fn.im {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+5)) (h' : Fn Γ g (i+4)) :
    Fn Γ (fun e => im (f e) (g e)) (i+5) := by unfold Sm.im; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.im)

/-- Nonempty extensions of base objects. -/
def Dx (Y : K) : Prop := (∃ z, ZZ z ∧ Y = sing (bb z)) ∨ ∃ x z, ZZ z ∧ NEm x ∧ Y = im x z
theorem Def.dxF {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+5)) : D Γ (fun e => Dx (f e)) := by
  unfold Dx; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.dxF)

/-- An injective code of `v` by a set of objects that is not in the range of `Dx`. -/
noncomputable def cs (v c : K) : K :=
  mk fun u => (∃ w, w ε v ∧ u = tt w z0) ∨ u = bb z0 ∨ u = bb z1 ∨ u = c
theorem mem_cs {v c u : K} : u ε cs v c ↔ (∃ w, w ε v ∧ u = tt w z0) ∨ u = bb z0 ∨ u = bb z1 ∨ u = c :=
  mem_mk 4 (by strat) u
theorem Fn.cs {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+5)) (h' : Fn Γ g (i+4)) :
    Fn Γ (fun e => cs (f e) (g e)) (i+5) := by unfold Sm.cs; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.cs)
theorem cs_dx {v c : K} : ¬ Dx (cs v c) := by
  have h0 : bb z0 ε cs v c := mem_cs.2 (.inr (.inl rfl))
  have h1 : bb z1 ε cs v c := mem_cs.2 (.inr (.inr (.inl rfl)))
  rintro (⟨z, _, e⟩ | ⟨x, z, _, _, e⟩)
  · rw [e, mem_sing] at h0 h1
    exact z01 ((bb_inj h0).trans (bb_inj h1).symm)
  · rw [e] at h0
    obtain ⟨_, _, e⟩ := mem_im.1 h0
    exact tt_ne_bb e.symm
theorem cs_inj {v c v' c' : K} (hc : ∀ x z, c ≠ tt x z) (hc' : ∀ x z, c' ≠ tt x z)
    (h : cs v c = cs v' c') : v = v' := by
  have key : ∀ v c w : K, (∀ x z, c ≠ tt x z) → (tt w z0 ε cs v c ↔ w ε v) := fun v c w hc => by
    rw [mem_cs]; constructor
    · rintro (⟨w', hw, e⟩ | e | e | e)
      · rw [(tt_inj e).1]; exact hw
      · exact absurd e tt_ne_bb
      · exact absurd e tt_ne_bb
      · exact absurd e.symm (hc _ _)
    · exact fun h => .inl ⟨w, h, rfl⟩
  exact ext' fun w => by rw [← key v c w hc, h, key v' c' w hc']

/-- The auxiliary injection of labelled objects into sets of objects: `f(ob(x, T m))`. -/
noncomputable def fo (x m : K) : K := cs (ob x (T m)) (ob emp m)
theorem Fn.fo {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+5)) (h' : Fn Γ g (i+4)) :
    Fn Γ (fun e => fo (f e) (g e)) (i+5) := by unfold Sm.fo; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.fo)
theorem fo_inj {x m x' m' : K} (hm : m ε NN) (hm' : m' ε NN) (h : fo x m = fo x' m') :
    x = x' ∧ m = m' := by
  have := ob_inj (cs_inj (fun _ _ e => tt_ne_ob e.symm) (fun _ _ e => tt_ne_ob e.symm) h)
  exact ⟨this.1, T_inj hm m' hm' this.2⟩
theorem fo_fb {x m : K} (hm : m ε NN) : Fb (fo x m) m := by
  refine ⟨hm, fun u hu => ?_, fun k _ h => ?_⟩
  · rcases mem_cs.1 hu with ⟨w, _, rfl⟩ | rfl | rfl | rfl
    · exact .inl (.inl ⟨_, _, zz0, rfl⟩)
    · exact .inl (.inr ⟨_, zz0, rfl⟩)
    · exact .inl (.inr ⟨_, zz1, rfl⟩)
    · exact .inr ⟨_, _, hm, le_rfl hm, rfl⟩
  · exact lb_ob (h _ (mem_cs.2 (.inr (.inr (.inr rfl)))))

/-- `x` itself is an admissible extension for `ob(x, T m)`. -/
def Rk (x m : K) : Prop := ¬ Dx x ∧ Fb x m
theorem Def.rkF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+5)) (h' : Fn Γ g (i+4)) :
    D Γ (fun e => Rk (f e) (g e)) := by unfold Rk; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.rkF)
/-- The closure used in the Cantor-Bernstein argument. -/
def Cc (v : K) : Prop := ∀ A, (∀ x m, m ε NN → ¬ Rk x m → ob x (T m) ε A) →
  (∀ x m, m ε NN → ob x (T m) ε A → ob (fo x m) (T m) ε A) → v ε A
theorem Def.ccF {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+5)) : D Γ (fun e => Cc (f e)) := by
  unfold Cc; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.ccF)
theorem cc_base {x m : K} (hm : m ε NN) (h : ¬ Cc (ob x (T m))) : Rk x m :=
  Classical.byContradiction fun h' => h fun _ h1 _ => h1 x m hm h'
theorem cc_step {x m : K} (hm : m ε NN) (h : Cc (ob x (T m))) : Cc (ob (fo x m) (T m)) :=
  fun A h1 h2 => h2 x m hm (h A h1 h2)
theorem cc_inv {x m : K} (hm : m ε NN) (h : Cc (ob x (T m))) (hr : Rk x m) :
    ∃ y, Cc (ob y (T m)) ∧ x = fo y m := by
  refine Classical.byContradiction fun hn => ?_
  let A : K := mk fun v => Cc v ∧ v ≠ ob x (T m)
  have hA : ∀ v, v ε A ↔ Cc v ∧ v ≠ ob x (T m) := mem_mk 5 (by strat)
  refine ((hA _).1 (h A (fun y k hk hy => (hA _).2 ⟨fun _ h1 _ => h1 y k hk hy, fun e => ?_⟩)
    (fun y k hk hy => (hA _).2 ⟨cc_step hk ((hA _).1 hy).1, fun e => ?_⟩))).2 rfl
  · obtain ⟨rfl, e'⟩ := ob_inj e
    rw [T_inj hk m hm e'] at hy; exact hy hr
  · obtain ⟨e1, e⟩ := ob_inj e
    have := T_inj hk m hm e; subst this
    exact hn ⟨y, ((hA _).1 hy).1, e1.symm⟩

/-! ### The new membership -/
def mS (u v : K) : Prop :=
  (∃ x z z' w, Sr z z' ∧ v = tt x z' ∧ w ε x ∧ u = tt w z) ∨
  (∃ z z', Sr z z' ∧ v = bb z' ∧ u = bb z) ∨
  ∃ x m, m ε NN ∧ v = ob x (T m) ∧ ((Cc v ∧ u ε fo x m) ∨ (¬ Cc v ∧ u ε x))
theorem Def.mSF {Γ i} {f h : Env K Γ → K} (h1 : Fn Γ f (i+4)) (h2 : Fn Γ h (i+5)) :
    D Γ (fun e => mS (f e) (h e)) := by unfold mS; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.mSF)

theorem mS_tt {u x z z' : K} (h : Sr z z') : mS u (tt x z') ↔ ∃ w, w ε x ∧ u = tt w z := by
  constructor
  · rintro (⟨x1, a, b, w, h1, e, hw, rfl⟩ | ⟨a, b, _, e, _⟩ | ⟨_, _, _, e, _⟩)
    · obtain ⟨rfl, rfl⟩ := tt_inj e; rw [sr_inj h h1]; exact ⟨w, hw, rfl⟩
    · exact absurd e tt_ne_bb
    · exact absurd e tt_ne_ob
  · rintro ⟨w, hw, rfl⟩; exact .inl ⟨x, z, z', w, h, rfl, hw, rfl⟩
theorem mS_bb {u z z' : K} (h : Sr z z') : mS u (bb z') ↔ u = bb z := by
  constructor
  · rintro (⟨x1, a, b, w, h1, e, hw, rfl⟩ | ⟨a, b, h1, e, rfl⟩ | ⟨_, _, _, e, _⟩)
    · exact absurd e.symm tt_ne_bb
    · rw [← bb_inj e] at h1; rw [sr_inj h h1]
    · exact absurd e bb_ne_ob
  · rintro rfl; exact .inr (.inl ⟨z, z', h, rfl, rfl⟩)
theorem mS_ob {u x m : K} (hm : m ε NN) :
    mS u (ob x (T m)) ↔ (Cc (ob x (T m)) ∧ u ε fo x m) ∨ (¬ Cc (ob x (T m)) ∧ u ε x) := by
  constructor
  · rintro (⟨x1, a, b, w, h1, e, hw, rfl⟩ | ⟨a, b, h1, e, rfl⟩ | ⟨y, k, hk, e, h⟩)
    · exact absurd e.symm tt_ne_ob
    · exact absurd e.symm bb_ne_ob
    · obtain ⟨rfl, e'⟩ := ob_inj e; rw [T_inj hm k hk e'] at h ⊢; exact h
  · exact fun h => .inr (.inr ⟨x, m, hm, rfl, h⟩)

/-- The extension of `ob(x, T m)`. -/
theorem ob_ext {x m : K} (hm : m ε NN) : ∃ Y, (∀ u, mS u (ob x (T m)) ↔ u ε Y) ∧ Rk Y m := by
  by_cases h : Cc (ob x (T m))
  · exact ⟨fo x m, fun u => (mS_ob hm).trans (by simp [h]), cs_dx, fo_fb hm⟩
  · exact ⟨x, fun u => (mS_ob hm).trans (by simp [h]), cc_base hm h⟩

/-- `v` is a labelled object. -/
def Ob (v : K) : Prop := ∃ x m, m ε NN ∧ v = ob x (T m)
theorem Def.obF {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+5)) : D Γ (fun e => Ob (f e)) := by
  unfold Ob; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.obF)
theorem Obj.cases {v : K} (h : Obj v) : inD v ∨ Ob v := by
  rcases h with h | ⟨x, n, hn, rfl⟩
  · exact .inl h
  · obtain ⟨m, hm, rfl⟩ := T_surj hn; exact .inr ⟨x, m, hm, rfl⟩
theorem Ob.obj {v : K} : Ob v → Obj v := fun ⟨x, _, hm, e⟩ => .inr ⟨x, _, T_nn hm, e⟩

theorem ob_ob {v v' : K} (h : Ob v) (h' : Ob v') (e : ∀ u, mS u v ↔ mS u v') : v = v' := by
  obtain ⟨x, m, hm, rfl⟩ := h
  obtain ⟨y, k, hk, rfl⟩ := h'
  obtain ⟨Y, h1, h2⟩ := ob_ext (x := x) hm
  obtain ⟨Y', h1', h2'⟩ := ob_ext (x := y) hk
  have hY : Y = Y' := ext' fun u => by rw [← h1, e, h1']
  subst hY
  have := fb_uniq h2.2 h2'.2; subst this
  have h3 : ∀ x : K, Cc (ob x (T m)) → (∀ u, mS u (ob x (T m)) ↔ u ε Y) → Y = fo x m := fun x h h' =>
    ext' fun u => by rw [← h', mS_ob hm]; simp [h]
  have h4 : ∀ x : K, ¬ Cc (ob x (T m)) → (∀ u, mS u (ob x (T m)) ↔ u ε Y) → Y = x := fun x h h' =>
    ext' fun u => by rw [← h', mS_ob hm]; simp [h]
  by_cases a : Cc (ob x (T m)) <;> by_cases b : Cc (ob y (T m))
  · rw [(fo_inj hm hm ((h3 x a h1).symm.trans (h3 y b h1'))).1]
  · have := cc_step hm a
    rw [← h3 x a h1, h4 y b h1'] at this; exact absurd this b
  · have := cc_step hm b
    rw [← h3 y b h1', h4 x a h1] at this; exact absurd this a
  · rw [← h4 x a h1, ← h4 y b h1']

/-- Extensions of base objects are empty or satisfy `Dx`. -/
theorem D_ext {v : K} (h : inD v) : ∃ Y, (∀ u, mS u v ↔ u ε Y) ∧ (NEm Y → Dx Y) := by
  rcases h with ⟨x, z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> obtain ⟨w, hw⟩ := sr_ex' hz
  · refine ⟨im x w, fun u => (mS_tt hw).trans mem_im.symm, fun ⟨u, hu⟩ => ?_⟩
    obtain ⟨t, ht, _⟩ := mem_im.1 hu
    exact .inr ⟨x, w, (sr_zz hw).1, ⟨t, ht⟩, rfl⟩
  · exact ⟨sing (bb w), fun u => (mS_bb hw).trans mem_sing.symm, fun _ => .inl ⟨w, (sr_zz hw).1, rfl⟩⟩
theorem D_ob {v v' : K} (h : inD v) (h' : Ob v') (e : ∀ u, mS u v ↔ mS u v') : ¬ ∃ u, mS u v := by
  rintro ⟨u, hu⟩
  obtain ⟨Y, h1, h2⟩ := D_ext h
  obtain ⟨x, m, hm, rfl⟩ := h'
  obtain ⟨Y', h1', h2'⟩ := ob_ext (x := x) hm
  have hY : Y = Y' := ext' fun u => by rw [← h1, e, h1']
  exact h2'.1 (hY ▸ h2 ⟨u, (h1 u).1 hu⟩)
theorem D_D {v v' : K} (h : inD v) (h' : inD v') (e : ∀ u, mS u v ↔ mS u v') (hn : ∃ u, mS u v) :
    v = v' := by
  obtain ⟨u, hu⟩ := hn
  have hu' := (e u).1 hu
  rcases h with ⟨x, z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> obtain ⟨w, hw⟩ := sr_ex' hz <;>
  rcases h' with ⟨x', z', hz', rfl⟩ | ⟨z', hz', rfl⟩ <;> obtain ⟨w', hw'⟩ := sr_ex' hz'
  · obtain ⟨t, ht, rfl⟩ := (mS_tt hw).1 hu
    obtain ⟨t', _, e'⟩ := (mS_tt hw').1 hu'
    have := (tt_inj e').2; subst this
    rw [sr_fun hw hw']
    congr 1
    refine ext' fun t => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨s, hs, e'⟩ := (mS_tt hw').1 ((e _).1 ((mS_tt hw).2 ⟨t, h, rfl⟩))
      rw [(tt_inj e').1]; exact hs
    · obtain ⟨s, hs, e'⟩ := (mS_tt hw).1 ((e _).2 ((mS_tt hw').2 ⟨t, h, rfl⟩))
      rw [(tt_inj e').1]; exact hs
  · obtain ⟨t, ht, rfl⟩ := (mS_tt hw).1 hu
    exact absurd ((mS_bb hw').1 hu') tt_ne_bb
  · obtain ⟨t, ht, rfl⟩ := (mS_tt hw').1 hu'
    exact absurd ((mS_bb hw).1 hu) tt_ne_bb
  · have := (mS_bb hw).1 hu; subst this
    have := bb_inj ((mS_bb hw').1 hu'); subst this
    rw [sr_fun hw hw']

/-- Sets: labelled objects and nonempty objects. -/
def St (v : K) : Prop := Ob v ∨ ∃ u, mS u v
/-- Extensionality. -/
theorem st_ext {v v' : K} (o : Obj v) (o' : Obj v') (h : St v) (h' : St v')
    (e : ∀ u, mS u v ↔ mS u v') : v = v' := by
  have h1 : (∃ u, mS u v) ∨ (Ob v ∧ Ob v') := by
    rcases h with h | h
    · rcases h' with h' | ⟨u, hu⟩
      · exact .inr ⟨h, h'⟩
      · exact .inl ⟨u, (e u).2 hu⟩
    · exact .inl h
  rcases h1 with hn | ⟨a, b⟩
  · have hn' : ∃ u, mS u v' := hn.imp fun u hu => (e u).1 hu
    rcases o.cases with a | a <;> rcases o'.cases with b | b
    · exact D_D a b e hn
    · exact absurd hn (D_ob a b e)
    · exact absurd hn' (D_ob b a fun u => (e u).symm)
    · exact ob_ob a b e
  · exact ob_ob a b e

/-- Members have bounded labels. -/
theorem mS_lb {u v m : K} (hm : m ε NN) (h : Lb v (T m)) (hu : mS u v) : Lb u m := by
  rcases h with h | ⟨x, n, hn, h, rfl⟩
  · rcases h with ⟨x, z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> obtain ⟨w, hw⟩ := sr_ex' hz
    · obtain ⟨t, _, rfl⟩ := (mS_tt hw).1 hu
      exact .inl (.inl ⟨_, _, (sr_zz hw).1, rfl⟩)
    · rw [(mS_bb hw).1 hu]; exact .inl (.inr ⟨_, (sr_zz hw).1, rfl⟩)
  · obtain ⟨k, hk, rfl⟩ := T_surj hn
    obtain ⟨Y, h1, h2⟩ := ob_ext (x := x) hk
    exact (h2.2.2.1 u ((h1 u).1 hu)).mono hk (T_refl hk hm h)
theorem mS_D {u v : K} (h : inD v) (hu : mS u v) : inD u := by
  rcases h with ⟨x, z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> obtain ⟨w, hw⟩ := sr_ex' hz
  · obtain ⟨t, _, rfl⟩ := (mS_tt hw).1 hu; exact .inl ⟨_, _, (sr_zz hw).1, rfl⟩
  · rw [(mS_bb hw).1 hu]; exact .inr ⟨_, (sr_zz hw).1, rfl⟩
theorem mS_obj {u v : K} (h : Obj v) (hu : mS u v) : Obj u := by
  obtain ⟨n, hn, h⟩ := h.lb
  obtain ⟨m, hm, rfl⟩ := T_surj hn
  exact (mS_lb hm h hu).obj
theorem mS_obj' {u v : K} (hu : mS u v) : Obj v := by
  rcases hu with ⟨x, z, z', w, h, rfl, _⟩ | ⟨z, z', h, rfl, _⟩ | ⟨x, m, hm, rfl, _⟩
  · exact .inl (.inl ⟨_, _, (sr_zz h).2, rfl⟩)
  · exact .inl (.inr ⟨_, (sr_zz h).2, rfl⟩)
  · exact .inr ⟨x, _, T_nn hm, rfl⟩
/-- An object whose members have labels at most `m` has label at most `T m`. -/
theorem lb_of {v m : K} (hv : Obj v) (h : ∀ u, mS u v → Lb u m) (hm : m ε NN) : Lb v (T m) := by
  rcases hv.cases with h' | ⟨x, k, hk, rfl⟩
  · exact .inl h'
  · obtain ⟨Y, h1, h2⟩ := ob_ext (x := x) hk
    exact .inr ⟨x, _, T_nn hk, T_mono hk hm (h2.2.2.2 m hm fun u hu => h u ((h1 u).2 hu)), rfl⟩

/-- Every set of objects with bounded labels is an extension. -/
theorem code {Y m : K} (hm : m ε NN) (h : ∀ u, u ε Y → Lb u m) :
    ∃ v, Obj v ∧ St v ∧ ∀ u, mS u v ↔ u ε Y := by
  by_cases hd : Dx Y
  · rcases hd with ⟨z, hz, rfl⟩ | ⟨x, z, hz, ⟨t, ht⟩, rfl⟩ <;> obtain ⟨z', hz'⟩ := sr_ex hz
    · exact ⟨bb z', .inl (.inr ⟨_, (sr_zz hz').2, rfl⟩), .inr ⟨_, (mS_bb hz').2 rfl⟩,
        fun u => (mS_bb hz').trans mem_sing.symm⟩
    · exact ⟨tt x z', .inl (.inl ⟨_, _, (sr_zz hz').2, rfl⟩), .inr ⟨_, (mS_tt hz').2 ⟨t, ht, rfl⟩⟩,
        fun u => (mS_tt hz').trans mem_im.symm⟩
  · obtain ⟨k, hk⟩ := fb_ex hm h
    have hn := hk.1
    by_cases hc : Cc (ob Y (T k))
    · obtain ⟨y, hy, e⟩ := cc_inv hn hc ⟨hd, hk⟩
      refine ⟨_, Ob.obj ⟨y, k, hn, rfl⟩, .inl ⟨y, k, hn, rfl⟩, fun u => ?_⟩
      rw [mS_ob hn, ← e]; simp [hy]
    · refine ⟨_, Ob.obj ⟨Y, k, hn, rfl⟩, .inl ⟨Y, k, hn, rfl⟩, fun u => ?_⟩
      rw [mS_ob hn]; simp [hc]
end IZ.Sm
