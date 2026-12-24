/-
Every model of `NF` carries a model of `H_Z` on the same universe.
-/
import InternalZ.Membership
import InternalZ.Theory
namespace IZ
universe u
variable {K : Type u} [M : NFM K]

/-- The new membership. -/
def memS (u v : K) : Prop := u ε g v
theorem Def.memSF {Γ i} {f h : Env K Γ → K} (h1 : Fn Γ f (i+9)) (h2 : Fn Γ h (i+10)) :
    D Γ (fun e => memS (f e) (h e)) := by
  have : Fn Γ (fun e => g (h e)) (i+10) := Fn.g (i := i+1) h2
  unfold memS; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.memSF)

/-- Satisfaction of a stratified formula for the new membership is definable. -/
theorem sat_def (φ : Fm) : ∀ (σ : Nat → Nat), φ.StratN σ → ∀ (Γ : List Nat) (ρ : Nat → Env K Γ → K),
    (∀ n, Fn Γ (ρ n) (σ n + 9)) → D Γ (fun e => φ.sat memS (fun n => ρ n e)) := by
  induction φ with
  | mem i j =>
    intro σ h Γ ρ hρ
    simp only [Fm.StratN] at h
    have h2 := hρ j; rw [h] at h2
    exact Def.memSF (i := σ i) (hρ i) (by rw [show σ i + 10 = σ i + 1 + 9 by omega]; exact h2)
  | eq i j =>
    intro σ h Γ ρ hρ
    simp only [Fm.StratN] at h
    have h2 := hρ j; rw [← h] at h2
    exact Def.eqF (hρ i) h2
  | fls => intro σ _ Γ ρ _; exact Def.fls
  | imp p q hp hq => intro σ h Γ ρ hρ; exact (hp σ h.1 Γ ρ hρ).imp (hq σ h.2 Γ ρ hρ)
  | all i p hp =>
    intro σ ⟨k, h⟩ Γ ρ hρ
    refine Def.all (k+9) (q := fun x e => p.sat memS (upd (fun n => ρ n e) i x)) ?_
    have := hp _ h ((k+9) :: Γ) (fun n e => if n = i then e.1 else ρ n e.2) (fun n => by
      by_cases hn : n = i
      · simp only [hn, ite_true, upd]; exact Fn.v0
      · simp only [hn, ite_false, upd]; exact (hρ n).vs)
    exact this

/-- The code of the set `Y`. -/
noncomputable def gi (Y : K) : K :=
  open Classical in if Y = emp then emp else (g_surj Y).choose
theorem g_gi (Y : K) : g (gi Y) = Y := by
  unfold gi; split
  · rename_i h; rw [h, g_emp]
  · exact (g_surj Y).choose_spec
theorem Fn.gi {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+9)) : Fn Γ (fun e => gi (f e)) (i+9) := by
  have h1 : D ((i+9) :: Γ) (fun e => IZ.g e.1 = f e.2 ∧ (f e.2 = emp → e.1 = emp)) := by strat
  refine h1.congr fun e => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
  · show e.1 = IZ.gi (f e.2)
    by_cases he : f e.2 = emp
    · rw [h2 he, he]; simp [IZ.gi]
    · refine g_inj ?_ (h1.trans (g_gi _).symm)
      rw [h1]; exact Classical.byContradiction fun hh => he (not_nem hh)
  · rw [h]; exact ⟨g_gi _, fun he => by simp [IZ.gi, he]⟩
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.gi)

theorem mem_gi {x Y : K} : memS x (gi Y) ↔ x ε Y := by unfold memS; rw [g_gi]

/-- The tier `{t(x, z) : x ∈ V}`. -/
noncomputable def tau (z : K) : K := gi (mk fun y => ∃ x, y = tt x z)
theorem Fn.tau {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+4)) : Fn Γ (fun e => tau (f e)) (i+9) := by
  unfold IZ.tau; refine Fn.gi (i := i) (Fn.mk ?_); strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.tau)
theorem mem_tau {y z : K} : memS y (tau z) ↔ ∃ x, y = tt x z :=
  mem_gi.trans (mem_mk 4 (by strat) y)

/-- Kuratowski pairs for the new membership. -/
def OP (p a b : K) : Prop :=
  ∀ z, memS z p ↔ (∀ w, memS w z ↔ w = a) ∨ (∀ w, memS w z ↔ w = a ∨ w = b)
theorem Def.opF {Γ i} {f h k : Env K Γ → K} (h1 : Fn Γ f (i+11)) (h2 : Fn Γ h (i+9))
    (h3 : Fn Γ k (i+9)) : D Γ (fun e => OP (f e) (h e) (k e)) := by unfold OP; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.opF)

noncomputable def JJ : K := gi (mk fun b => ∃ z, ZZ z ∧ b = bb z)
noncomputable def PP : K := gi (mk fun p => ∃ z z', Sr z z' ∧ OP p (bb z') (tau z))
noncomputable def ee : K := gi (mk fun p => ∃ z, ZZ z ∧ OP p (bb z) (tt emp z))
theorem mem_JJ {b : K} : memS b JJ ↔ ∃ z, ZZ z ∧ b = bb z := mem_gi.trans (mem_mk 8 (by strat) b)
theorem mem_PP {p : K} : memS p PP ↔ ∃ z z', Sr z z' ∧ OP p (bb z') (tau z) :=
  mem_gi.trans (mem_mk 11 (by strat) p)
theorem mem_ee {p : K} : memS p ee ↔ ∃ z, ZZ z ∧ OP p (bb z) (tt emp z) :=
  mem_gi.trans (mem_mk 11 (by strat) p)

/-- The coherent shift. -/
noncomputable def FF (v : K) : K :=
  open Classical in
  if h : ∃ x z z', Sr z z' ∧ v = tt x z then tt h.choose h.choose_spec.choose_spec.choose else v
theorem FF_tt {x z z' : K} (h : Sr z z') : FF (tt x z) = tt x z' := by
  have hh : ∃ x' w w', Sr w w' ∧ tt x z = tt x' w := ⟨x, z, z', h, rfl⟩
  have key : ∀ a b c, Sr b c → tt x z = tt a b → tt a c = tt x z' := fun a b c h1 h2 => by
    obtain ⟨rfl, rfl⟩ := tt_inj h2
    rw [sr_fun h h1]
  unfold FF; rw [dite_eq_left hh]
  exact key _ _ _ hh.choose_spec.choose_spec.choose_spec.1
    hh.choose_spec.choose_spec.choose_spec.2

/-- The structure. -/
noncomputable def str (K : Type u) [NFM K] : Str K where
  mem := memS
  emp := emp
  J := JJ
  P := PP
  e := ee
  F := FF

theorem isSet_gi (Y : K) : (str K).IsSet (gi Y) := by
  by_cases h : NEm Y
  · obtain ⟨y, hy⟩ := h; exact .inr ⟨y, mem_gi.2 hy⟩
  · left; rw [not_nem h]; simp [gi, str]

/-- Comprehension for the new membership. -/
theorem compS (i : Nat) {p : K → Prop} (h : D [i] (fun e => p e.1)) :
    ∃ s, (str K).IsSet s ∧ ∀ x, memS x s ↔ p x :=
  ⟨gi (mk p), isSet_gi _, fun x => mem_gi.trans (mem_mk i h x)⟩

theorem extS (x y : K) (hx : (str K).IsSet x) (hy : (str K).IsSet y)
    (h : ∀ z, memS z x ↔ memS z y) : x = y := by
  have e : g x = g y := ext' h
  by_cases hn : NEm (g x)
  · exact g_inj hn e
  · have h1 : ¬ (str K).NE x := hn
    have h2 : ¬ (str K).NE y := by rintro ⟨u, hu⟩; exact hn ⟨u, (h u).2 hu⟩
    rw [hx.resolve_right h1, hy.resolve_right h2]

theorem not_memS_emp (x : K) : ¬ memS x emp := by unfold memS; rw [g_emp]; exact not_mem_emp

theorem sing_ex (a : K) : ∃ s, (str K).IsSet s ∧ (str K).Sing s a := compS 9 (by strat)
theorem upair_ex (a b : K) : ∃ s, (str K).IsSet s ∧ (str K).UPair s a b := compS 9 (by strat)

theorem op_inj {p a b c d : K} (h : OP p a b) (h' : OP p c d) : a = c ∧ b = d := by
  obtain ⟨s, _, hs⟩ := sing_ex a
  obtain ⟨t, _, ht⟩ := upair_ex a b
  obtain ⟨t', _, ht'⟩ := upair_ex c d
  have hs : ∀ z, memS z s ↔ z = a := hs
  have ht : ∀ z, memS z t ↔ z = a ∨ z = b := ht
  have ht' : ∀ z, memS z t' ↔ z = c ∨ z = d := ht'
  have h1 := (h' s).1 ((h s).2 (.inl hs))
  have h2 := (h' t).1 ((h t).2 (.inr ht))
  have h3 := (h t').1 ((h' t').2 (.inr ht'))
  have e : a = c := by
    rcases h1 with h1 | h1
    · exact ((hs c).1 ((h1 c).2 rfl)).symm
    · exact ((hs c).1 ((h1 c).2 (.inl rfl))).symm
  subst e
  refine ⟨rfl, ?_⟩
  have m1 := (ht b).2 (.inr rfl)
  have m2 := (ht' d).2 (.inr rfl)
  rcases h2 with h2 | h2
  · have b1 := (h2 b).1 m1
    rcases h3 with h3 | h3
    · rw [b1, (h3 d).1 m2]
    · rcases (h3 d).1 m2 with e | e
      · rw [b1, e]
      · exact e.symm
  · rcases (h2 b).1 m1 with b1 | b1
    · rcases h3 with h3 | h3
      · rw [b1, (h3 d).1 m2]
      · rcases (h3 d).1 m2 with e | e
        · rw [b1, e]
        · exact e.symm
    · exact b1

theorem op_ex (a b : K) : ∃ p, OP p a b := by
  obtain ⟨p, _, h⟩ := compS (K := K) 10
    (p := fun z => (∀ w, memS w z ↔ w = a) ∨ (∀ w, memS w z ↔ w = a ∨ w = b)) (by strat)
  exact ⟨p, h⟩

theorem app_P {a p : K} : (str K).App PP a p ↔ ∃ z z', Sr z z' ∧ a = bb z' ∧ p = tau z := by
  constructor
  · rintro ⟨q, hq, ho⟩
    obtain ⟨z, z', h, ho'⟩ := mem_PP.1 hq
    obtain ⟨rfl, rfl⟩ := op_inj ho ho'
    exact ⟨z, z', h, rfl, rfl⟩
  · rintro ⟨z, z', h, rfl, rfl⟩
    obtain ⟨q, hq⟩ := op_ex (bb z') (tau z)
    exact ⟨q, mem_PP.2 ⟨z, z', h, hq⟩, hq⟩
theorem app_e {a y : K} : (str K).App ee a y ↔ ∃ z, ZZ z ∧ a = bb z ∧ y = tt emp z := by
  constructor
  · rintro ⟨q, hq, ho⟩
    obtain ⟨z, h, ho'⟩ := mem_ee.1 hq
    obtain ⟨rfl, rfl⟩ := op_inj ho ho'
    exact ⟨z, h, rfl, rfl⟩
  · rintro ⟨z, h, rfl, rfl⟩
    obtain ⟨q, hq⟩ := op_ex (bb z) (tt emp z)
    exact ⟨q, mem_ee.2 ⟨z, h, hq⟩, hq⟩

theorem mem_bb {u z z' : K} (h : Sr z z') : memS u (bb z') ↔ u = bb z := by
  unfold memS; rw [g_bb h, mem_sing]
/-- The new singleton of `b(z)` is `b(S z)`. -/
theorem sing_bb {s z : K} (hz : ZZ z) (h : (str K).Sing s (bb z)) : ∃ z', Sr z z' ∧ s = bb z' := by
  obtain ⟨z', hz'⟩ := sr_ex hz
  refine ⟨z', hz', extS _ _ (.inr ⟨_, (h _).2 rfl⟩) (.inr ⟨_, (mem_bb hz').2 rfl⟩) fun w => ?_⟩
  exact (h w).trans (mem_bb hz').symm

theorem hier_iff {x : K} : (str K).Hier x ↔ ∃ w z, ZZ z ∧ x = tt w z := by
  constructor
  · rintro ⟨p, ⟨a, _, hp⟩, hx⟩
    obtain ⟨z, z', h, _, rfl⟩ := app_P.1 hp
    obtain ⟨w, rfl⟩ := mem_tau.1 hx
    exact ⟨w, z, (sr_zz h).1, rfl⟩
  · rintro ⟨w, z, h, rfl⟩
    obtain ⟨z', hz'⟩ := sr_ex h
    exact ⟨tau z, ⟨bb z', mem_JJ.2 ⟨z', (sr_zz hz').2, rfl⟩, app_P.2 ⟨z, z', hz', rfl, rfl⟩⟩,
      mem_tau.2 ⟨w, rfl⟩⟩

theorem mem_tt {u x z z' : K} (h : Sr z z') : memS u (tt x z') ↔ ∃ w, w ε x ∧ u = tt w z := by
  unfold memS; rw [g_tt h, mem_im]

theorem J_inf' : ¬ (str K).Finite JJ := by
  intro h
  obtain ⟨Y, _, hY⟩ := compS (K := K) 13
    (p := fun y => ∃ n, n ε NN ∧ ∀ u, memS u y ↔ ∃ m, m ε NN ∧ Le n m ∧ u = bb (pos m)) (by strat)
  have ex : ∀ n : K, ∃ y, (str K).IsSet y ∧ ∀ u, memS u y ↔ ∃ m, m ε NN ∧ Le n m ∧ u = bb (pos m) :=
    fun n => compS 12 (by strat)
  obtain ⟨y0, _, h0⟩ := ex zero
  obtain ⟨y, hy, hmin⟩ := h Y ⟨y0, (hY _).2 ⟨zero, nn_zero, h0⟩⟩ (fun y hy => by
    obtain ⟨n, hn, h1⟩ := (hY _).1 hy
    refine ⟨.inr ⟨_, (h1 _).2 ⟨n, hn, le_rfl hn, rfl⟩⟩, fun u hu => ?_⟩
    obtain ⟨m, hm, _, rfl⟩ := (h1 _).1 hu
    exact mem_JJ.2 ⟨_, ⟨m, hm, .inl rfl⟩, rfl⟩)
  obtain ⟨n, hn, h1⟩ := (hY _).1 hy
  obtain ⟨y', _, h2⟩ := ex (suc n)
  have := hmin y' ((hY _).2 ⟨_, nn_suc hn, h2⟩) (fun u hu => by
    obtain ⟨m, hm, hle, rfl⟩ := (h2 _).1 hu
    exact (h1 _).2 ⟨m, hm, le_trans hn (nn_suc hn) (le_suc' hn hn (le_rfl hn)) hle, rfl⟩)
  obtain ⟨m, hm, hle, e⟩ := (h2 _).1 (this _ ((h1 _).2 ⟨n, hn, le_rfl hn, rfl⟩))
  rw [← pos_inj (bb_inj e)] at hle
  exact not_suc_le hn hle

theorem funJ_P : (str K).FunJ PP := by
  refine ⟨isSet_gi _, fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨z, z', h, ho⟩ := mem_PP.1 hp
    exact ⟨_, _, mem_JJ.2 ⟨z', (sr_zz h).2, rfl⟩, ho⟩
  · obtain ⟨z', hz, rfl⟩ := mem_JJ.1 ha
    obtain ⟨z, h⟩ := sr_ex' hz
    refine ⟨tau z, app_P.2 ⟨z, z', h, rfl, rfl⟩, fun y hy => ?_⟩
    obtain ⟨w, w', h', e, rfl⟩ := app_P.1 hy
    rw [← bb_inj e] at h'; rw [sr_inj h h']
theorem funJ_e : (str K).FunJ ee := by
  refine ⟨isSet_gi _, fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨z, h, ho⟩ := mem_ee.1 hp
    exact ⟨_, _, mem_JJ.2 ⟨z, h, rfl⟩, ho⟩
  · obtain ⟨z, hz, rfl⟩ := mem_JJ.1 ha
    refine ⟨_, app_e.2 ⟨z, hz, rfl, rfl⟩, fun y hy => ?_⟩
    obtain ⟨w, h', e, rfl⟩ := app_e.1 hy
    rw [bb_inj e]

theorem base : (str K).Base where
  ext := extS
  empty := not_memS_emp
  pairing := upair_ex
  union x := compS 9 (p := fun z => ∃ y, memS z y ∧ memS y x) (by strat)
  power x := compS 10 (p := fun z => ∀ u, memS u z → memS u x) (by strat)
  infinity := by
    refine ⟨gi univ, isSet_gi _, mem_gi.2 (mem_univ _), fun x _ => ?_⟩
    obtain ⟨y, h1, h2⟩ := compS (K := K) 9 (p := fun z => memS z x ∨ z = x) (by strat)
    exact ⟨y, h1, h2, mem_gi.2 (mem_univ _)⟩
  J_set := isSet_gi _
  J_ne := ⟨_, mem_JJ.2 ⟨_, ⟨zero, nn_zero, .inl rfl⟩, rfl⟩⟩
  J_pred a ha := by
    obtain ⟨z', hz, rfl⟩ := mem_JJ.1 ha
    obtain ⟨z, h⟩ := sr_ex' hz
    exact ⟨_, mem_JJ.2 ⟨z, (sr_zz h).1, rfl⟩, fun w => mem_bb h⟩
  J_succ a s ha hs := by
    obtain ⟨z, hz, rfl⟩ := mem_JJ.1 ha
    obtain ⟨z', h, rfl⟩ := sing_bb hz hs
    exact mem_JJ.2 ⟨z', (sr_zz h).2, rfl⟩
  J_chain C hC hcl := by
    let C' : K := mk fun z => bb z ε g C
    have hC' : ∀ z, z ε C' ↔ bb z ε g C := mem_mk 4 (by strat)
    have := chain C' (fun z z' h => by
      rw [hC', hC']
      exact hcl (bb z) (bb z') (mem_JJ.2 ⟨z, (sr_zz h).1, rfl⟩) (fun w => mem_bb h))
    rcases this with h | h
    · refine .inr fun a ha => ?_
      obtain ⟨z, hz, rfl⟩ := mem_JJ.1 ha
      exact (hC' z).1 (h z hz)
    · refine .inl fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := mem_JJ.1 (hC x hx)
      exact h z hz ((hC' z).2 hx)
  J_inf := J_inf'
  e_fun := funJ_e
  e_inj a b y ha hb := by
    obtain ⟨z, _, rfl, rfl⟩ := app_e.1 ha
    obtain ⟨w, _, rfl, e⟩ := app_e.1 hb
    rw [(tt_inj e).2]
  e_ur x := by
    constructor
    · intro h
      have h1 : ¬ NEm (g x) := fun hh => h (.inr hh)
      rcases g_eq_emp (not_nem h1) with h2 | ⟨z, hz, rfl⟩
      · exact absurd (.inl h2) h
      · exact ⟨_, mem_JJ.2 ⟨z, hz, rfl⟩, app_e.2 ⟨z, hz, rfl, rfl⟩⟩
    · rintro ⟨a, _, hx⟩ h
      obtain ⟨z, hz, rfl, rfl⟩ := app_e.1 hx
      obtain ⟨w, hw⟩ := sr_ex' hz
      rcases h with h | ⟨u, hu⟩
      · exact kp_ne_emp h
      · obtain ⟨_, h, _⟩ := (mem_tt hw).1 hu; exact not_mem_emp h
  P_fun := funJ_P
  P_set p hp := by
    obtain ⟨a, _, hp⟩ := hp
    obtain ⟨z, _, _, _, rfl⟩ := app_P.1 hp
    exact isSet_gi _
  P_step a s p p' u ha hs hp hp' hu := by
    obtain ⟨z, z1, h, rfl, rfl⟩ := app_P.1 hp
    obtain ⟨z2, h2, rfl⟩ := sing_bb (sr_zz h).2 hs
    obtain ⟨z3, z4, h3, e, rfl⟩ := app_P.1 hp'
    rw [← bb_inj e] at h3
    have := sr_inj h2 h3; subst this
    obtain ⟨z5, _, e, rfl⟩ := app_e.1 hu
    have := bb_inj e; subst this
    intro x
    constructor
    · intro hx
      obtain ⟨w, rfl⟩ := mem_tau.1 hx
      by_cases hw : NEm w
      · obtain ⟨t, ht⟩ := hw
        refine .inl ⟨⟨_, (mem_tt h).2 ⟨t, ht, rfl⟩⟩, fun y hy => ?_⟩
        obtain ⟨t, _, rfl⟩ := (mem_tt h).1 hy
        exact mem_tau.2 ⟨t, rfl⟩
      · rw [not_nem hw]; exact .inr rfl
    · rintro (⟨hn, hsub⟩ | rfl)
      · let w : K := mk fun t => tt t z ε g x
        have hw : ∀ t, t ε w ↔ tt t z ε g x := mem_mk 4 (by strat)
        have e : g x = g (tt w z1) := by
          rw [g_tt h]
          refine ext' fun y => ⟨fun hy => ?_, fun hy => ?_⟩
          · obtain ⟨t, rfl⟩ := mem_tau.1 (hsub y hy)
            exact mem_im.2 ⟨t, (hw t).2 hy, rfl⟩
          · obtain ⟨t, ht, rfl⟩ := mem_im.1 hy
            exact (hw t).1 ht
        exact mem_tau.2 ⟨w, g_inj hn e⟩
      · exact mem_tau.2 ⟨_, rfl⟩
  P_disj a b p q x hp hq h1 h2 := by
    obtain ⟨z, z', h, rfl, rfl⟩ := app_P.1 hp
    obtain ⟨w, w', h', rfl, rfl⟩ := app_P.1 hq
    obtain ⟨t, rfl⟩ := mem_tau.1 h1
    obtain ⟨t', e⟩ := mem_tau.1 h2
    rw [← (tt_inj e).2] at h'
    rw [sr_fun h h']
  P_emp h := by
    obtain ⟨w, z, _, e⟩ := hier_iff.1 h
    exact kp_ne_emp e.symm
  P_J a ha h := by
    obtain ⟨w, z, _, rfl⟩ := hier_iff.1 h
    obtain ⟨z', _, e⟩ := mem_JJ.1 ha
    exact tt_ne_bb e
  F_bij a s p p' ha hs hp hp' := by
    obtain ⟨z, z1, h, rfl, rfl⟩ := app_P.1 hp
    obtain ⟨z2, h2, rfl⟩ := sing_bb (sr_zz h).2 hs
    obtain ⟨z3, z4, h3, e, rfl⟩ := app_P.1 hp'
    rw [← bb_inj e] at h3
    have := sr_inj h2 h3; subst this
    refine ⟨fun x hx => ?_, fun x y hx hy e => ?_, fun y hy => ?_⟩
    · obtain ⟨t, rfl⟩ := mem_tau.1 hx
      exact mem_tau.2 ⟨t, FF_tt h⟩
    · obtain ⟨t, rfl⟩ := mem_tau.1 hx
      obtain ⟨t', rfl⟩ := mem_tau.1 hy
      have e : FF (tt t z) = FF (tt t' z) := e
      rw [FF_tt h, FF_tt h] at e
      rw [(tt_inj e).1]
    · obtain ⟨t, rfl⟩ := mem_tau.1 hy
      exact ⟨tt t z, mem_tau.2 ⟨t, rfl⟩, FF_tt h⟩
  F_coh x hx y := by
    obtain ⟨w, z, hz, rfl⟩ := hier_iff.1 hx
    obtain ⟨z0, h0⟩ := sr_ex' hz
    obtain ⟨z1, h1⟩ := sr_ex hz
    show memS y (FF (tt w z)) ↔ ∃ u, memS u (tt w z) ∧ y = FF u
    rw [FF_tt h1, mem_tt h1]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨tt t z0, (mem_tt h0).2 ⟨t, ht, rfl⟩, (FF_tt h0).symm⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (mem_tt h0).1 hu
      exact ⟨t, ht, FF_tt h0⟩
  F_out x hx := by
    show FF x = x
    unfold FF; rw [dite_eq_right]
    rintro ⟨w, z, z', h, rfl⟩
    exact hx (hier_iff.2 ⟨w, z, (sr_zz h).1, rfl⟩)

/-- **Every model of `NF` yields a model of `H_Z`.** -/
theorem isHZ_str : IsHZ (str K) :=
  { base with
    sep := by
      intro φ ⟨σ, hs⟩ v a
      obtain ⟨c, hc⟩ := hs.toNat
      have hN := hc c (Int.le_refl _)
      have hd : D [(σ 0 + c).toNat + 9] (fun e => φ.sat memS (fun n => upd v 0 e.1 n)) :=
        sat_def φ _ hN [(σ 0 + c).toNat + 9] (fun n e => upd v 0 e.1 n) (fun n => by
          by_cases hn : n = 0
          · subst hn; exact Fn.v0
          · simp only [upd, hn, ite_false]; exact Fn.cst _ _)
      exact compS _ (Def.and (Def.memSF Fn.v0 (Fn.cst a _)) hd)
    rep := by
      intro φ ⟨σ, hs⟩ v a _
      obtain ⟨c, hc⟩ := hs.toNat
      have hN := hc c (Int.le_refl _)
      have hd : D [(σ 0 + c).toNat + 9, (σ 1 + c).toNat + 9] (fun e =>
          φ.sat memS (fun n => upd (upd v 0 e.1) 1 e.2.1 n)) :=
        sat_def φ _ hN [(σ 0 + c).toNat + 9, (σ 1 + c).toNat + 9]
          (fun n e => upd (upd v 0 e.1) 1 e.2.1 n) (fun n => by
          by_cases hn : n = 1
          · subst hn; exact Fn.v1
          · by_cases hn' : n = 0
            · subst hn'; exact Fn.v0
            · simp only [upd, hn, hn', ite_false]; exact Fn.cst _ _)
      exact compS ((σ 1 + c).toNat + 9)
        (p := fun y => ∃ x, memS x a ∧ φ.sat memS (upd (upd v 0 x) 1 y))
        (Def.ex ((σ 0 + c).toNat + 9)
          (q := fun x (e : Env K [(σ 1 + c).toNat + 9]) => memS x a ∧ φ.sat memS (upd (upd v 0 x) 1 e.1))
          (Def.and (Def.memSF Fn.v0 (Fn.cst a _)) hd)) }
end IZ
