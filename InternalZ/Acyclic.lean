/-
The acyclic theory: every object is acyclic, so that there is no universal set.
Every model of `NF` yields a model of it.
-/
import InternalZ.Levels
import InternalZ.Interpretation
import InternalZ.Pairs
namespace IZ
universe u

namespace Str
variable {U : Type u} (A : Str U)
def Trans (t : U) : Prop := ∀ x, A.mem x t → A.Sub x t
/-- `x D y`: `x` belongs to every transitive set that includes `y`. -/
def Desc (x y : U) : Prop := ∀ t, A.Trans t → A.Sub y t → A.mem x t
/-- `x` is acyclic. -/
def Acyc (x : U) : Prop := ∀ y, A.Desc y x → ¬ A.Desc y y
end Str

/-- The acyclic theory: the axioms of `H_Z` without A4, for all stratified formulas, together with
acyclicity of all objects and transitive exclusion for the tiers. -/
structure IsHZA {U : Type u} (A : Str U) : Prop extends A.Core where
  sep : ∀ φ : Fm, φ.Stratified → ∀ v, A.Sep φ v
  rep : ∀ φ : Fm, φ.Stratified → ∀ v, A.Rep φ v
  acyc : ∀ x, A.Acyc x
  excl : ∀ p x y, A.Tier p → A.mem x p → A.Desc y x → ¬ A.mem y p

section
variable {U : Type u} {A : Str U}
/-- All objects are acyclic iff each is omitted by some transitive set that includes it. -/
theorem acyc_iff : (∀ x, A.Acyc x) ↔ ∀ x, ∃ t, A.Trans t ∧ A.Sub x t ∧ ¬ A.mem x t := by
  constructor
  · intro h x
    refine Classical.byContradiction fun hn => ?_
    have : A.Desc x x := fun t h1 h2 => Classical.byContradiction fun h3 => hn ⟨t, h1, h2, h3⟩
    exact h x x this this
  · intro h x y _ hy
    obtain ⟨t, h1, h2, h3⟩ := h y
    exact h3 (hy t h1 h2)
/-- The first formulation: no `y` with `y D x` and `x D y`. -/
theorem acyc_iff' : (∀ x, A.Acyc x) ↔ ∀ x, ¬ ∃ y, A.Desc y x ∧ A.Desc x y := by
  constructor
  · rintro h x ⟨y, h1, h2⟩
    exact h x x (fun t ht hs => h2 t ht (ht y (h1 t ht hs))) fun t ht hs => h2 t ht (ht y (h1 t ht hs))
  · exact fun h x y _ hy => h y ⟨y, hy, hy⟩
/-- There is no universal set. -/
theorem no_univ (h : ∀ x, A.Acyc x) : ¬ ∃ V, ∀ x, A.mem x V := fun ⟨V, hV⟩ => by
  obtain ⟨t, _, h2, h3⟩ := acyc_iff.1 h V
  exact h3 (h2 V (hV V))
theorem no_self (h : ∀ x, A.Acyc x) (x : U) : ¬ A.mem x x := fun hx => by
  obtain ⟨t, _, h2, h3⟩ := acyc_iff.1 h x
  exact h3 (h2 x hx)
/-- No set includes its own power set. -/
theorem no_pow (h : ∀ x, A.Acyc x) (x : U) : ¬ ∀ z, A.Sub z x → A.mem z x :=
  fun hx => no_self h x (hx x fun _ h => h)
/-- Every tier of a model of the acyclic theory carries a model of `NF`. -/
theorem IsHZA.toC (h : IsHZA A) : IsHZbC A :=
  { h.toCore with sep := fun φ _ hs _ _ v _ _ => h.sep φ hs v }
theorem hza_to_nf (h : IsHZA A) : ∃ q, A.Tier q ∧ IsNF (Dom A q) (Col A q) := by
  obtain ⟨a, ha⟩ := h.J_ne
  obtain ⟨q, hq, _⟩ := h.P_fun.2.2 a ha
  exact ⟨q, ⟨a, ha, hq⟩, isNF_tier h.toC ⟨a, ha, hq⟩⟩
end

namespace Sm
variable {K : Type u} [M : NFM K]

/-! ### The order of the integers -/
def Lz (a b : K) : Prop := ∃ n m, n ε NN ∧ m ε NN ∧
  ((a = pos n ∧ b = pos m ∧ Le n m) ∨ (a = neg n ∧ b = pos m) ∨ (a = neg n ∧ b = neg m ∧ Le m n))
theorem Def.lzF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+4)) (h' : Fn Γ g (i+4)) :
    D Γ (fun e => Lz (f e) (g e)) := by unfold Lz; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.lzF)
theorem lz_pp {n m : K} (hn : n ε NN) (hm : m ε NN) : Lz (pos n) (pos m) ↔ Le n m := by
  constructor
  · rintro ⟨a, b, _, _, ⟨e, e', h⟩ | ⟨e, _⟩ | ⟨e, _⟩⟩
    · rw [pos_inj e, pos_inj e']; exact h
    · exact absurd e pos_ne_neg
    · exact absurd e pos_ne_neg
  · exact fun h => ⟨n, m, hn, hm, .inl ⟨rfl, rfl, h⟩⟩
theorem lz_nn {n m : K} (hn : n ε NN) (hm : m ε NN) : Lz (neg n) (neg m) ↔ Le m n := by
  constructor
  · rintro ⟨a, b, _, _, ⟨e, _⟩ | ⟨_, e⟩ | ⟨e, e', h⟩⟩
    · exact absurd e.symm pos_ne_neg
    · exact absurd e.symm pos_ne_neg
    · rw [neg_inj e, neg_inj e']; exact h
  · exact fun h => ⟨n, m, hn, hm, .inr (.inr ⟨rfl, rfl, h⟩)⟩
theorem lz_np {n m : K} (hn : n ε NN) (hm : m ε NN) : Lz (neg n) (pos m) :=
  ⟨n, m, hn, hm, .inr (.inl ⟨rfl, rfl⟩)⟩
theorem lz_pn {n m : K} : ¬ Lz (pos n) (neg m) := by
  rintro ⟨a, b, _, _, ⟨_, e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩⟩
  · exact pos_ne_neg e.symm
  · exact pos_ne_neg e
  · exact pos_ne_neg e
theorem lz_total {a b : K} (ha : ZZ a) (hb : ZZ b) : Lz a b ∨ Lz b a := by
  have tot : ∀ n m : K, n ε NN → m ε NN → Le n m ∨ Le m n := fun n m hn hm =>
    (le_total hn m hm).imp id fun h => le_trans hm (nn_suc hm) (le_suc' hm hm (le_rfl hm)) h
  obtain ⟨n, hn, rfl | rfl⟩ := ha <;> obtain ⟨m, hm, rfl | rfl⟩ := hb
  · rw [lz_pp hn hm, lz_pp hm hn]; exact tot n m hn hm
  · exact .inr (lz_np hm hn)
  · exact .inl (lz_np hn hm)
  · rw [lz_nn hn hm, lz_nn hm hn]; exact tot m n hm hn
theorem lz_trans {a b c : K} (ha : ZZ a) (hb : ZZ b) (hc : ZZ c) (h : Lz a b) (h' : Lz b c) :
    Lz a c := by
  obtain ⟨n, hn, rfl | rfl⟩ := ha <;> obtain ⟨m, hm, rfl | rfl⟩ := hb <;>
    obtain ⟨k, hk, rfl | rfl⟩ := hc
  · rw [lz_pp hn hk]; exact le_trans hn hm ((lz_pp hn hm).1 h) ((lz_pp hm hk).1 h')
  · exact absurd h' lz_pn
  · exact absurd h lz_pn
  · exact absurd h lz_pn
  · exact lz_np hn hk
  · exact absurd h' lz_pn
  · exact lz_np hn hk
  · rw [lz_nn hn hk]; exact le_trans hk hm ((lz_nn hm hk).1 h') ((lz_nn hn hm).1 h)
theorem lz_antisymm {a b : K} (ha : ZZ a) (hb : ZZ b) (h : Lz a b) (h' : Lz b a) : a = b := by
  obtain ⟨n, hn, rfl | rfl⟩ := ha <;> obtain ⟨m, hm, rfl | rfl⟩ := hb
  · rw [le_antisymm hn hm ((lz_pp hn hm).1 h) ((lz_pp hm hn).1 h')]
  · exact absurd h lz_pn
  · exact absurd h' lz_pn
  · rw [le_antisymm hn hm ((lz_nn hm hn).1 h') ((lz_nn hn hm).1 h)]
theorem lz_sr {a b a' b' : K} (ha : Sr a a') (hb : Sr b b') (h : Lz a' b') : Lz a b := by
  obtain ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha <;>
    obtain ⟨m, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hb
  · rw [lz_pp (nn_suc (T_nn hn)) (nn_suc (T_nn hm))] at h
    exact (lz_pp hn hm).2 (T_refl hn hm (le_of_suc (T_nn hn) (T_nn hm) h))
  · rw [lz_pp (nn_suc (T_nn hn)) nn_zero] at h
    exact absurd (le_zero (nn_suc (T_nn hn)) h) suc_ne_zero
  · exact absurd h lz_pn
  · exact lz_np nn_zero hm
  · exact (lz_nn nn_zero nn_zero).2 (le_rfl nn_zero)
  · exact absurd h lz_pn
  · exact lz_np (nn_suc hn) hm
  · rw [lz_nn (nn_suc hn) nn_zero]
    rcases le_total nn_zero (suc n) (nn_suc hn) with h | h
    · exact h
    · exact absurd (le_zero (nn_suc (nn_suc hn)) h) suc_ne_zero
  · rw [lz_nn (T_nn hn) (T_nn hm)] at h
    refine (lz_nn (nn_suc hn) (nn_suc hm)).2 ?_
    obtain ⟨a, b, ha, hb, hs⟩ := T_refl hm hn h
    rcases le_lt hm hn ⟨a, b, ha, hb, hs⟩ with rfl | h
    · exact le_rfl (nn_suc hm)
    · exact le_suc' (nn_suc hm) hn h
theorem sr_ne {z z' : K} (h : Sr z z') : z ≠ z' := by
  obtain ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact fun e => noFix hn (pos_inj e)
  · exact fun e => pos_ne_neg e.symm
  · exact fun e => noFix' hn (neg_inj e).symm

/-- A set of integers containing the predecessor of `z` and closed under predecessors omits `z`. -/
theorem cut {z : K} (hz : ZZ z) : ∃ C : K, (∀ y, y ε C → ZZ y) ∧ ¬ z ε C ∧
    (∀ w, Sr w z → w ε C) ∧ ∀ y y', y ε C → Sr y' y → y' ε C := by
  obtain ⟨w, hw⟩ := sr_ex' hz
  have hwz := (sr_zz hw).1
  have hr : Lz w w := (lz_total hwz hwz).elim id id
  rcases lz_total hwz hz with h | h
  · have hC : ∀ y, y ε mk (fun y => ZZ y ∧ Lz y w) ↔ ZZ y ∧ Lz y w := mem_mk 4 (by strat)
    refine ⟨_, fun y hy => ((hC y).1 hy).1, fun hh => sr_ne hw ?_, fun w' h' => ?_, fun y y' hy hs => ?_⟩
    · exact lz_antisymm hwz hz h ((hC z).1 hh).2
    · rw [sr_inj h' hw]; exact (hC w).2 ⟨hwz, hr⟩
    · have h1 := (hC y).1 hy
      exact (hC y').2 ⟨(sr_zz hs).1, lz_sr hs hw (lz_trans h1.1 hwz hz h1.2 h)⟩
  · have hC : ∀ y, y ε mk (fun y => ZZ y ∧ Lz w y) ↔ ZZ y ∧ Lz w y := mem_mk 4 (by strat)
    refine ⟨_, fun y hy => ((hC y).1 hy).1, fun hh => sr_ne hw ?_, fun w' h' => ?_, fun y y' hy hs => ?_⟩
    · exact lz_antisymm hwz hz ((hC z).1 hh).2 h
    · rw [sr_inj h' hw]; exact (hC w).2 ⟨hwz, hr⟩
    · have h1 := (hC y).1 hy
      exact (hC y').2 ⟨(sr_zz hs).1, lz_sr hw hs (lz_trans hz hwz h1.1 h h1.2)⟩

/-! ### The structure -/
theorem not_emp (u : K) : ¬ u ε emp := not_mem_emp
noncomputable def uE : UT K := ⟨cd emp, 1, (cd_lv (n := 0) fun u hu => absurd hu (not_emp u)).1⟩
theorem mem_uE (u : K) : ¬ mS u (uE : UT K).1 := fun h =>
  not_emp u (((cd_lv (n := 0) fun u hu => absurd hu (not_emp u)).2.2 u).1 h)
theorem ob_uE : Ob (uE : UT K).1 := by
  rcases (cd_lv (K := K) (Y := emp) (n := 0) fun u hu => absurd hu (not_emp u)).2.1 with h | ⟨u, h⟩
  · exact h
  · exact absurd h (mem_uE u)

noncomputable def tau (z : K) : K := cd (mk fun y => ∃ x, y = tt x z)
theorem Fn.tau {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+4)) : Fn Γ (fun e => tau (f e)) (i+5) := by
  unfold Sm.tau; refine Fn.cd (i := i) (Fn.mk ?_); strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.tau)
theorem tau_spec {z : K} (hz : ZZ z) : Lv 1 (tau z) ∧ St (tau z) ∧
    ∀ y, mS y (tau z) ↔ ∃ x, y = tt x z := by
  have hm : ∀ y, y ε mk (fun y => ∃ x, y = tt x z) ↔ ∃ x, y = tt x z := mem_mk 4 (by strat)
  have := cd_lv (n := 0) (Y := mk fun y => ∃ x, y = tt x z) fun u hu => by
    obtain ⟨x, rfl⟩ := (hm u).1 hu; exact .inl ⟨x, z, hz, rfl⟩
  exact ⟨this.1, this.2.1, fun y => (this.2.2 y).trans (hm y)⟩

/-- Kuratowski pairs. -/
def OP (p a b : K) : Prop := Obj p ∧
  ∀ z, mS z p ↔ Obj z ∧ ((∀ w, mS w z ↔ w = a) ∨ (∀ w, mS w z ↔ w = a ∨ w = b))
theorem Def.opF {Γ i} {f h k : Env K Γ → K} (h1 : Fn Γ f (i+6)) (h2 : Fn Γ h (i+4))
    (h3 : Fn Γ k (i+4)) : D Γ (fun e => OP (f e) (h e) (k e)) := by unfold OP; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.opF)
theorem op_lv {n : Nat} {p a b : K} (ha : Lv n a) (hb : Lv n b) (h : OP p a b) : Lv (n+2) p := by
  refine ⟨h.1, fun z hz => ?_⟩
  obtain ⟨ho, h1 | h1⟩ := (h.2 z).1 hz
  · exact ⟨ho, fun u hu => (h1 u).1 hu ▸ ha⟩
  · refine ⟨ho, fun u hu => ?_⟩
    rcases (h1 u).1 hu with rfl | rfl
    · exact ha
    · exact hb

theorem JJ_ex : ∃ b : UT K, St b.1 ∧ Lv 1 b.1 ∧ ∀ u, mS u b.1 ↔ ∃ z, ZZ z ∧ u = bb z :=
  compU (n := 0) 4 (by strat) fun u ⟨z, hz, e⟩ => .inr ⟨z, hz, e⟩
theorem PP_ex : ∃ b : UT K, St b.1 ∧ Lv 4 b.1 ∧
    ∀ u, mS u b.1 ↔ ∃ z z', Sr z z' ∧ OP u (bb z') (tau z) :=
  compU (n := 3) (p := fun u => ∃ z z', Sr z z' ∧ OP u (bb z') (tau z)) 7 (by strat)
    fun u ⟨z, z', h, ho⟩ =>
      op_lv (n := 1) (lv_D (.inr ⟨z', (sr_zz h).2, rfl⟩)) (tau_spec (sr_zz h).1).1 ho
theorem ee_ex : ∃ b : UT K, St b.1 ∧ Lv 3 b.1 ∧
    ∀ u, mS u b.1 ↔ ∃ z, ZZ z ∧ OP u (bb z) (tt emp z) :=
  compU (n := 2) (p := fun u => ∃ z, ZZ z ∧ OP u (bb z) (tt emp z)) 6 (by strat)
    fun u ⟨z, h, ho⟩ =>
      op_lv (n := 0) (lv_D (.inr ⟨z, h, rfl⟩)) (lv_D (.inl ⟨_, z, h, rfl⟩)) ho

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
theorem FF_out {v : K} (h : ¬ ∃ x z z', Sr z z' ∧ v = tt x z) : FF v = v := by
  unfold FF; rw [dite_eq_right h]
theorem FF_lv {n : Nat} {v : K} (hv : Lv n v) : Lv n (FF v) := by
  by_cases h : ∃ x z z', Sr z z' ∧ v = tt x z
  · obtain ⟨x, z, z', h, rfl⟩ := h
    rw [FF_tt h]; exact lv_D (.inl ⟨x, z', (sr_zz h).2, rfl⟩)
  · rw [FF_out h]; exact hv

noncomputable def strU (K : Type u) [NFM K] : Str (UT K) where
  mem := EU
  emp := uE
  J := JJ_ex.choose
  P := PP_ex.choose
  e := ee_ex.choose
  F := fun v => ⟨FF v.1, v.2.imp fun _ h => FF_lv h⟩
theorem mem_J {b : UT K} : EU b (strU K).J ↔ ∃ z, ZZ z ∧ b.1 = bb z := JJ_ex.choose_spec.2.2 _
theorem mem_P {p : UT K} : EU p (strU K).P ↔ ∃ z z', Sr z z' ∧ OP p.1 (bb z') (tau z) :=
  PP_ex.choose_spec.2.2 _
theorem mem_e {p : UT K} : EU p (strU K).e ↔ ∃ z, ZZ z ∧ OP p.1 (bb z) (tt emp z) :=
  ee_ex.choose_spec.2.2 _

/-- Members of objects of the structure belong to the structure. -/
def UT.dn (x : UT K) {u : K} (h : mS u x.1) : UT K := ⟨u, x.2.imp fun _ hx => lv_mem hx h⟩
theorem isSet_iff {x : UT K} : (strU K).IsSet x ↔ St x.1 := by
  constructor
  · rintro (rfl | ⟨y, hy⟩)
    · exact .inl ob_uE
    · exact .inr ⟨_, hy⟩
  · intro h
    by_cases hn : ∃ u, mS u x.1
    · obtain ⟨u, hu⟩ := hn; exact .inr ⟨x.dn hu, hu⟩
    · refine .inl (Subtype.ext (ob_ob (h.resolve_right hn) ob_uE fun u => ?_))
      exact ⟨fun hu => absurd ⟨u, hu⟩ hn, fun hu => absurd hu (mem_uE u)⟩
theorem extU (x y : UT K) (hx : (strU K).IsSet x) (hy : (strU K).IsSet y)
    (h : ∀ z, EU z x ↔ EU z y) : x = y :=
  Subtype.ext (st_ext x.full.2 y.full.2 (isSet_iff.1 hx) (isSet_iff.1 hy) fun u =>
    ⟨fun hu => (h (x.dn hu)).1 hu, fun hu => (h (y.dn hu)).2 hu⟩)
theorem lvU (x y : UT K) : ∃ n, Lv n x.1 ∧ Lv n y.1 := by
  obtain ⟨n, hn⟩ := x.2; obtain ⟨m, hm⟩ := y.2
  exact ⟨max n m, lv_mono (Nat.le_max_left _ _) hn, lv_mono (Nat.le_max_right _ _) hm⟩
theorem upairU (a b : UT K) : ∃ s, (strU K).IsSet s ∧ (strU K).UPair s a b := by
  obtain ⟨n, h1, h2⟩ := lvU a b
  obtain ⟨s, hs, _, h⟩ := compU (n := n) (p := fun u => u = a.1 ∨ u = b.1) 4 (by strat)
    (by rintro u (rfl | rfl) <;> assumption)
  exact ⟨s, isSet_iff.2 hs, fun z => (h z.1).trans
    (or_congr ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩ ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩)⟩
theorem epU : (strU K).EP := ⟨extU, upairU⟩
theorem op_iff {p a b : UT K} : (strU K).OPair p a b ↔ OP p.1 a.1 b.1 := by
  have key : ∀ z : K, Obj z → ((∀ w, mS w z ↔ w = a.1) ∨ (∀ w, mS w z ↔ w = a.1 ∨ w = b.1)) →
      ∃ n, Lv n z := fun z hz h => by
    obtain ⟨n, h1, h2⟩ := lvU a b
    refine ⟨n+1, hz, fun u hu => ?_⟩
    rcases h with h | h
    · rw [(h u).1 hu]; exact h1
    · rcases (h u).1 hu with rfl | rfl <;> assumption
  have k2 : ∀ z : UT K, ((strU K).Sing z a ∨ (strU K).UPair z a b) ↔
      ((∀ w, mS w z.1 ↔ w = a.1) ∨ (∀ w, mS w z.1 ↔ w = a.1 ∨ w = b.1)) := fun z => by
    refine or_congr ⟨fun h w => ⟨fun hw => ?_, fun hw => ?_⟩, fun h w => ?_⟩
      ⟨fun h w => ⟨fun hw => ?_, fun hw => ?_⟩, fun h w => ?_⟩
    · exact congrArg Subtype.val ((h (z.dn hw)).1 hw)
    · rw [hw]; exact (h a).2 rfl
    · exact (h w.1).trans ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩
    · exact ((h (z.dn hw)).1 hw).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rcases hw with rfl | rfl
      · exact (h a).2 (.inl rfl)
      · exact (h b).2 (.inr rfl)
    · exact (h w.1).trans (or_congr ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩
        ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩)
  constructor
  · refine fun h => ⟨p.full.2, fun z => ⟨fun hz => ⟨(p.dn hz).full.2, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩⟩
    · exact (k2 (p.dn hz)).1 ((h (p.dn hz)).1 hz)
    · exact (h ⟨z, key z h1 h2⟩).2 ((k2 ⟨z, key z h1 h2⟩).2 h2)
  · intro h z
    refine (h.2 z.1).trans (Iff.trans ?_ (k2 z).symm)
    exact ⟨fun h => h.2, fun h => ⟨z.full.2, h⟩⟩

theorem app_P {a p : UT K} : (strU K).App (strU K).P a p ↔
    ∃ z z', Sr z z' ∧ a.1 = bb z' ∧ p.1 = tau z := by
  constructor
  · rintro ⟨q, hq, ho⟩
    obtain ⟨z, z', h, ho'⟩ := mem_P.1 hq
    let a' : UT K := ⟨bb z', 0, .inr ⟨_, (sr_zz h).2, rfl⟩⟩
    let p' : UT K := ⟨tau z, 1, (tau_spec (sr_zz h).1).1⟩
    obtain ⟨rfl, rfl⟩ := opair_inj epU ho ((op_iff (a := a') (b := p')).2 ho')
    exact ⟨z, z', h, rfl, rfl⟩
  · rintro ⟨z, z', h, e, e'⟩
    obtain ⟨q, _, hq⟩ := opair_ex epU a p
    exact ⟨q, mem_P.2 ⟨z, z', h, e ▸ e' ▸ op_iff.1 hq⟩, hq⟩
theorem app_e {a y : UT K} : (strU K).App (strU K).e a y ↔
    ∃ z, ZZ z ∧ a.1 = bb z ∧ y.1 = tt emp z := by
  constructor
  · rintro ⟨q, hq, ho⟩
    obtain ⟨z, h, ho'⟩ := mem_e.1 hq
    let a' : UT K := ⟨bb z, 0, .inr ⟨_, h, rfl⟩⟩
    let p' : UT K := ⟨tt emp z, 0, .inl ⟨_, _, h, rfl⟩⟩
    obtain ⟨rfl, rfl⟩ := opair_inj epU ho ((op_iff (a := a') (b := p')).2 ho')
    exact ⟨z, h, rfl, rfl⟩
  · rintro ⟨z, h, e, e'⟩
    obtain ⟨q, _, hq⟩ := opair_ex epU a y
    exact ⟨q, mem_e.2 ⟨z, h, e ▸ e' ▸ op_iff.1 hq⟩, hq⟩

theorem sing_val {s a : UT K} : (strU K).Sing s a ↔ ∀ w, mS w s.1 ↔ w = a.1 := by
  refine ⟨fun h w => ⟨fun hw => ?_, fun hw => ?_⟩, fun h w => ?_⟩
  · exact congrArg Subtype.val ((h (s.dn hw)).1 hw)
  · rw [hw]; exact (h a).2 rfl
  · exact (h w.1).trans ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩
theorem sing_bb {s a : UT K} {z : K} (hz : ZZ z) (e : a.1 = bb z) (h : (strU K).Sing s a) :
    ∃ z', Sr z z' ∧ s.1 = bb z' := by
  obtain ⟨z', hz'⟩ := sr_ex hz
  have h := sing_val.1 h
  refine ⟨z', hz', st_ext s.full.2 (.inl (.inr ⟨_, (sr_zz hz').2, rfl⟩)) (.inr ⟨_, (h _).2 rfl⟩)
    (.inr ⟨_, (mS_bb hz').2 rfl⟩) fun w => ?_⟩
  rw [h, mS_bb hz', e]
theorem hier_iff {x : UT K} : (strU K).Hier x ↔ ∃ w z, ZZ z ∧ x.1 = tt w z := by
  constructor
  · rintro ⟨p, ⟨a, _, hp⟩, hx⟩
    obtain ⟨z, z', h, _, e⟩ := app_P.1 hp
    have hx : mS x.1 p.1 := hx
    rw [e] at hx
    obtain ⟨w, hw⟩ := ((tau_spec (sr_zz h).1).2.2 _).1 hx
    exact ⟨w, z, (sr_zz h).1, hw⟩
  · rintro ⟨w, z, h, e⟩
    obtain ⟨z', hz'⟩ := sr_ex h
    exact ⟨⟨tau z, 1, (tau_spec h).1⟩, ⟨⟨bb z', 0, .inr ⟨_, (sr_zz hz').2, rfl⟩⟩,
      mem_J.2 ⟨z', (sr_zz hz').2, rfl⟩, app_P.2 ⟨z, z', hz', rfl, rfl⟩⟩, ((tau_spec h).2.2 _).2 ⟨w, e⟩⟩

theorem funJ_P : (strU K).FunJ (strU K).P := by
  refine ⟨isSet_iff.2 PP_ex.choose_spec.1, fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨z, z', h, ho⟩ := mem_P.1 hp
    exact ⟨⟨bb z', 0, .inr ⟨_, (sr_zz h).2, rfl⟩⟩, ⟨tau z, 1, (tau_spec (sr_zz h).1).1⟩,
      mem_J.2 ⟨z', (sr_zz h).2, rfl⟩, op_iff.2 ho⟩
  · obtain ⟨z', hz, e⟩ := mem_J.1 ha
    obtain ⟨z, h⟩ := sr_ex' hz
    refine ⟨⟨tau z, 1, (tau_spec (sr_zz h).1).1⟩, app_P.2 ⟨z, z', h, e, rfl⟩, fun y hy => ?_⟩
    obtain ⟨w, w', h', e1, e2⟩ := app_P.1 hy
    rw [← bb_inj (e.symm.trans e1)] at h'
    exact Subtype.ext (e2.trans (by show tau w = tau z; rw [sr_inj h h']))
theorem funJ_e : (strU K).FunJ (strU K).e := by
  refine ⟨isSet_iff.2 ee_ex.choose_spec.1, fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨z, h, ho⟩ := mem_e.1 hp
    exact ⟨⟨bb z, 0, .inr ⟨_, h, rfl⟩⟩, ⟨tt emp z, 0, .inl ⟨_, _, h, rfl⟩⟩,
      mem_J.2 ⟨z, h, rfl⟩, op_iff.2 ho⟩
  · obtain ⟨z, h, e⟩ := mem_J.1 ha
    refine ⟨⟨tt emp z, 0, .inl ⟨_, _, h, rfl⟩⟩, app_e.2 ⟨z, h, e, rfl⟩, fun y hy => ?_⟩
    obtain ⟨w, _, e1, e2⟩ := app_e.1 hy
    exact Subtype.ext (by rw [e2, ← bb_inj (e.symm.trans e1)])

theorem J_infU : ¬ (strU K).Finite (strU K).J := by
  intro h
  let q : K → K → Prop := fun n u => ∃ m, m ε NN ∧ Le n m ∧ u = bb (pos m)
  have hq : ∀ n u, q n u → Lv 0 u := fun n u ⟨m, hm, _, e⟩ => .inr ⟨_, ⟨m, hm, .inl rfl⟩, e⟩
  have ex : ∀ n : K, ∃ y : UT K, St y.1 ∧ Lv 1 y.1 ∧ ∀ u, mS u y.1 ↔ q n u :=
    fun n => compU 4 (by strat) (hq n)
  obtain ⟨Y, _, _, hY⟩ := compU (K := K) (n := 1)
    (p := fun y => Obj y ∧ ∃ n, n ε NN ∧ ∀ u, mS u y ↔ ∃ m, m ε NN ∧ Le n m ∧ u = bb (pos m)) 5
    (by strat) (fun y ⟨ho, n, _, h⟩ => ⟨ho, fun u hu => hq n u ((h u).1 hu)⟩)
  obtain ⟨y0, _, _, h0⟩ := ex zero
  obtain ⟨y, hy, hmin⟩ := h Y ⟨y0, (hY _).2 ⟨y0.full.2, zero, nn_zero, h0⟩⟩ (fun y hy => by
    obtain ⟨_, n, hn, h1⟩ := (hY _).1 hy
    refine ⟨isSet_iff.2 (.inr ⟨_, (h1 _).2 ⟨n, hn, le_rfl hn, rfl⟩⟩), fun u hu => ?_⟩
    obtain ⟨m, hm, _, e⟩ := (h1 _).1 hu
    exact mem_J.2 ⟨_, ⟨m, hm, .inl rfl⟩, e⟩)
  obtain ⟨_, n, hn, h1⟩ := (hY _).1 hy
  obtain ⟨y', _, _, h2⟩ := ex (suc n)
  have := hmin y' ((hY _).2 ⟨y'.full.2, _, nn_suc hn, h2⟩) (fun u hu => by
    obtain ⟨m, hm, hle, e⟩ := (h2 _).1 hu
    exact (h1 _).2 ⟨m, hm, le_trans hn (nn_suc hn) (le_suc' hn hn (le_rfl hn)) hle, e⟩)
  have hz : mS (bb (pos n)) y.1 := (h1 _).2 ⟨n, hn, le_rfl hn, rfl⟩
  obtain ⟨m, hm, hle, e⟩ := (h2 _).1 (this (y.dn hz) hz)
  have e : bb (pos n) = bb (pos m) := e
  rw [← pos_inj (bb_inj e)] at hle
  exact not_suc_le hn hle

theorem coreU : (strU K).Core where
  ext := extU
  empty x := mem_uE x.1
  pairing := upairU
  union x := by
    obtain ⟨n, hn⟩ := x.2
    obtain ⟨s, h1, _, h2⟩ := compU (n := n) (p := fun z => ∃ y, mS z y ∧ mS y x.1) 4 (by strat)
      (fun u ⟨y, h, h'⟩ => lv_mem (lv_mem hn h') h)
    exact ⟨s, isSet_iff.2 h1, fun z => (h2 z.1).trans
      ⟨fun ⟨y, h, h'⟩ => ⟨x.dn h', h, h'⟩, fun ⟨y, h, h'⟩ => ⟨y.1, h, h'⟩⟩⟩
  power x := by
    obtain ⟨n, hn⟩ := x.2
    obtain ⟨s, h1, _, h2⟩ := compU (n := n+1) (p := fun z => Obj z ∧ ∀ u, mS u z → mS u x.1) 5
      (by strat) (fun z ⟨h, h'⟩ => ⟨h, fun u hu => lv_mem hn (h' u hu)⟩)
    exact ⟨s, isSet_iff.2 h1, fun z => (h2 z.1).trans
      ⟨fun h u hu => h.2 u.1 hu, fun h => ⟨z.full.2, fun u hu => h (z.dn hu) hu⟩⟩⟩
  J_set := isSet_iff.2 JJ_ex.choose_spec.1
  J_ne := ⟨⟨bb z0, 0, .inr ⟨_, zz0, rfl⟩⟩, mem_J.2 ⟨_, zz0, rfl⟩⟩
  J_pred a ha := by
    obtain ⟨z', hz, e⟩ := mem_J.1 ha
    obtain ⟨z, h⟩ := sr_ex' hz
    exact ⟨⟨bb z, 0, .inr ⟨_, (sr_zz h).1, rfl⟩⟩, mem_J.2 ⟨z, (sr_zz h).1, rfl⟩,
      sing_val.2 fun w => by rw [e]; exact mS_bb h⟩
  J_succ a s ha hs := by
    obtain ⟨z, hz, e⟩ := mem_J.1 ha
    obtain ⟨z', h, e'⟩ := sing_bb hz e hs
    exact mem_J.2 ⟨z', (sr_zz h).2, e'⟩
  J_chain C hC hcl := by
    let C' : K := mk fun z => mS (bb z) C.1
    have hC' : ∀ z, z ε C' ↔ mS (bb z) C.1 := mem_mk 4 (by strat)
    have := chain C' (fun z z' h => by
      rw [hC', hC']
      exact hcl ⟨bb z, 0, .inr ⟨_, (sr_zz h).1, rfl⟩⟩ ⟨bb z', 0, .inr ⟨_, (sr_zz h).2, rfl⟩⟩
        (mem_J.2 ⟨z, (sr_zz h).1, rfl⟩) (sing_val.2 fun w => mS_bb h))
    rcases this with h | h
    · refine .inr fun a ha => ?_
      obtain ⟨z, hz, e⟩ := mem_J.1 ha
      show mS a.1 C.1
      rw [e]; exact (hC' z).1 (h z hz)
    · refine .inl fun x hx => ?_
      obtain ⟨z, hz, e⟩ := mem_J.1 (hC x hx)
      have hx : mS x.1 C.1 := hx
      rw [e] at hx
      exact h z hz ((hC' z).2 hx)
  J_inf := J_infU
  e_fun := funJ_e
  e_inj a b y ha hb := by
    obtain ⟨z, _, e1, e2⟩ := app_e.1 ha
    obtain ⟨w, _, e3, e4⟩ := app_e.1 hb
    exact Subtype.ext (by rw [e1, e3, (tt_inj (e2.symm.trans e4)).2])
  e_ur x := by
    rw [isSet_iff]
    constructor
    · intro h
      have hn : ¬ ∃ u, mS u x.1 := fun h' => h (.inr h')
      rcases x.full.2.cases with h1 | h1
      · rcases h1 with ⟨y, z, hz, e⟩ | ⟨z, hz, e⟩ <;> obtain ⟨w, hw⟩ := sr_ex' hz <;>
          have e : x.1 = _ := e
        · have hy : y = emp := not_nem fun ⟨t, ht⟩ => hn ⟨_, e ▸ (mS_tt hw).2 ⟨t, ht, rfl⟩⟩
          rw [hy] at e
          exact ⟨⟨bb z, 0, .inr ⟨_, hz, rfl⟩⟩, mem_J.2 ⟨z, hz, rfl⟩, app_e.2 ⟨z, hz, rfl, e⟩⟩
        · exact absurd ⟨_, e ▸ (mS_bb hw).2 rfl⟩ hn
      · exact absurd (.inl h1) h
    · rintro ⟨a, _, hx⟩ h
      obtain ⟨z, hz, _, e⟩ := app_e.1 hx
      obtain ⟨w, hw⟩ := sr_ex' hz
      rw [e] at h
      rcases h with ⟨_, _, _, h⟩ | ⟨u, hu⟩
      · exact tt_ne_ob h
      · obtain ⟨_, h, _⟩ := (mS_tt hw).1 hu; exact not_mem_emp h
  P_fun := funJ_P
  P_set p hp := by
    obtain ⟨a, _, hp⟩ := hp
    obtain ⟨z, _, h, _, e⟩ := app_P.1 hp
    rw [isSet_iff, e]; exact (tau_spec (sr_zz h).1).2.1
  P_step a s p p' u ha hs hp hp' hu := by
    obtain ⟨z, z1, h, e1, e2⟩ := app_P.1 hp
    obtain ⟨z2, h2, e3⟩ := sing_bb (sr_zz h).2 e1 hs
    obtain ⟨z3, z4, h3, e4, e5⟩ := app_P.1 hp'
    rw [← bb_inj (e3.symm.trans e4)] at h3
    have := sr_inj h2 h3; subst this
    obtain ⟨z5, _, e6, e7⟩ := app_e.1 hu
    have := bb_inj (e1.symm.trans e6); subst this
    have t1 := (tau_spec (sr_zz h).1).2.2
    have t2 := (tau_spec (sr_zz h2).1).2.2
    rw [← e2] at t1; rw [← e5] at t2
    intro x
    constructor
    · intro hx
      obtain ⟨w, hw⟩ := (t2 x.1).1 hx
      by_cases hn : NEm w
      · obtain ⟨t, ht⟩ := hn
        have h5 : mS (tt t z) x.1 := by rw [hw]; exact (mS_tt h).2 ⟨t, ht, rfl⟩
        refine .inl ⟨⟨x.dn h5, h5⟩, fun y hy => ?_⟩
        have hy : mS y.1 x.1 := hy
        rw [hw] at hy
        obtain ⟨t, _, e⟩ := (mS_tt h).1 hy
        exact (t1 _).2 ⟨t, e⟩
      · rw [not_nem hn] at hw; exact .inr (Subtype.ext (hw.trans e7.symm))
    · rintro (⟨⟨y0, hn⟩, hsub⟩ | rfl)
      · let w : K := mk fun t => mS (tt t z) x.1
        have hw : ∀ t, t ε w ↔ mS (tt t z) x.1 := mem_mk 4 (by strat)
        have key : ∀ y, mS y x.1 ↔ mS y (tt w z1) := fun y => by
          rw [mS_tt h]; constructor
          · intro hy
            obtain ⟨t, rfl⟩ := (t1 y).1 (hsub (x.dn hy) hy)
            exact ⟨t, (hw t).2 hy, rfl⟩
          · rintro ⟨t, ht, rfl⟩; exact (hw t).1 ht
        refine (t2 _).2 ⟨w, st_ext x.full.2 (.inl (.inl ⟨_, _, (sr_zz h).2, rfl⟩)) (.inr ⟨_, hn⟩)
          (.inr ⟨_, (key _).1 hn⟩) key⟩
      · exact (t2 _).2 ⟨_, e7⟩
  P_disj a b p q x hp hq h1 h2 := by
    obtain ⟨z, z', h, e1, e2⟩ := app_P.1 hp
    obtain ⟨w, w', h', e3, e4⟩ := app_P.1 hq
    have h1 : mS x.1 p.1 := h1
    have h2 : mS x.1 q.1 := h2
    rw [e2] at h1; rw [e4] at h2
    obtain ⟨t, et⟩ := ((tau_spec (sr_zz h).1).2.2 _).1 h1
    obtain ⟨t', et'⟩ := ((tau_spec (sr_zz h').1).2.2 _).1 h2
    rw [← (tt_inj (et.symm.trans et')).2] at h'
    exact Subtype.ext (by rw [e1, e3, sr_fun h h'])
  P_emp h := by
    obtain ⟨w, z, _, e⟩ := hier_iff.1 h
    obtain ⟨_, _, _, e'⟩ := ob_uE (K := K)
    exact tt_ne_ob (e.symm.trans e')
  P_J a ha h := by
    obtain ⟨w, z, _, e⟩ := hier_iff.1 h
    obtain ⟨z', _, e'⟩ := mem_J.1 ha
    exact tt_ne_bb (e.symm.trans e')
  F_bij a s p p' ha hs hp hp' := by
    obtain ⟨z, z1, h, e1, e2⟩ := app_P.1 hp
    obtain ⟨z2, h2, e3⟩ := sing_bb (sr_zz h).2 e1 hs
    obtain ⟨z3, z4, h3, e4, e5⟩ := app_P.1 hp'
    rw [← bb_inj (e3.symm.trans e4)] at h3
    have := sr_inj h2 h3; subst this
    have t1 := (tau_spec (sr_zz h).1).2.2
    have t2 := (tau_spec (sr_zz h2).1).2.2
    rw [← e2] at t1; rw [← e5] at t2
    refine ⟨fun x hx => ?_, fun x y hx hy e => ?_, fun y hy => ?_⟩
    · obtain ⟨t, et⟩ := (t1 _).1 hx
      refine (t2 _).2 ⟨t, ?_⟩
      show FF x.1 = _
      rw [et, FF_tt h]
    · obtain ⟨t, et⟩ := (t1 _).1 hx
      obtain ⟨t', et'⟩ := (t1 _).1 hy
      have e : FF x.1 = FF y.1 := congrArg Subtype.val e
      rw [et, et', FF_tt h, FF_tt h] at e
      exact Subtype.ext (by rw [et, et', (tt_inj e).1])
    · obtain ⟨t, et⟩ := (t2 _).1 hy
      refine ⟨⟨tt t z, 0, .inl ⟨_, _, (sr_zz h).1, rfl⟩⟩, (t1 _).2 ⟨t, rfl⟩, Subtype.ext ?_⟩
      exact (FF_tt h).trans et.symm
  F_coh x hx y := by
    obtain ⟨w, z, hz, e⟩ := hier_iff.1 hx
    obtain ⟨z0, h0⟩ := sr_ex' hz
    obtain ⟨z1, h1⟩ := sr_ex hz
    show mS y.1 (FF x.1) ↔ ∃ u : UT K, mS u.1 x.1 ∧ y = _
    rw [e, FF_tt h1, mS_tt h1]
    constructor
    · rintro ⟨t, ht, e'⟩
      exact ⟨⟨tt t z0, 0, .inl ⟨_, _, (sr_zz h0).1, rfl⟩⟩, (mS_tt h0).2 ⟨t, ht, rfl⟩,
        Subtype.ext (e'.trans (FF_tt h0).symm)⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨t, ht, e'⟩ := (mS_tt h0).1 hu
      refine ⟨t, ht, ?_⟩
      show FF u.1 = _
      rw [e', FF_tt h0]
  F_out x hx := by
    refine Subtype.ext (FF_out ?_)
    rintro ⟨w, z, z', h, e⟩
    exact hx (hier_iff.2 ⟨w, z, (sr_zz h).1, e⟩)

/-- A transitive set that includes every base object with label `z` and contains none. -/
theorem trans_D {z : K} (hz : ZZ z) : ∃ t : UT K, (strU K).Trans t ∧
    ∀ x : UT K, (x.1 = bb z ∨ ∃ w, x.1 = tt w z) → (strU K).Sub x t ∧ ¬ (strU K).mem x t := by
  obtain ⟨C, c1, c2, c3, c4⟩ := cut hz
  obtain ⟨t, _, _, ht⟩ := compU (K := K) (n := 0)
    (p := fun v => ∃ y, y ε C ∧ (v = bb y ∨ ∃ x, v = tt x y)) 4 (by strat)
    (by rintro u ⟨y, hy, rfl | ⟨x, rfl⟩⟩
        · exact .inr ⟨_, c1 y hy, rfl⟩
        · exact .inl ⟨_, _, c1 y hy, rfl⟩)
  have key : ∀ (y : K) (x u : UT K), ZZ y → (∀ y', Sr y' y → y' ε C) →
      (x.1 = bb y ∨ ∃ w, x.1 = tt w y) → EU u x → EU u t := by
    intro y x u hy hC hx hu
    obtain ⟨y', hy'⟩ := sr_ex' hy
    have hu : mS u.1 x.1 := hu
    rcases hx with e | ⟨w, e⟩
    · rw [e, mS_bb hy'] at hu; exact (ht _).2 ⟨y', hC y' hy', .inl hu⟩
    · rw [e, mS_tt hy'] at hu
      obtain ⟨s, _, hs⟩ := hu
      exact (ht _).2 ⟨y', hC y' hy', .inr ⟨s, hs⟩⟩
  refine ⟨t, fun x hx u hu => ?_, fun x hx => ⟨fun u hu => key z x u hz c3 hx hu, fun h => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (ht _).1 hx
    exact key y x u (c1 y hy) (fun y' h => c4 y y' hy h) hx hu
  · obtain ⟨y, hy, h⟩ := (ht _).1 h
    have : z = y := by
      rcases hx with e | ⟨w, e⟩ <;> rcases h with h | ⟨w', h⟩ <;> have h := e.symm.trans h
      · exact bb_inj h
      · exact absurd h.symm tt_ne_bb
      · exact absurd h tt_ne_bb
      · exact (tt_inj h).2
    exact c2 (this ▸ hy)

theorem acycU : ∀ x, (strU K).Acyc x := by
  refine acyc_iff.2 fun x => ?_
  obtain ⟨n, hn⟩ := x.2
  induction n with
  | zero =>
    have hx : ∃ z, ZZ z ∧ (x.1 = bb z ∨ ∃ w, x.1 = tt w z) := by
      rcases hn with ⟨w, z, hz, e⟩ | ⟨z, hz, e⟩
      · exact ⟨z, hz, .inr ⟨w, e⟩⟩
      · exact ⟨z, hz, .inl e⟩
    obtain ⟨z, hz, hx⟩ := hx
    obtain ⟨t, h1, h2⟩ := trans_D hz
    exact ⟨t, h1, h2 x hx⟩
  | succ n ih =>
    by_cases h : Lv n x.1
    · exact ih h
    · obtain ⟨S, hS⟩ := lv_set (K := K) n
      obtain ⟨t, _, _, ht⟩ := compU (n := n) (p := fun v => v ε S) 0 (by strat) fun u hu => (hS u).1 hu
      exact ⟨t, fun y hy u hu => (ht _).2 ((hS _).2 (lv_mem ((hS _).1 ((ht _).1 hy)) hu)),
        fun u hu => (ht _).2 ((hS _).2 (hn.2 _ hu)), fun hh => h ((hS _).1 ((ht _).1 hh))⟩

theorem isHZA_strU : IsHZA (strU K) :=
  { coreU with
    sep := fun φ hφ v a => by
      obtain ⟨b, h1, h2⟩ := sepU φ hφ v a
      exact ⟨b, isSet_iff.2 h1, h2⟩
    rep := fun φ hφ v a hf => by
      obtain ⟨b, h1, h2⟩ := repU φ hφ v a hf
      exact ⟨b, isSet_iff.2 h1, h2⟩
    acyc := acycU
    excl := fun p x y ⟨a, _, hp⟩ hx hy hyp => by
      obtain ⟨z, z', h, _, e⟩ := app_P.1 hp
      have hx : mS x.1 p.1 := hx
      have hyp : mS y.1 p.1 := hyp
      rw [e, (tau_spec (sr_zz h).1).2.2] at hx hyp
      obtain ⟨t, h1, h2⟩ := trans_D (sr_zz h).1
      exact (h2 y (.inr hyp)).2 (hy t h1 (h2 x (.inr hx)).1) }
end Sm

/-- **The acyclic theory is equiconsistent with `NF`** (existence of models). -/
theorem acyclic_iff_nf : (∃ (U : Type u) (A : Str U), IsHZA A) ↔
    ∃ (K : Type u) (E : K → K → Prop), IsNF K E := by
  constructor
  · rintro ⟨U, A, h⟩
    obtain ⟨q, _, hq⟩ := hza_to_nf h
    exact ⟨_, _, hq⟩
  · rintro ⟨K, E, h⟩
    letI : NFM K := ⟨E, h⟩
    exact ⟨_, _, Sm.isHZA_strU (K := K)⟩
end IZ
