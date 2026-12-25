/-
The hierarchy: the sets `J`, `P`, `e`, the shift `F`, and the axioms of the acyclic theory.
-/
import InternalZ.Direct.Base
import InternalZ.AcyclicTheory
namespace IZ.Dir
universe u
namespace Fr
variable {M : Type u} {E : M → M → Prop} {S : M → Prop} {j : M → M} (F : Fr E S j)
include F
open CS CS.Zt

abbrev V : Type u := F.bas.U
abbrev EV (a b : F.V) : Prop := F.bas.EU a b
noncomputable def tV (x : F.Xt) (z : F.Z) : F.V := ⟨(F.tt x z).1, 0, F.tt_B x z⟩
noncomputable def bV (z : F.Z) : F.V := ⟨(F.bb z).1, 0, F.bb_B z⟩
theorem tV_inj {x x' : F.Xt} {z z' : F.Z} (h : F.tV x z = F.tV x' z') : x = x' ∧ z = z' :=
  F.tt_inj (Subtype.ext (congrArg (fun v : F.V => v.1) h))
theorem bV_inj {z z' : F.Z} (h : F.bV z = F.bV z') : z = z' :=
  F.bb_inj (Subtype.ext (congrArg (fun v : F.V => v.1) h))
theorem tV_bV {x : F.Xt} {z z' : F.Z} (h : F.tV x z = F.bV z') : False :=
  F.tt_bb (Subtype.ext (congrArg (fun v : F.V => v.1) h))
theorem cases_B {v : F.V} (h : E v.1 F.BB) : ∃ z, (∃ x, v = F.tV x z) ∨ v = F.bV z := by
  obtain ⟨z, ⟨x, h⟩ | h⟩ := F.mem_BB.1 h
  · exact ⟨z, .inl ⟨x, Subtype.ext h⟩⟩
  · exact ⟨z, .inr (Subtype.ext h)⟩
theorem mem_base {u : F.V} {v : M} (hv : E v F.BB) : F.bas.Mem u.1 v ↔ SRel E F.ρ (F.sg u.1) (j v) := by
  refine (F.bas.mem_B hv).trans ⟨?_, fun h => ⟨_, F.sg_spec _, h⟩⟩
  rintro ⟨c, h1, h2⟩; rw [F.sg_iff.1 h1] at h2; exact h2
theorem mem_tV {u : F.V} {x : F.Xt} {z z' : F.Z} (h : F.cs.Nx z z') :
    F.EV u (F.tV x z') ↔ ∃ w, F.wi w x ∧ u = F.tV w z := by
  refine (F.mem_base (F.tt_B x z')).trans (F.ρ_tt.trans ⟨?_, ?_⟩)
  · rintro ⟨w, y, h1, h2, h3⟩
    rw [F.cs.nx_inj h h1]; exact ⟨w, h2, Subtype.ext h3⟩
  · rintro ⟨w, h2, rfl⟩; exact ⟨w, z, h, h2, rfl⟩
theorem mem_bV {u : F.V} {z z' : F.Z} (h : F.cs.Nx z z') : F.EV u (F.bV z') ↔ u = F.bV z := by
  refine (F.mem_base (F.bb_B z')).trans (F.ρ_bb.trans ⟨?_, ?_⟩)
  · rintro ⟨y, h1, h3⟩; rw [F.cs.nx_inj h h1]; exact Subtype.ext h3
  · rintro rfl; exact ⟨z, h, rfl⟩

/-- Comprehension by a stratified condition without `j`, bounded by a level. -/
theorem comp (n i : Nat) {p : M → Prop} (hp : Def E [i] (fun e => p e.1)) (hn : ∀ u, p u → E u (F.bas.D n)) :
    ∃ v : F.V, E v.1 (F.bas.D (n+1)) ∧ F.bas.St v.1 ∧ ∀ u : F.V, F.EV u v ↔ p u.1 := by
  obtain ⟨Y, _, hY⟩ := cmp F.h i hp (F.bas.D n)
  obtain ⟨v, h1, h2, h3⟩ := F.bas.code (n := n) (Y := Y) fun u hu => ((hY u).1 hu).1
  exact ⟨⟨v, _, h1⟩, h1, h2, fun u => (h3 u.1).trans ((hY u.1).trans ⟨fun h => h.2, fun h => ⟨hn _ h, h⟩⟩)⟩
theorem ext {a b : F.V} (h1 : F.bas.St a.1) (h2 : F.bas.St b.1) (h : ∀ u, F.EV u a ↔ F.EV u b) : a = b :=
  F.bas.extU' h1 h2 h
theorem st_of {a u : F.V} (h : F.EV u a) : F.bas.St a.1 := .inr ⟨u.1, h⟩
/-- An object whose members are of level `n` is of level `n + 1`, if it is nonempty. -/
theorem lv_of {a u : F.V} {n : Nat} (hu : F.EV u a) (h : ∀ u, F.EV u a → E u.1 (F.bas.D n)) :
    E a.1 (F.bas.D (n+1)) := by
  rcases F.bas.d_cases a.2.choose_spec with h1 | h1
  · exact F.bas.d_B _ h1
  · exact (F.bas.d_succ n).2 (.inr ⟨h1.1, fun w hw hn =>
      h (a.dn ((F.bas.mem_m h1.1).2 ⟨hw, hn⟩)) ((F.bas.mem_m h1.1).2 ⟨hw, hn⟩), h1.2⟩)

/-! ### The special objects -/
theorem emp_ex : ∃ v : F.V, F.bas.St v.1 ∧ ∀ u, ¬ F.EV u v := by
  haveI := F.h.ne
  obtain ⟨v, _, h1, h2⟩ := F.comp 0 0 (p := fun _ => False) (by st) fun _ h => h.elim
  exact ⟨v, h1, fun u hu => (h2 u).1 hu⟩
noncomputable def o : F.V := F.emp_ex.choose
theorem not_o (u : F.V) : ¬ F.EV u F.o := F.emp_ex.choose_spec.2 u
theorem m_o : E F.m F.o.1 := F.emp_ex.choose_spec.1.resolve_right fun ⟨_, h⟩ => F.not_o (F.o.dn h) h
theorem o_B : ¬ E F.o.1 F.BB := fun h => F.bas.m_v _ h F.m_o

theorem J_ex : ∃ v : F.V, F.bas.St v.1 ∧ ∀ u, F.EV u v ↔ ∃ z, u = F.bV z := by
  haveI := F.h.ne
  have k : ∀ u, (E u F.X ∧ ∃ c, E c F.Zs ∧ PP E F.p F.q u F.k1 c) ↔ ∃ z, u = (F.bb z).1 := fun u => by
    constructor
    · rintro ⟨hu, c, hc, h⟩
      obtain ⟨z, rfl⟩ := F.mem_Zs.1 hc
      exact ⟨z, (F.isB_iff hu z).1 h⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(F.bb z).2, _, F.mem_Zs.2 ⟨z, rfl⟩, (F.isB_iff (F.bb z).2 z).2 rfl⟩
  obtain ⟨v, _, h1, h2⟩ := F.comp 0 0 (p := fun u => E u F.X ∧ ∃ c, E c F.Zs ∧ PP E F.p F.q u F.k1 c)
    (by unfold PP; st) fun u h => by obtain ⟨z, rfl⟩ := (k u).1 h; exact F.bb_B z
  exact ⟨v, h1, fun u => (h2 u).trans ((k _).trans ⟨fun ⟨z, h⟩ => ⟨z, Subtype.ext h⟩, fun ⟨z, h⟩ => ⟨z, congrArg _ h⟩⟩)⟩
theorem isT_ex (u : M) (z : F.Z) : (∃ x, E x F.X ∧ F.IsT u x (F.enc z).1) ↔ ∃ x, u = (F.tt x z).1 :=
  ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, (F.isT_iff ⟨x, hx⟩ z).1 h⟩, fun ⟨x, h⟩ => ⟨x.1, x.2, (F.isT_iff x z).2 h⟩⟩
theorem tau_ex' (z : F.Z) : ∃ v : F.V, E v.1 (F.bas.D 1) ∧ F.bas.St v.1 ∧ ∀ u, F.EV u v ↔ ∃ x, u = F.tV x z := by
  haveI := F.h.ne
  obtain ⟨v, h0, h1, h2⟩ := F.comp 0 0 (p := fun u => ∃ x, E x F.X ∧ F.IsT u x (F.enc z).1)
    (by unfold IsT PP; st) fun u h => by obtain ⟨x, rfl⟩ := (F.isT_ex u z).1 h; exact F.tt_B x z
  exact ⟨v, h0, h1, fun u => (h2 u).trans ((F.isT_ex _ z).trans
    ⟨fun ⟨x, h⟩ => ⟨x, Subtype.ext h⟩, fun ⟨x, h⟩ => ⟨x, congrArg _ h⟩⟩)⟩
/-- The tier with label `z`. -/
noncomputable def tier (z : F.Z) : F.V := (F.tau_ex' z).choose
theorem tier_lv (z : F.Z) : E (F.tier z).1 (F.bas.D 1) := (F.tau_ex' z).choose_spec.1
theorem tier_st (z : F.Z) : F.bas.St (F.tier z).1 := (F.tau_ex' z).choose_spec.2.1
theorem mem_tier {u : F.V} {z : F.Z} : F.EV u (F.tier z) ↔ ∃ x, u = F.tV x z := (F.tau_ex' z).choose_spec.2.2 u

/-- `q` is the Kuratowski pair of `a` and `b`. -/
def OP (q a b : F.V) : Prop := ∀ z, F.EV z q ↔ (∀ w, F.EV w z ↔ w = a) ∨ ∀ w, F.EV w z ↔ w = a ∨ w = b
/-- A set of ordered pairs of objects gives a set of ordered pairs in the new structure. -/
theorem pairs {r : M} {n : Nat} (hr : ∀ a b, SRel E r a b → E a (F.bas.D n) ∧ E b (F.bas.D n)) :
    ∃ v : F.V, F.bas.St v.1 ∧ ∀ q, F.EV q v ↔ ∃ a b : F.V, SRel E r a.1 b.1 ∧ F.OP q a b := by
  haveI := F.h.ne
  let A := F.bas
  have g : ∀ {z a b : F.V}, E a.1 (A.D n) → E b.1 (A.D n) →
      ((∀ w, F.EV w z ↔ w = a) ∨ ∀ w, F.EV w z ↔ w = a ∨ w = b) → E z.1 (A.D (n+1)) := by
    rintro z a b ha hb (h | h)
    · exact F.lv_of ((h a).2 rfl) fun u hu => by rw [(h u).1 hu]; exact ha
    · refine F.lv_of ((h a).2 (.inl rfl)) fun u hu => ?_
      rcases (h u).1 hu with rfl | rfl <;> assumption
  have sgl : ∀ a : F.V, E a.1 (A.D n) → ∃ z : F.V, ∀ w, F.EV w z ↔ w = a := fun a ha => by
    obtain ⟨z, _, _, h⟩ := F.comp n 0 (p := fun u => u = a.1) (by st) (by rintro u rfl; exact ha)
    exact ⟨z, fun w => (h w).trans ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩⟩
  have g2 : ∀ {q a b : F.V}, E a.1 (A.D n) → E b.1 (A.D n) → F.OP q a b → E q.1 (A.D (n+2)) := by
    intro q a b ha hb h
    obtain ⟨z, hz⟩ := sgl a ha
    exact F.lv_of ((h z).2 (.inl hz)) fun u hu => g ha hb ((h u).1 hu)
  -- the two halves of the definition of a pair, for `z1 = j(z)`
  have t1 : ∀ z a : F.V, (∀ w, A.mS w (j z.1) ↔ w = a.1) ↔ ∀ w, F.EV w z ↔ w = a := fun z a => by
    constructor
    · exact fun h w => (h w.1).trans ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩
    · intro h w
      constructor
      · exact fun hw => congrArg Subtype.val ((h (z.dn hw)).1 hw)
      · rintro rfl; exact (h a).2 rfl
  have t2 : ∀ z a b : F.V, (∀ w, A.mS w (j z.1) ↔ w = a.1 ∨ w = b.1) ↔ ∀ w, F.EV w z ↔ w = a ∨ w = b := fun z a b => by
    constructor
    · exact fun h w => (h w.1).trans (or_congr ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩
        ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩)
    · intro h w
      constructor
      · exact fun hw => ((h (z.dn hw)).1 hw).imp (congrArg Subtype.val) (congrArg Subtype.val)
      · rintro (rfl | rfl)
        · exact (h a).2 (.inl rfl)
        · exact (h b).2 (.inr rfl)
  let R : M → M → M → Prop := fun q2 a b => ∀ z1, E z1 (j (A.D (n+1))) → (A.mSt 1 z1 q2 ↔
    (∀ w, A.mS w z1 ↔ w = a) ∨ ∀ w, A.mS w z1 ↔ w = a ∨ w = b)
  have t3 : ∀ q a b : F.V, E a.1 (A.D n) → E b.1 (A.D n) → E q.1 (A.D (n+2)) → (R (j (j q.1)) a.1 b.1 ↔ F.OP q a b) := by
    intro q a b ha hb hq
    constructor
    · intro h z
      by_cases hz : E z.1 (A.D (n+1))
      · have := h (j z.1) ((F.h.j_mem _ _).2 hz)
        exact (A.mSt_it 1 z.1 (j q.1)).symm.trans (this.trans (or_congr (t1 z a) (t2 z a b)))
      · exact ⟨fun h => absurd (A.mem_succ hq h) hz, fun h => absurd (g ha hb h) hz⟩
    · intro h z1 hz1
      obtain ⟨z, rfl⟩ := F.h.j_surj z1
      have hz := (F.h.j_mem _ _).1 hz1
      exact (A.mSt_it 1 z (j q.1)).trans ((h ⟨z, _, hz⟩).trans (or_congr (t1 ⟨z, _, hz⟩ a) (t2 ⟨z, _, hz⟩ a b)).symm)
  obtain ⟨W, _, hW⟩ := cmp F.h 2 (p := fun q2 => ∃ a b, SRel E r a b ∧ ∀ z1, E z1 (j (A.D (n+1))) → (A.mSt 1 z1 q2 ↔
    (∀ w, A.mS w z1 ↔ w = a) ∨ ∀ w, A.mS w z1 ↔ w = a ∨ w = b)) (by unfold Bas.mSt Bas.mS Sg; st) (j (j (A.D (n+2))))
  obtain ⟨W, rfl⟩ := F.h.j_surj W
  obtain ⟨W, rfl⟩ := F.h.j_surj W
  have hW : ∀ q : F.V, E q.1 W ↔ ∃ a b : F.V, SRel E r a.1 b.1 ∧ F.OP q a b := fun q => by
    rw [← F.h.j_mem, ← F.h.j_mem, hW, F.h.j_mem, F.h.j_mem]
    constructor
    · rintro ⟨hq, a, b, hab, h⟩
      have := hr a b hab
      exact ⟨⟨a, _, this.1⟩, ⟨b, _, this.2⟩, hab, (t3 q ⟨a, _, this.1⟩ ⟨b, _, this.2⟩ this.1 this.2 hq).1 h⟩
    · rintro ⟨a, b, hab, h⟩
      have := hr _ _ hab
      have hq := g2 this.1 this.2 h
      exact ⟨hq, _, _, hab, (t3 q a b this.1 this.2 hq).2 h⟩
  have hWr : ∀ u, E u W → E u (A.D (n+2)) := fun u hu => by
    have := ‹∀ x, E x (j (j W)) ↔ _› (j (j u))
    exact (F.h.j_mem _ _).1 ((F.h.j_mem _ _).1 (this.1 ((F.h.j_mem _ _).2 ((F.h.j_mem _ _).2 hu))).1)
  obtain ⟨v, h1, h2, h3⟩ := A.code hWr
  exact ⟨⟨v, _, h1⟩, h2, fun q => (h3 q.1).trans (hW q)⟩

theorem P_ex : ∃ v : F.V, F.bas.St v.1 ∧ ∀ q, F.EV q v ↔ ∃ z z', F.cs.Nx z z' ∧ F.OP q (F.bV z') (F.tier z) := by
  haveI := F.h.ne
  let A := F.bas
  obtain ⟨r, hr⟩ := rel_ex F.h 1 (R := fun y V => ∃ a z z', Sg E a z ∧ E z F.Zs ∧ SRel E F.ν a z' ∧
      E y (j F.X) ∧ PP E (j F.p) (j F.q) y (j F.k1) z' ∧ ∀ u, A.mS u V ↔ ∃ x, E x F.X ∧ F.IsT u x z)
    (by unfold Bas.mS IsT PP Sg; st) (j F.BB) (j (A.D 1))
  obtain ⟨r, rfl⟩ := F.h.j_surj r
  have key : ∀ a b : M, SRel E r a b ↔ ∃ z z', F.cs.Nx z z' ∧ a = (F.bb z').1 ∧ b = (F.tier z).1 := by
    intro a b
    have ht : ∀ z u, A.Mem u (F.tier z).1 ↔ ∃ x, E x F.X ∧ F.IsT u x (F.enc z).1 := fun z u => by
      rw [F.isT_ex]; constructor
      · intro h
        obtain ⟨x, e⟩ := F.mem_tier.1 (show F.EV ((F.tier z).dn h) (F.tier z) from h)
        exact ⟨x, congrArg Subtype.val e⟩
      · rintro ⟨x, rfl⟩; exact (F.mem_tier (u := F.tV x z)).2 ⟨x, rfl⟩
    rw [← F.srel_j, hr]
    constructor
    · rintro ⟨_, hb, c, z, z', h1, h2, h3, h4, h5, h6⟩
      obtain ⟨z, z', h, rfl, rfl⟩ := F.ν_ty h3
      have := sg_inj h1 (F.sg_spec _); subst this
      refine ⟨z, z', h, F.eq_j.1 ((F.isBj_iff h4 z').1 h5), ?_⟩
      have hb := (F.h.j_mem _ _).1 hb
      have hx := ((h6 (F.tt F.K0 z).1).2 ((F.isT_ex _ z).2 ⟨_, rfl⟩))
      exact A.st_ext hb (F.tier_lv z) (.inr ⟨_, hx⟩) (F.tier_st z) fun u => (h6 u).trans (ht z u).symm
    · rintro ⟨z, z', h, rfl, rfl⟩
      have k := (F.h.j_mem (F.bb z').1 F.X).2 (F.bb z').2
      exact ⟨(F.h.j_mem _ _).2 (F.bb_B z'), (F.h.j_mem _ _).2 (F.tier_lv z), _, _, _, F.sg_spec _,
        F.mem_Zs.2 ⟨z, rfl⟩, (F.ν_iff z z').2 h, k, (F.isBj_iff k z').2 rfl, ht z⟩
  obtain ⟨v, h1, h2⟩ := F.pairs (r := r) (n := 1) fun a b h => by
    obtain ⟨z, z', _, rfl, rfl⟩ := (key a b).1 h
    exact ⟨F.bas.d_B 1 (F.bb_B z'), F.tier_lv z⟩
  refine ⟨v, h1, fun q => (h2 q).trans ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, h, ho⟩
    obtain ⟨z, z', h1, e1, e2⟩ := (key _ _).1 h
    have e1 : a = F.bV z' := Subtype.ext e1
    have e2 : b = F.tier z := Subtype.ext e2
    subst e1; subst e2; exact ⟨z, z', h1, ho⟩
  · rintro ⟨z, z', h, ho⟩; exact ⟨_, _, (key _ _).2 ⟨z, z', h, rfl, rfl⟩, ho⟩

theorem x0_ex : ∃ x : F.Xt, ∀ w, ¬ F.wi w x := by
  haveI := F.h.ne
  obtain ⟨x, hx⟩ := F.wi_ex 0 (p := fun _ => False) (by st)
  exact ⟨x, fun w h => (hx w).1 h⟩
noncomputable def x0 : F.Xt := F.x0_ex.choose
theorem x0_uniq {x : F.Xt} (h : ∀ w, ¬ F.wi w x) : x = F.x0 :=
  F.wi_ext fun w => ⟨fun h' => absurd h' (h w), fun h' => absurd h' (F.x0_ex.choose_spec w)⟩
theorem e_ex : ∃ v : F.V, F.bas.St v.1 ∧ ∀ q, F.EV q v ↔ ∃ z, F.OP q (F.bV z) (F.tV F.x0 z) := by
  haveI := F.h.ne
  obtain ⟨r, hr⟩ := rel_ex F.h 0 (R := fun a b => ∃ z, E z F.Zs ∧ E a F.X ∧ PP E F.p F.q a F.k1 z ∧ F.IsT b F.x0.1 z)
    (by unfold IsT PP; st) F.BB F.BB
  have key : ∀ a b : M, SRel E r a b ↔ ∃ z, a = (F.bb z).1 ∧ b = (F.tt F.x0 z).1 := fun a b => by
    rw [hr]; constructor
    · rintro ⟨_, _, z, hz, h1, h2, h3⟩
      obtain ⟨z, rfl⟩ := F.mem_Zs.1 hz
      exact ⟨z, (F.isB_iff h1 z).1 h2, (F.isT_iff _ z).1 h3⟩
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨F.bb_B z, F.tt_B _ z, _, F.mem_Zs.2 ⟨z, rfl⟩, (F.bb z).2, (F.isB_iff (F.bb z).2 z).2 rfl,
        (F.isT_iff _ z).2 rfl⟩
  obtain ⟨v, h1, h2⟩ := F.pairs (r := r) (n := 0) fun a b h => by
    obtain ⟨z, rfl, rfl⟩ := (key a b).1 h; exact ⟨F.bb_B z, F.tt_B _ z⟩
  refine ⟨v, h1, fun q => (h2 q).trans ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, h, ho⟩
    obtain ⟨z, e1, e2⟩ := (key _ _).1 h
    have e1 : a = F.bV z := Subtype.ext e1
    have e2 : b = F.tV F.x0 z := Subtype.ext e2
    subst e1; subst e2; exact ⟨z, ho⟩
  · rintro ⟨z, ho⟩; exact ⟨_, _, (key _ _).2 ⟨z, rfl, rfl⟩, ho⟩

/-- The coherent shift. -/
noncomputable def FF (v : F.V) : F.V :=
  open Classical in
  if h : ∃ x z z', F.cs.Nx z z' ∧ v = F.tV x z then F.tV h.choose h.choose_spec.choose_spec.choose else v
theorem FF_tt {x : F.Xt} {z z' : F.Z} (h : F.cs.Nx z z') : F.FF (F.tV x z) = F.tV x z' := by
  have hh : ∃ x' w w', F.cs.Nx w w' ∧ F.tV x z = F.tV x' w := ⟨x, z, z', h, rfl⟩
  have key : ∀ a b c, F.cs.Nx b c → F.tV x z = F.tV a b → F.tV a c = F.tV x z' := fun a b c h1 h2 => by
    obtain ⟨rfl, rfl⟩ := F.tV_inj h2
    rw [F.cs.nx_fun h h1]
  unfold FF; rw [dite_eq_left hh]
  exact key _ _ _ hh.choose_spec.choose_spec.choose_spec.1 hh.choose_spec.choose_spec.choose_spec.2
theorem FF_out {v : F.V} (h : ¬ ∃ x z, v = F.tV x z) : F.FF v = v := by
  unfold FF; rw [dite_eq_right fun ⟨x, z, _, _, e⟩ => h ⟨x, z, e⟩]

noncomputable def str : Str F.V where
  mem := F.EV
  emp := F.o
  J := F.J_ex.choose
  P := F.P_ex.choose
  e := F.e_ex.choose
  F := F.FF
theorem mem_J {b : F.V} : F.EV b F.str.J ↔ ∃ z, b = F.bV z := F.J_ex.choose_spec.2 _
theorem mem_P {q : F.V} : F.EV q F.str.P ↔ ∃ z z', F.cs.Nx z z' ∧ F.str.OPair q (F.bV z') (F.tier z) :=
  F.P_ex.choose_spec.2 _
theorem mem_e {q : F.V} : F.EV q F.str.e ↔ ∃ z, F.str.OPair q (F.bV z) (F.tV F.x0 z) := F.e_ex.choose_spec.2 _
theorem isSet_iff {x : F.V} : F.str.IsSet x ↔ F.bas.St x.1 := by
  constructor
  · rintro (rfl | ⟨y, hy⟩)
    · exact .inl F.m_o
    · exact F.st_of hy
  · intro h
    by_cases hn : ∃ u, F.EV u x
    · exact .inr hn
    · exact .inl (F.ext h (.inl F.m_o) fun u => ⟨fun hu => absurd ⟨u, hu⟩ hn, fun hu => absurd hu (F.not_o u)⟩)
theorem upair (a b : F.V) : ∃ s, F.str.IsSet s ∧ F.str.UPair s a b := by
  haveI := F.h.ne
  obtain ⟨n, h1, h2⟩ := F.bas.lvU a b
  obtain ⟨s, _, hs, h⟩ := F.comp n 0 (p := fun u => u = a.1 ∨ u = b.1) (by st)
    (by rintro u (rfl | rfl) <;> assumption)
  exact ⟨s, F.isSet_iff.2 hs, fun z => (h z).trans
    (or_congr ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩ ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩)⟩
theorem ep : F.str.EP := ⟨fun _ _ h1 h2 => F.ext (F.isSet_iff.1 h1) (F.isSet_iff.1 h2), F.upair⟩
theorem app_P {a p : F.V} : F.str.App F.str.P a p ↔ ∃ z z', F.cs.Nx z z' ∧ a = F.bV z' ∧ p = F.tier z := by
  constructor
  · rintro ⟨q, hq, ho⟩
    obtain ⟨z, z', h, ho'⟩ := F.mem_P.1 hq
    obtain ⟨rfl, rfl⟩ := opair_inj F.ep ho ho'
    exact ⟨z, z', h, rfl, rfl⟩
  · rintro ⟨z, z', h, rfl, rfl⟩
    obtain ⟨q, _, hq⟩ := opair_ex F.ep (F.bV z') (F.tier z)
    exact ⟨q, F.mem_P.2 ⟨z, z', h, hq⟩, hq⟩
theorem app_e {a y : F.V} : F.str.App F.str.e a y ↔ ∃ z, a = F.bV z ∧ y = F.tV F.x0 z := by
  constructor
  · rintro ⟨q, hq, ho⟩
    obtain ⟨z, ho'⟩ := F.mem_e.1 hq
    obtain ⟨rfl, rfl⟩ := opair_inj F.ep ho ho'
    exact ⟨z, rfl, rfl⟩
  · rintro ⟨z, rfl, rfl⟩
    obtain ⟨q, _, hq⟩ := opair_ex F.ep (F.bV z) (F.tV F.x0 z)
    exact ⟨q, F.mem_e.2 ⟨z, hq⟩, hq⟩
theorem sing_bb {s : F.V} {z : F.Z} (h : F.str.Sing s (F.bV z)) : ∃ z', F.cs.Nx z z' ∧ s = F.bV z' := by
  obtain ⟨z', hz'⟩ := F.cs.nx_ex z
  exact ⟨z', hz', sing_uniq F.ep h fun w => F.mem_bV hz'⟩
theorem hier_iff {x : F.V} : F.str.Hier x ↔ ∃ w z, x = F.tV w z := by
  constructor
  · rintro ⟨p, ⟨a, _, hp⟩, hx⟩
    obtain ⟨z, z', h, _, rfl⟩ := F.app_P.1 hp
    obtain ⟨w, hw⟩ := F.mem_tier.1 hx
    exact ⟨w, z, hw⟩
  · rintro ⟨w, z, rfl⟩
    obtain ⟨z', hz'⟩ := F.cs.nx_ex z
    exact ⟨F.tier z, ⟨F.bV z', F.mem_J.2 ⟨z', rfl⟩, F.app_P.2 ⟨z, z', hz', rfl, rfl⟩⟩, F.mem_tier.2 ⟨w, rfl⟩⟩
theorem funJ_P : F.str.FunJ F.str.P := by
  refine ⟨F.isSet_iff.2 F.P_ex.choose_spec.1, fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨z, z', h, ho⟩ := F.mem_P.1 hp
    exact ⟨_, _, F.mem_J.2 ⟨z', rfl⟩, ho⟩
  · obtain ⟨z', rfl⟩ := F.mem_J.1 ha
    obtain ⟨z, h⟩ := F.cs.nx_ex' z'
    refine ⟨F.tier z, F.app_P.2 ⟨z, z', h, rfl, rfl⟩, fun y hy => ?_⟩
    obtain ⟨w, w', h', e1, rfl⟩ := F.app_P.1 hy
    rw [← F.bV_inj e1] at h'
    rw [F.cs.nx_inj h h']
theorem funJ_e : F.str.FunJ F.str.e := by
  refine ⟨F.isSet_iff.2 F.e_ex.choose_spec.1, fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨z, ho⟩ := F.mem_e.1 hp
    exact ⟨_, _, F.mem_J.2 ⟨z, rfl⟩, ho⟩
  · obtain ⟨z, rfl⟩ := F.mem_J.1 ha
    refine ⟨F.tV F.x0 z, F.app_e.2 ⟨z, rfl, rfl⟩, fun y hy => ?_⟩
    obtain ⟨w, e1, e2⟩ := F.app_e.1 hy
    rw [e2, ← F.bV_inj e1]

/-- `J` is infinite. -/
theorem J_inf : ¬ F.str.Finite F.str.J := by
  haveI := F.h.ne
  intro h
  let A := F.bas
  let q : M → M → Prop := fun n u => ∃ k c, E k F.Ns ∧ F.Le n k ∧ E c F.X ∧ PP E F.p F.q c F.k0 k ∧ E u F.X ∧
    PP E F.p F.q u F.k1 c
  have hq : ∀ n u, q n u ↔ ∃ k : F.Nt, F.Le n k.1 ∧ u = (F.bb (pos k)).1 := fun n u => by
    constructor
    · rintro ⟨k, c, h1, h2, h3, h4, h5, h6⟩
      have := (F.pp_iff h3 F.K0 (Nt.x ⟨k, h1⟩)).1 h4; subst this
      exact ⟨⟨k, h1⟩, h2, (F.isB_iff h5 (pos ⟨k, h1⟩)).1 h6⟩
    · rintro ⟨k, h, rfl⟩
      exact ⟨k.1, (F.enc (pos k)).1, k.2, h, (F.enc _).2, F.pp_spec F.K0 k.x, (F.bb _).2, F.pp_spec F.K1 _⟩
  have hqB : ∀ n u, q n u → E u (A.D 0) := fun n u h => by
    obtain ⟨k, _, rfl⟩ := (hq n u).1 h; exact F.bb_B _
  have ex : ∀ n : F.Nt, ∃ y : F.V, E y.1 (A.D 1) ∧ ∀ u : F.V, F.EV u y ↔ ∃ k : F.Nt, F.Le n.1 k.1 ∧ u = F.bV (pos k) := by
    intro n
    obtain ⟨y, h1, _, h2⟩ := F.comp 0 0 (p := fun u => q n.1 u) (by unfold q Le Cl PP; st) (hqB _)
    exact ⟨y, h1, fun u => (h2 u).trans ((hq _ _).trans
      ⟨fun ⟨k, h, e⟩ => ⟨k, h, Subtype.ext e⟩, fun ⟨k, h, e⟩ => ⟨k, h, congrArg _ e⟩⟩)⟩
  obtain ⟨W, _, hW⟩ := cmp F.h 1 (p := fun V => ∃ n, E n F.Ns ∧ ∀ u, A.mS u V ↔ ∃ k c, E k F.Ns ∧ F.Le n k ∧ E c F.X ∧
    PP E F.p F.q c F.k0 k ∧ E u F.X ∧ PP E F.p F.q u F.k1 c) (by unfold Bas.mS Le Cl PP Sg; st) (j (A.D 1))
  obtain ⟨W, rfl⟩ := F.h.j_surj W
  have hW : ∀ y : F.V, E y.1 W ↔ ∃ n : F.Nt, ∀ u : F.V, F.EV u y ↔ ∃ k : F.Nt, F.Le n.1 k.1 ∧ u = F.bV (pos k) := by
    intro y
    rw [← F.h.j_mem, hW, F.h.j_mem]
    have t : ∀ n : F.Nt, (∀ u, A.mS u (j y.1) ↔ q n.1 u) ↔
        ∀ u : F.V, F.EV u y ↔ ∃ k : F.Nt, F.Le n.1 k.1 ∧ u = F.bV (pos k) := fun n => by
      constructor
      · exact fun h u => (h u.1).trans ((hq _ _).trans
          ⟨fun ⟨k, h, e⟩ => ⟨k, h, Subtype.ext e⟩, fun ⟨k, h, e⟩ => ⟨k, h, congrArg _ e⟩⟩)
      · intro h u
        rw [hq]
        constructor
        · intro hu
          obtain ⟨k, h1, e⟩ := (h (y.dn hu)).1 hu
          exact ⟨k, h1, congrArg Subtype.val e⟩
        · rintro ⟨k, h1, rfl⟩; exact (h (F.bV (pos k))).2 ⟨k, h1, rfl⟩
    constructor
    · rintro ⟨_, n, hn, h⟩; exact ⟨⟨n, hn⟩, (t ⟨n, hn⟩).1 h⟩
    · rintro ⟨n, h⟩
      refine ⟨F.lv_of ((h (F.bV (pos n))).2 ⟨n, F.cs.le_rfl n, rfl⟩) fun u hu => ?_, n.1, n.2, (t n).2 h⟩
      obtain ⟨k, _, rfl⟩ := (h u).1 hu
      exact F.bb_B _
  have hWr : ∀ u, E u W → E u (A.D 1) := fun u hu => by
    have := ‹∀ x, E x (j W) ↔ _› (j u)
    exact (F.h.j_mem _ _).1 (this.1 ((F.h.j_mem _ _).2 hu)).1
  obtain ⟨Y, h1, _, h3⟩ := A.code hWr
  let Y' : F.V := ⟨Y, _, h1⟩
  have hY : ∀ y : F.V, F.EV y Y' ↔ ∃ n : F.Nt, ∀ u : F.V, F.EV u y ↔ ∃ k : F.Nt, F.Le n.1 k.1 ∧ u = F.bV (pos k) :=
    fun y => (h3 y.1).trans (hW y)
  obtain ⟨y0, _, h0⟩ := ex F.nz
  obtain ⟨y, hy, hmin⟩ := h Y' ⟨y0, (hY _).2 ⟨_, h0⟩⟩ (fun y hy => by
    obtain ⟨n, h1⟩ := (hY _).1 hy
    refine ⟨.inr ⟨_, (h1 _).2 ⟨n, F.cs.le_rfl n, rfl⟩⟩, fun u hu => ?_⟩
    obtain ⟨k, _, e⟩ := (h1 _).1 hu
    exact F.mem_J.2 ⟨_, e⟩)
  obtain ⟨n, h1⟩ := (hY _).1 hy
  obtain ⟨y', _, h2⟩ := ex (F.ns n)
  have := hmin y' ((hY _).2 ⟨_, h2⟩) (fun u hu => by
    obtain ⟨k, hle, e⟩ := (h2 _).1 hu
    exact (h1 _).2 ⟨k, F.cs.le_trans (F.cs.le_succ n) hle, e⟩)
  obtain ⟨k, hle, e⟩ := (h2 _).1 (this (F.bV (pos n)) ((h1 _).2 ⟨n, F.cs.le_rfl n, rfl⟩))
  cases F.bV_inj e
  exact F.cs.not_s_le n hle

theorem core : F.str.Core where
  ext := F.ep.ext
  empty := F.not_o
  pairing := F.upair
  union x := by
    haveI := F.h.ne
    let A := F.bas
    obtain ⟨n, hn⟩ := x.2
    obtain ⟨X, hX⟩ := A.ext_set x
    obtain ⟨W, _, hW⟩ := cmp F.h 1 (p := fun u' => ∃ y, E y (j X) ∧ A.mS u' y) (by unfold Bas.mS Sg; st) (A.D n)
    have hW : ∀ u, E u W ↔ ∃ y, A.Mem y x.1 ∧ A.Mem u y := fun u => by
      rw [hW]; constructor
      · rintro ⟨_, y, hy, h⟩
        obtain ⟨y, rfl⟩ := F.h.j_surj y
        exact ⟨y, (hX y).1 ((F.h.j_mem _ _).1 hy), h⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨A.mem_D (A.mem_D hn hy) h, j y, (F.h.j_mem _ _).2 ((hX y).2 hy), h⟩
    obtain ⟨s, h1, h2, h3⟩ := A.code (n := n) (Y := W) fun u hu => by
      obtain ⟨y, hy, h⟩ := (hW u).1 hu; exact A.mem_D (A.mem_D hn hy) h
    exact ⟨⟨s, _, h1⟩, F.isSet_iff.2 h2, fun z => ((h3 z.1).trans (hW z.1)).trans
      ⟨fun ⟨y, h, h'⟩ => ⟨x.dn h, h', h⟩, fun ⟨y, h, h'⟩ => ⟨y.1, h', h⟩⟩⟩
  power x := by
    haveI := F.h.ne
    let A := F.bas
    obtain ⟨n, hn⟩ := x.2
    obtain ⟨X, hX⟩ := A.ext_set x
    obtain ⟨W, _, hW⟩ := cmp F.h 1 (p := fun y => ∀ u, A.mS u y → E u X) (by unfold Bas.mS Sg; st) (j (A.D (n+1)))
    obtain ⟨W, rfl⟩ := F.h.j_surj W
    have hW : ∀ y, E y W ↔ E y (A.D (n+1)) ∧ ∀ u, A.Mem u y → A.Mem u x.1 := fun y => by
      rw [← F.h.j_mem, hW, F.h.j_mem]; simp only [hX]
    obtain ⟨s, h1, h2, h3⟩ := A.code (n := n+1) (Y := W) fun u hu => ((hW u).1 hu).1
    refine ⟨⟨s, _, h1⟩, F.isSet_iff.2 h2, fun z => ((h3 z.1).trans (hW z.1)).trans
      ⟨fun h u hu => h.2 u.1 hu, fun h => ?_⟩⟩
    refine ⟨?_, fun u hu => h (z.dn hu) hu⟩
    rcases A.d_cases z.2.choose_spec with h4 | h4
    · exact A.d_B _ h4
    · exact (A.d_succ n).2 (.inr ⟨h4.1, fun w hw hne => by
        have hw : A.Mem w z.1 := (A.mem_m h4.1).2 ⟨hw, hne⟩
        exact A.mem_D hn (h (z.dn hw) hw), h4.2⟩)
  J_set := F.isSet_iff.2 F.J_ex.choose_spec.1
  J_ne := ⟨F.bV (pos F.nz), F.mem_J.2 ⟨_, rfl⟩⟩
  J_pred a ha := by
    obtain ⟨z', rfl⟩ := F.mem_J.1 ha
    obtain ⟨z, h⟩ := F.cs.nx_ex' z'
    exact ⟨F.bV z, F.mem_J.2 ⟨z, rfl⟩, fun w => F.mem_bV h⟩
  J_succ a s ha hs := by
    obtain ⟨z, rfl⟩ := F.mem_J.1 ha
    obtain ⟨z', h, e'⟩ := F.sing_bb hs
    exact F.mem_J.2 ⟨z', e'⟩
  J_chain C hC hcl := by
    haveI := F.h.ne
    obtain ⟨Y, hY⟩ := F.bas.ext_set C
    have hi : F.cs.IZt fun z => F.EV (F.bV z) C := by
      constructor
      · refine F.in_congr (F.in_of 0 (p := fun n => ∃ c u, E c F.X ∧ E u F.X ∧ PP E F.p F.q c F.k0 n ∧
          PP E F.p F.q u F.k1 c ∧ E u Y) (by unfold PP; st)) fun n => ⟨?_, fun h => ?_⟩
        · rintro ⟨c, u, h1, h2, h3, h4, h5⟩
          have := (F.pp_iff h1 F.K0 n.x).1 h3; subst this
          have := (F.isB_iff h2 (pos n)).1 h4; subst this
          exact (hY _).1 h5
        · exact ⟨_, _, (F.enc (pos n)).2, (F.bb (pos n)).2, F.pp_spec F.K0 n.x, F.pp_spec F.K1 _, (hY _).2 h⟩
      · refine F.in_congr (F.in_of 0 (p := fun n => ∃ c u, E c F.X ∧ E u F.X ∧ PP E F.p F.q c F.k1 n ∧
          PP E F.p F.q u F.k1 c ∧ E u Y) (by unfold PP; st)) fun n => ⟨?_, fun h => ?_⟩
        · rintro ⟨c, u, h1, h2, h3, h4, h5⟩
          have := (F.pp_iff h1 F.K1 n.x).1 h3; subst this
          have := (F.isB_iff h2 (neg n)).1 h4; subst this
          exact (hY _).1 h5
        · exact ⟨_, _, (F.enc (neg n)).2, (F.bb (neg n)).2, F.pp_spec F.K1 n.x, F.pp_spec F.K1 _, (hY _).2 h⟩
    rcases F.cs.chain hi fun z z' h => hcl (F.bV z) (F.bV z') (F.mem_J.2 ⟨z, rfl⟩) fun w => F.mem_bV h with h | h
    · refine .inr fun a ha => ?_
      obtain ⟨z, rfl⟩ := F.mem_J.1 ha; exact h z
    · refine .inl fun x hx => ?_
      obtain ⟨z, rfl⟩ := F.mem_J.1 (hC x hx); exact h z hx
  J_inf := F.J_inf
  e_fun := F.funJ_e
  e_inj a b y ha hb := by
    obtain ⟨z, rfl, e2⟩ := F.app_e.1 ha
    obtain ⟨w, rfl, e4⟩ := F.app_e.1 hb
    rw [(F.tV_inj (e2.symm.trans e4)).2]
  e_ur x := by
    rw [F.isSet_iff]
    constructor
    · intro h
      have hn : ∀ u, ¬ F.EV u x := fun u h' => h (F.st_of h')
      have hB := (F.bas.d_cases x.2.choose_spec).resolve_right fun h1 => h (.inl h1.1)
      obtain ⟨z, ⟨y, rfl⟩ | rfl⟩ := F.cases_B hB <;> obtain ⟨w, hw⟩ := F.cs.nx_ex' z
      · have : y = F.x0 := F.x0_uniq fun t ht => hn _ ((F.mem_tV hw).2 ⟨t, ht, rfl⟩)
        exact ⟨F.bV z, F.mem_J.2 ⟨z, rfl⟩, F.app_e.2 ⟨z, rfl, by rw [this]⟩⟩
      · exact absurd ((F.mem_bV hw).2 rfl) (hn _)
    · rintro ⟨a, _, hx⟩ h
      obtain ⟨z, _, rfl⟩ := F.app_e.1 hx
      obtain ⟨w, hw⟩ := F.cs.nx_ex' z
      rcases h with h | ⟨u, hu⟩
      · exact F.bas.m_v _ (F.tt_B _ _) h
      · obtain ⟨t, ht, _⟩ := (F.mem_tV hw).1 (show F.EV ((F.tV F.x0 z).dn hu) _ from hu)
        exact F.x0_ex.choose_spec t ht
  P_fun := F.funJ_P
  P_set p hp := by
    obtain ⟨a, _, hp⟩ := hp
    obtain ⟨z, _, h, _, rfl⟩ := F.app_P.1 hp
    exact F.isSet_iff.2 (F.tier_st z)
  P_step a s p p' u ha hs hp hp' hu := by
    haveI := F.h.ne
    obtain ⟨z, z1, h, rfl, rfl⟩ := F.app_P.1 hp
    obtain ⟨z2, h2, rfl⟩ := F.sing_bb hs
    obtain ⟨z3, z4, h3, e4, rfl⟩ := F.app_P.1 hp'
    rw [← F.bV_inj e4] at h3
    have := F.cs.nx_inj h2 h3; subst this
    obtain ⟨z5, e6, rfl⟩ := F.app_e.1 hu
    have := F.bV_inj e6; subst this
    intro x
    constructor
    · intro hx
      obtain ⟨w, rfl⟩ := F.mem_tier.1 hx
      by_cases hn : ∃ t, F.wi t w
      · obtain ⟨t, ht⟩ := hn
        refine .inl ⟨⟨F.tV t z, (F.mem_tV h).2 ⟨t, ht, rfl⟩⟩, fun y hy => ?_⟩
        obtain ⟨t, _, e⟩ := (F.mem_tV h).1 hy
        exact F.mem_tier.2 ⟨t, e⟩
      · rw [F.x0_uniq fun t ht => hn ⟨t, ht⟩]; exact .inr rfl
    · rintro (⟨⟨y0, hn⟩, hsub⟩ | rfl)
      · obtain ⟨Y, hY⟩ := F.bas.ext_set x
        obtain ⟨w, hw⟩ := F.wi_ex 0 (p := fun t => ∃ c, F.IsT c t (F.enc z).1 ∧ E c Y) (by unfold IsT PP; st)
        have hw : ∀ t, F.wi t w ↔ F.EV (F.tV t z) x := fun t => (hw t).trans
          ⟨fun ⟨c, h1, h2⟩ => (hY _).1 ((F.isT_iff t z).1 h1 ▸ h2), fun h => ⟨_, (F.isT_iff t z).2 rfl, (hY _).2 h⟩⟩
        have key : ∀ y, F.EV y x ↔ F.EV y (F.tV w z1) := fun y => by
          rw [F.mem_tV h]; constructor
          · intro hy
            obtain ⟨t, rfl⟩ := F.mem_tier.1 (hsub y hy)
            exact ⟨t, (hw t).2 hy, rfl⟩
          · rintro ⟨t, ht, rfl⟩; exact (hw t).1 ht
        exact F.mem_tier.2 ⟨w, F.ext (F.st_of hn) (F.st_of ((key _).1 hn)) key⟩
      · exact F.mem_tier.2 ⟨_, rfl⟩
  P_disj a b p q x hp hq h1 h2 := by
    obtain ⟨z, z', h, rfl, rfl⟩ := F.app_P.1 hp
    obtain ⟨w, w', h', rfl, rfl⟩ := F.app_P.1 hq
    obtain ⟨t, et⟩ := F.mem_tier.1 h1
    obtain ⟨t', et'⟩ := F.mem_tier.1 h2
    rw [← (F.tV_inj (et.symm.trans et')).2] at h'
    rw [F.cs.nx_fun h h']
  P_emp h := by
    obtain ⟨w, z, e⟩ := F.hier_iff.1 h
    have e : F.o = F.tV w z := e
    exact F.o_B (by rw [e]; exact F.tt_B w z)
  P_J a ha h := by
    obtain ⟨w, z, e⟩ := F.hier_iff.1 h
    obtain ⟨z', e'⟩ := F.mem_J.1 ha
    exact F.tV_bV (e.symm.trans e')
  F_bij a s p p' ha hs hp hp' := by
    obtain ⟨z, z1, h, rfl, rfl⟩ := F.app_P.1 hp
    obtain ⟨z2, h2, rfl⟩ := F.sing_bb hs
    obtain ⟨z3, z4, h3, e4, rfl⟩ := F.app_P.1 hp'
    rw [← F.bV_inj e4] at h3
    have := F.cs.nx_inj h2 h3; subst this
    refine ⟨fun x hx => ?_, fun x y hx hy e => ?_, fun y hy => ?_⟩
    · obtain ⟨t, rfl⟩ := F.mem_tier.1 hx
      exact F.mem_tier.2 ⟨t, F.FF_tt h⟩
    · obtain ⟨t, rfl⟩ := F.mem_tier.1 hx
      obtain ⟨t', rfl⟩ := F.mem_tier.1 hy
      have e : F.FF _ = F.FF _ := e
      rw [F.FF_tt h, F.FF_tt h] at e
      rw [(F.tV_inj e).1]
    · obtain ⟨t, rfl⟩ := F.mem_tier.1 hy
      exact ⟨F.tV t z, F.mem_tier.2 ⟨t, rfl⟩, F.FF_tt h⟩
  F_coh x hx y := by
    obtain ⟨w, z, rfl⟩ := F.hier_iff.1 hx
    obtain ⟨z0, h0⟩ := F.cs.nx_ex' z
    obtain ⟨z1, h1⟩ := F.cs.nx_ex z
    show F.EV y (F.FF (F.tV w z)) ↔ ∃ u, F.EV u (F.tV w z) ∧ y = F.FF u
    rw [F.FF_tt h1, F.mem_tV h1]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨F.tV t z0, (F.mem_tV h0).2 ⟨t, ht, rfl⟩, (F.FF_tt h0).symm⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (F.mem_tV h0).1 hu
      exact ⟨t, ht, F.FF_tt h0⟩
  F_out x hx := F.FF_out fun ⟨w, z, e⟩ => hx (F.hier_iff.2 ⟨w, z, e⟩)

/-- A transitive set that includes every base object with label `z` and contains none. -/
theorem trans_D (z : F.Z) : ∃ t : F.V, F.str.Trans t ∧
    ∀ x : F.V, (x = F.bV z ∨ ∃ w, x = F.tV w z) → F.str.Sub x t ∧ ¬ F.str.mem x t := by
  haveI := F.h.ne
  obtain ⟨p, ⟨⟨C1, hC1⟩, C2, hC2⟩, c2, c3, c4⟩ := F.cs.cut z
  let r : M → Prop := fun u => ∃ n c, E n F.Ns ∧ E c F.X ∧ ((PP E F.p F.q c F.k0 n ∧ E n C1) ∨
    (PP E F.p F.q c F.k1 n ∧ E n C2)) ∧ ((E u F.X ∧ PP E F.p F.q u F.k1 c) ∨ ∃ x, E x F.X ∧ F.IsT u x c)
  have hr : ∀ u, r u ↔ ∃ y, p y ∧ (u = (F.bb y).1 ∨ ∃ x, u = (F.tt x y).1) := fun u => by
    have k : ∀ y : F.Z, ((E u F.X ∧ PP E F.p F.q u F.k1 (F.enc y).1) ∨ ∃ x, E x F.X ∧ F.IsT u x (F.enc y).1) ↔
        (u = (F.bb y).1 ∨ ∃ x, u = (F.tt x y).1) := fun y => by
      rw [F.isT_ex]
      exact or_congr ⟨fun h => (F.isB_iff h.1 y).1 h.2, by rintro rfl; exact ⟨(F.bb y).2, F.pp_spec F.K1 _⟩⟩ Iff.rfl
    constructor
    · rintro ⟨n, c, hn, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩
      · have := (F.pp_iff hc F.K0 (Nt.x ⟨n, hn⟩)).1 h1; subst this
        exact ⟨pos ⟨n, hn⟩, (hC1 _).2 h2, (k (pos ⟨n, hn⟩)).1 h3⟩
      · have := (F.pp_iff hc F.K1 (Nt.x ⟨n, hn⟩)).1 h1; subst this
        exact ⟨neg ⟨n, hn⟩, (hC2 _).2 h2, (k (neg ⟨n, hn⟩)).1 h3⟩
    · rintro ⟨y, hy, h⟩
      cases y with
      | pos n => exact ⟨n.1, _, n.2, (F.enc (pos n)).2, .inl ⟨F.pp_spec F.K0 n.x, (hC1 n).1 hy⟩, (k _).2 h⟩
      | neg n => exact ⟨n.1, _, n.2, (F.enc (neg n)).2, .inr ⟨F.pp_spec F.K1 n.x, (hC2 n).1 hy⟩, (k _).2 h⟩
  obtain ⟨t, _, _, ht⟩ := F.comp 0 0 (p := r) (by unfold r IsT PP; st) fun u h => by
    obtain ⟨y, _, rfl | ⟨x, rfl⟩⟩ := (hr u).1 h
    · exact F.bb_B y
    · exact F.tt_B x y
  have ht : ∀ u : F.V, F.EV u t ↔ ∃ y, p y ∧ (u = F.bV y ∨ ∃ x, u = F.tV x y) := fun u => (ht u).trans ((hr _).trans
    ⟨fun ⟨y, h, h'⟩ => ⟨y, h, h'.imp Subtype.ext (Exists.imp fun _ => Subtype.ext)⟩,
      fun ⟨y, h, h'⟩ => ⟨y, h, h'.imp (congrArg _) (Exists.imp fun _ => congrArg _)⟩⟩)
  have key : ∀ (y : F.Z) (x u : F.V), (∀ y', F.cs.Nx y' y → p y') → (x = F.bV y ∨ ∃ w, x = F.tV w y) →
      F.EV u x → F.EV u t := by
    intro y x u hC hx hu
    obtain ⟨y', hy'⟩ := F.cs.nx_ex' y
    rcases hx with rfl | ⟨w, rfl⟩
    · exact (ht _).2 ⟨y', hC y' hy', .inl ((F.mem_bV hy').1 hu)⟩
    · obtain ⟨s, _, hs⟩ := (F.mem_tV hy').1 hu
      exact (ht _).2 ⟨y', hC y' hy', .inr ⟨s, hs⟩⟩
  refine ⟨t, fun x hx u hu => ?_, fun x hx => ⟨fun u hu => key z x u c3 hx hu, fun h => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (ht _).1 hx
    exact key y x u (fun y' h => c4 y y' hy h) hx hu
  · obtain ⟨y, hy, h⟩ := (ht _).1 h
    have : z = y := by
      rcases hx with rfl | ⟨w, rfl⟩ <;> rcases h with h | ⟨w', h⟩
      · exact F.bV_inj h
      · exact (F.tV_bV h.symm).elim
      · exact (F.tV_bV h).elim
      · exact (F.tV_inj h).2
    exact c2 (this ▸ hy)

/-- Every object of the new structure is acyclic. -/
theorem acyc : ∀ x, F.str.Acyc x := by
  haveI := F.h.ne
  refine acyc_iff.2 fun x => ?_
  obtain ⟨n, hn⟩ := x.2
  induction n with
  | zero =>
    obtain ⟨z, h⟩ := F.cases_B hn
    obtain ⟨t, h1, h2⟩ := F.trans_D z
    exact ⟨t, h1, h2 x h.symm⟩
  | succ n ih =>
    by_cases h : E x.1 (F.bas.D n)
    · exact ih h
    · obtain ⟨t, _, _, ht⟩ := F.comp n 0 (p := fun u => E u (F.bas.D n)) (by st) fun _ h => h
      exact ⟨t, fun y hy u hu => (ht _).2 (F.bas.mem_D ((ht _).1 hy) hu),
        fun u hu => (ht _).2 (F.bas.mem_succ hn hu), fun hh => h ((ht _).1 hh)⟩

theorem isHZA : IsHZA F.str :=
  { F.core with
    sep := fun φ hφ v a => by
      obtain ⟨b, h1, h2⟩ := F.bas.sepU φ hφ v a
      exact ⟨b, F.isSet_iff.2 h1, h2⟩
    rep := fun φ hφ v a hf => by
      obtain ⟨b, h1, h2⟩ := F.bas.repU φ hφ v a hf
      exact ⟨b, F.isSet_iff.2 h1, h2⟩
    acyc := F.acyc
    excl := fun p x y ⟨a, _, hp⟩ hx hy hyp => by
      obtain ⟨z, z', h, _, rfl⟩ := F.app_P.1 hp
      obtain ⟨t, h1, h2⟩ := F.trans_D z
      exact (h2 y (.inr (F.mem_tier.1 hyp))).2 (hy t h1 (h2 x (.inr (F.mem_tier.1 hx))).1) }
end Fr
end IZ.Dir
