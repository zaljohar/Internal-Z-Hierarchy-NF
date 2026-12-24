/-
The new membership.  A type-level relation `Gr v s` ("`g v = s`") is defined on a model of
`NF`; it is total, functional, onto, and injective except at the value `∅`.
-/
import InternalZ.Chain
namespace IZ
universe u
variable {K : Type u} [M : NFM K]

/-- `x` is nonempty. -/
def NEm (x : K) : Prop := ∃ u, u ε x
theorem Def.nemF {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+1)) : D Γ (fun e => NEm (f e)) := by
  unfold NEm; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.nemF)
theorem not_nem {x : K} (h : ¬ NEm x) : x = emp :=
  ext' fun t => ⟨fun ht => absurd ⟨t, ht⟩ h, fun ht => absurd ht not_mem_emp⟩
theorem not_nem_emp : ¬ NEm (emp : K) := fun ⟨_, h⟩ => not_mem_emp h

/-- Three labels. -/
noncomputable def cE : K := del univ emp
def Lab (c : K) : Prop := c = emp ∨ c = univ ∨ c = cE

/-- Tier objects. -/
noncomputable def tt (x z : K) : K := kp emp (kp x z)
/-- Indices. -/
noncomputable def bb (z : K) : K := kp univ (kp z z)
/-- Auxiliary objects used to absorb the empty tier objects. -/
noncomputable def rr (z n : K) : K := kp cE (kp z n)
theorem Fn.tt {Γ i} {f g : Env K Γ → K} (h : Fn Γ f i) (h' : Fn Γ g i) :
    Fn Γ (fun e => tt (f e) (g e)) (i+4) := by unfold IZ.tt; strat
theorem Fn.bb {Γ i} {f : Env K Γ → K} (h : Fn Γ f i) :
    Fn Γ (fun e => bb (f e)) (i+4) := by unfold IZ.bb; strat
theorem Fn.rr {Γ i} {f g : Env K Γ → K} (h : Fn Γ f i) (h' : Fn Γ g i) :
    Fn Γ (fun e => rr (f e) (g e)) (i+4) := by unfold IZ.rr; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.tt)
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.bb)
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.rr)

/-- `{t(u, z) : u ∈ x}`. -/
noncomputable def im (x z : K) : K := mk fun y => ∃ u, u ε x ∧ y = tt u z
theorem mem_im {x z y : K} : y ε im x z ↔ ∃ u, u ε x ∧ y = tt u z := mem_mk 4 (by strat) y
theorem Fn.im {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+1)) (h' : Fn Γ g i) :
    Fn Γ (fun e => im (f e) (g e)) (i+5) := by unfold IZ.im; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.im)

theorem emp_ne_cE : (emp : K) ≠ cE := fun h => by
  have : (univ : K) ε cE := mem_del.2 ⟨mem_univ _, emp_ne_univ.symm⟩
  rw [← h] at this; exact not_mem_emp this
theorem univ_ne_cE : (univ : K) ≠ cE := fun h => by
  have : (emp : K) ε univ := mem_univ _
  rw [h] at this; exact (mem_del.1 this).2 rfl
theorem sing_ne_emp {a : K} : sing a ≠ emp := fun h => by
  have : a ε sing a := mem_sing.2 rfl
  rw [h] at this; exact not_mem_emp this
theorem lab_ne_sing {c d : K} (hc : Lab c) : c ≠ sing d := by
  rcases hc with rfl | rfl | rfl
  · exact fun h => sing_ne_emp h.symm
  · intro h
    have h1 := mem_univ (emp : K); have h2 := mem_univ (univ : K)
    rw [h, mem_sing] at h1 h2; rw [← h] at h2
    exact emp_ne_univ (h1.trans h2.symm)
  · intro h
    have h1 : (univ : K) ε cE := mem_del.2 ⟨mem_univ _, emp_ne_univ.symm⟩
    have h2 : sing (univ : K) ε cE := mem_del.2 ⟨mem_univ _, sing_ne_emp⟩
    rw [h, mem_sing] at h1 h2
    have h3 : (emp : K) ε univ := mem_univ _
    rw [h1.trans h2.symm, mem_sing] at h3
    exact emp_ne_univ h3
theorem lab_sing_ne_kp {c d w : K} (hc : Lab c) : sing c ≠ kp d w := fun h => by
  have : sing d ε kp d w := mem_kp.2 (.inl rfl)
  rw [← h, mem_sing] at this
  exact lab_ne_sing hc this.symm
theorem lab_emp : Lab (emp : K) := .inl rfl
theorem lab_univ : Lab (univ : K) := .inr (.inl rfl)
theorem lab_cE : Lab (cE : K) := .inr (.inr rfl)

theorem kp_ne_emp {a b : K} : kp a b ≠ emp := fun h => by
  have : sing a ε kp a b := mem_kp.2 (.inl rfl)
  rw [h] at this; exact not_mem_emp this

theorem tt_inj {x z x' z' : K} (h : tt x z = tt x' z') : x = x' ∧ z = z' := kp_inj (kp_inj h).2
theorem bb_inj {z z' : K} (h : bb z = bb z') : z = z' := (kp_inj (kp_inj h).2).1
theorem rr_inj {z n z' n' : K} (h : rr z n = rr z' n') : z = z' ∧ n = n' := kp_inj (kp_inj h).2
theorem tt_ne_bb {x z z' : K} : tt x z ≠ bb z' := fun h => emp_ne_univ (kp_inj h).1
theorem tt_ne_rr {x z z' n : K} : tt x z ≠ rr z' n := fun h => emp_ne_cE (kp_inj h).1
theorem bb_ne_rr {z z' n : K} : bb z ≠ rr z' n := fun h => univ_ne_cE (kp_inj h).1

/-- `v` is a labelled pair. -/
def LP (v : K) : Prop := ∃ c w, Lab c ∧ v = kp c w
theorem lp_tt {x z : K} : LP (tt x z) := ⟨_, _, lab_emp, rfl⟩
theorem lp_bb {z : K} : LP (bb z) := ⟨_, _, lab_univ, rfl⟩
theorem lp_rr {z n : K} : LP (rr z n) := ⟨_, _, lab_cE, rfl⟩
/-- A set whose elements are labelled pairs is not a labelled pair. -/
theorem not_lp {v : K} (h : ∀ y, y ε v → LP y) : ¬ LP v := by
  rintro ⟨c, w, hc, rfl⟩
  obtain ⟨d, w', _, e⟩ := h _ (mem_kp.2 (.inl rfl))
  exact lab_sing_ne_kp hc e
theorem not_lp_im {x z : K} : ¬ LP (im x z) := not_lp fun y hy => by
  obtain ⟨u, _, rfl⟩ := mem_im.1 hy; exact lp_tt
theorem not_lp_sb {z : K} : ¬ LP (sing (bb z)) := not_lp fun y hy => by
  rw [mem_sing.1 hy]; exact lp_bb
theorem im_ne_sb {x z z' : K} : im x z ≠ sing (bb z') := fun h => by
  have : bb z' ε im x z := h ▸ mem_sing.2 rfl
  obtain ⟨_, _, e⟩ := mem_im.1 this
  exact tt_ne_bb e.symm
theorem im_inj {x z x' z' : K} (hx : NEm x) (h : im x z = im x' z') : x = x' ∧ z = z' := by
  have hh : ∀ y, y ε im x z ↔ y ε im x' z' := fun y => by rw [h]
  obtain ⟨u, hu⟩ := hx
  obtain ⟨u', _, e⟩ := mem_im.1 ((hh _).1 (mem_im.2 ⟨u, hu, rfl⟩))
  obtain ⟨_, rfl⟩ := tt_inj e
  refine ⟨ext' fun t => ⟨fun ht => ?_, fun ht => ?_⟩, rfl⟩
  · obtain ⟨w, hw, e⟩ := mem_im.1 ((hh _).1 (mem_im.2 ⟨t, ht, rfl⟩))
    exact (tt_inj e).1 ▸ hw
  · obtain ⟨w, hw, e⟩ := mem_im.1 ((hh _).2 (mem_im.2 ⟨t, ht, rfl⟩))
    exact (tt_inj e).1 ▸ hw

/-- The cases of the definition of `g`; in the last case `g v = v`. -/
def Cl (v s : K) : Prop :=
  (∃ x z z', Sr z z' ∧ v = tt x z' ∧ s = im x z) ∨
  (∃ x z z', Sr z z' ∧ NEm x ∧ v = im x z ∧ s = tt x z') ∨
  (∃ z z', Sr z z' ∧ v = bb z' ∧ s = sing (bb z)) ∨
  (∃ z z', Sr z z' ∧ v = sing (bb z) ∧ s = bb z') ∨
  (∃ z, ZZ z ∧ v = rr z zero ∧ s = tt emp z) ∨
  (∃ z n, ZZ z ∧ n ε NN ∧ v = rr z (suc n) ∧ s = rr z n)
def Gr (v s : K) : Prop := Cl v s ∨ ((¬ ∃ s, Cl v s) ∧ s = v)
theorem Def.clF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+9)) (h' : Fn Γ g (i+9)) :
    D Γ (fun e => Cl (f e) (g e)) := by unfold Cl; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.clF)
theorem Def.grF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+9)) (h' : Fn Γ g (i+9)) :
    D Γ (fun e => Gr (f e) (g e)) := by unfold Gr; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.grF)

theorem cl_tt {x z' s : K} (h : Cl (tt x z') s) : ∃ z, Sr z z' ∧ s = im x z := by
  rcases h with ⟨x1, z, z1, h, e, rfl⟩ | ⟨x1, z, z1, _, _, e, _⟩ | ⟨z, z1, _, e, _⟩ |
    ⟨z, z1, _, e, _⟩ | ⟨z, _, e, _⟩ | ⟨z, n, _, _, e, _⟩
  · obtain ⟨rfl, rfl⟩ := tt_inj e; exact ⟨z, h, rfl⟩
  · exact absurd (e ▸ lp_tt) not_lp_im
  · exact absurd e tt_ne_bb
  · exact absurd (e ▸ lp_tt) not_lp_sb
  · exact absurd e tt_ne_rr
  · exact absurd e tt_ne_rr
theorem cl_im {x z s : K} (hx : NEm x) (h : Cl (im x z) s) : ∃ z', Sr z z' ∧ s = tt x z' := by
  rcases h with ⟨x1, z, z1, h, e, rfl⟩ | ⟨x1, z, z1, h, _, e, rfl⟩ | ⟨z, z1, _, e, _⟩ |
    ⟨z, z1, _, e, _⟩ | ⟨z, _, e, _⟩ | ⟨z, n, _, _, e, _⟩
  · exact absurd (e ▸ lp_tt) not_lp_im
  · obtain ⟨rfl, rfl⟩ := im_inj hx e; exact ⟨_, h, rfl⟩
  · exact absurd (e ▸ lp_bb) not_lp_im
  · exact absurd e im_ne_sb
  · exact absurd (e ▸ lp_rr) not_lp_im
  · exact absurd (e ▸ lp_rr) not_lp_im
theorem cl_bb {z' s : K} (h : Cl (bb z') s) : ∃ z, Sr z z' ∧ s = sing (bb z) := by
  rcases h with ⟨x1, z, z1, h, e, rfl⟩ | ⟨x1, z, z1, _, _, e, _⟩ | ⟨z, z1, h, e, rfl⟩ |
    ⟨z, z1, _, e, _⟩ | ⟨z, _, e, _⟩ | ⟨z, n, _, _, e, _⟩
  · exact absurd e.symm tt_ne_bb
  · exact absurd (e ▸ lp_bb) not_lp_im
  · obtain rfl := bb_inj e; exact ⟨_, h, rfl⟩
  · exact absurd (e ▸ lp_bb) not_lp_sb
  · exact absurd e bb_ne_rr
  · exact absurd e bb_ne_rr
theorem cl_sb {z s : K} (h : Cl (sing (bb z)) s) : ∃ z', Sr z z' ∧ s = bb z' := by
  rcases h with ⟨x1, z, z1, h, e, rfl⟩ | ⟨x1, z, z1, _, _, e, _⟩ | ⟨z, z1, h, e, rfl⟩ |
    ⟨z, z1, h, e, rfl⟩ | ⟨z, _, e, _⟩ | ⟨z, n, _, _, e, _⟩
  · exact absurd (e ▸ lp_tt) not_lp_sb
  · exact absurd e.symm im_ne_sb
  · exact absurd (e ▸ lp_bb) not_lp_sb
  · obtain rfl := bb_inj (sing_inj e); exact ⟨_, h, rfl⟩
  · exact absurd (e ▸ lp_rr) not_lp_sb
  · exact absurd (e ▸ lp_rr) not_lp_sb
theorem cl_rr {z m s : K} (h : Cl (rr z m) s) :
    (m = zero ∧ s = tt emp z) ∨ ∃ n, n ε NN ∧ m = suc n ∧ s = rr z n := by
  rcases h with ⟨x1, z, z1, h, e, rfl⟩ | ⟨x1, z, z1, _, _, e, _⟩ | ⟨z, z1, h, e, rfl⟩ |
    ⟨z, z1, h, e, rfl⟩ | ⟨z, _, e, rfl⟩ | ⟨z, n, _, hn, e, rfl⟩
  · exact absurd e.symm tt_ne_rr
  · exact absurd (e ▸ lp_rr) not_lp_im
  · exact absurd e.symm bb_ne_rr
  · exact absurd (e ▸ lp_rr) not_lp_sb
  · obtain ⟨rfl, rfl⟩ := rr_inj e; exact .inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := rr_inj e; exact .inr ⟨n, hn, rfl, rfl⟩

theorem cl_fun {v s s' : K} (h : Cl v s) (h' : Cl v s') : s = s' := by
  rcases h with ⟨x, z, z1, h, rfl, rfl⟩ | ⟨x, z, z1, h, hx, rfl, rfl⟩ | ⟨z, z1, h, rfl, rfl⟩ |
    ⟨z, z1, h, rfl, rfl⟩ | ⟨z, _, rfl, rfl⟩ | ⟨z, n, _, hn, rfl, rfl⟩
  · obtain ⟨z2, h2, rfl⟩ := cl_tt h'; rw [sr_inj h h2]
  · obtain ⟨z2, h2, rfl⟩ := cl_im hx h'; rw [sr_fun h h2]
  · obtain ⟨z2, h2, rfl⟩ := cl_bb h'; rw [sr_inj h h2]
  · obtain ⟨z2, h2, rfl⟩ := cl_sb h'; rw [sr_fun h h2]
  · rcases cl_rr h' with ⟨_, rfl⟩ | ⟨n, _, e, _⟩
    · rfl
    · exact absurd e.symm suc_ne_zero
  · rcases cl_rr h' with ⟨e, _⟩ | ⟨m, hm, e, rfl⟩
    · exact absurd e suc_ne_zero
    · rw [suc_inj_nn hn hm e]

theorem gr_fun {v s s' : K} (h : Gr v s) (h' : Gr v s') : s = s' := by
  rcases h with h | ⟨h, rfl⟩ <;> rcases h' with h' | ⟨h', rfl⟩
  · exact cl_fun h h'
  · exact absurd ⟨_, h⟩ h'
  · exact absurd ⟨_, h'⟩ h
  · rfl
theorem gr_ex (v : K) : ∃ s, Gr v s := by
  by_cases h : ∃ s, Cl v s
  · exact ⟨_, .inl h.choose_spec⟩
  · exact ⟨v, .inr ⟨h, rfl⟩⟩

noncomputable def g (v : K) : K := (gr_ex v).choose
theorem gr_g (v : K) : Gr v (g v) := (gr_ex v).choose_spec
theorem g_eq {v s : K} (h : Gr v s) : g v = s := gr_fun (gr_g v) h
theorem Fn.g {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+9)) : Fn Γ (fun e => g (f e)) (i+9) := by
  have h1 : D ((i+9) :: Γ) (fun e => Gr (f e.2) e.1) := by strat
  exact h1.congr fun e => ⟨fun h => (g_eq h).symm, fun h => h ▸ gr_g _⟩
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.g)

theorem g_tt {z z' : K} (h : Sr z z') (x : K) : g (tt x z') = im x z :=
  g_eq (.inl (.inl ⟨x, z, z', h, rfl, rfl⟩))
theorem g_bb {z z' : K} (h : Sr z z') : g (bb z') = sing (bb z) :=
  g_eq (.inl (.inr (.inr (.inl ⟨z, z', h, rfl, rfl⟩))))
theorem im_emp {z : K} : im emp z = emp := ext' fun t => by simp [mem_im]

/-- `Cl v s` implies that `s` is itself in the domain of `Cl`, except for `s = ∅`. -/
theorem cl_dom {v s : K} (h : Cl v s) : s = emp ∨ ∃ t, Cl s t := by
  rcases h with ⟨x, z, z1, h, rfl, rfl⟩ | ⟨x, z, z1, h, hx, rfl, rfl⟩ | ⟨z, z1, h, rfl, rfl⟩ |
    ⟨z, z1, h, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩ | ⟨z, n, hz, hn, rfl, rfl⟩
  · by_cases hx : NEm x
    · exact .inr ⟨_, .inr (.inl ⟨x, z, z1, h, hx, rfl, rfl⟩)⟩
    · rw [not_nem hx, im_emp]; exact .inl rfl
  · exact .inr ⟨_, .inl ⟨x, z, z1, h, rfl, rfl⟩⟩
  · exact .inr ⟨_, .inr (.inr (.inr (.inl ⟨z, z1, h, rfl, rfl⟩)))⟩
  · exact .inr ⟨_, .inr (.inr (.inl ⟨z, z1, h, rfl, rfl⟩))⟩
  · obtain ⟨w, hw⟩ := sr_ex' hz
    exact .inr ⟨_, .inl ⟨emp, w, z, hw, rfl, rfl⟩⟩
  · rcases nn_cases hn with rfl | ⟨m, hm, rfl⟩
    · exact .inr ⟨_, .inr (.inr (.inr (.inr (.inl ⟨z, hz, rfl, rfl⟩))))⟩
    · exact .inr ⟨_, .inr (.inr (.inr (.inr (.inr ⟨z, m, hz, hm, rfl, rfl⟩))))⟩

theorem cl_inj {v v' s : K} (hs : NEm s) (h : Cl v s) (h' : Cl v' s) : v = v' := by
  rcases h with ⟨x, z, z1, h, rfl, rfl⟩ | ⟨x, z, z1, h, hx, rfl, rfl⟩ | ⟨z, z1, h, rfl, rfl⟩ |
    ⟨z, z1, h, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩ | ⟨z, n, hz, hn, rfl, rfl⟩
  · have hx : NEm x := by obtain ⟨u, hu⟩ := hs; obtain ⟨w, hw, _⟩ := mem_im.1 hu; exact ⟨w, hw⟩
    rcases h' with ⟨y, w, w1, h', rfl, e⟩ | ⟨y, w, w1, h', hy, rfl, e⟩ | ⟨w, w1, h', rfl, e⟩ |
      ⟨w, w1, h', rfl, e⟩ | ⟨w, hw, rfl, e⟩ | ⟨w, m, hw, hm, rfl, e⟩
    · obtain ⟨rfl, rfl⟩ := im_inj hx e; rw [sr_fun h h']
    · exact absurd (e ▸ lp_tt) not_lp_im
    · exact absurd e im_ne_sb
    · exact absurd (e ▸ lp_bb) not_lp_im
    · exact absurd (e ▸ lp_tt) not_lp_im
    · exact absurd (e ▸ lp_rr) not_lp_im
  · rcases h' with ⟨y, w, w1, h', rfl, e⟩ | ⟨y, w, w1, h', hy, rfl, e⟩ | ⟨w, w1, h', rfl, e⟩ |
      ⟨w, w1, h', rfl, e⟩ | ⟨w, hw, rfl, e⟩ | ⟨w, m, hw, hm, rfl, e⟩
    · exact absurd (e ▸ lp_tt) not_lp_im
    · obtain ⟨rfl, rfl⟩ := tt_inj e; rw [sr_inj h h']
    · exact absurd (e ▸ lp_tt) not_lp_sb
    · exact absurd e tt_ne_bb
    · obtain ⟨rfl, _⟩ := tt_inj e; exact absurd hx not_nem_emp
    · exact absurd e tt_ne_rr
  · rcases h' with ⟨y, w, w1, h', rfl, e⟩ | ⟨y, w, w1, h', hy, rfl, e⟩ | ⟨w, w1, h', rfl, e⟩ |
      ⟨w, w1, h', rfl, e⟩ | ⟨w, hw, rfl, e⟩ | ⟨w, m, hw, hm, rfl, e⟩
    · exact absurd e.symm im_ne_sb
    · exact absurd (e ▸ lp_tt) not_lp_sb
    · obtain rfl := bb_inj (sing_inj e); rw [sr_fun h h']
    · exact absurd (e ▸ lp_bb) not_lp_sb
    · exact absurd (e ▸ lp_tt) not_lp_sb
    · exact absurd (e ▸ lp_rr) not_lp_sb
  · rcases h' with ⟨y, w, w1, h', rfl, e⟩ | ⟨y, w, w1, h', hy, rfl, e⟩ | ⟨w, w1, h', rfl, e⟩ |
      ⟨w, w1, h', rfl, e⟩ | ⟨w, hw, rfl, e⟩ | ⟨w, m, hw, hm, rfl, e⟩
    · exact absurd (e ▸ lp_bb) not_lp_im
    · exact absurd e.symm tt_ne_bb
    · exact absurd (e ▸ lp_bb) not_lp_sb
    · obtain rfl := bb_inj e; rw [sr_inj h h']
    · exact absurd e.symm tt_ne_bb
    · exact absurd e bb_ne_rr
  · rcases h' with ⟨y, w, w1, h', rfl, e⟩ | ⟨y, w, w1, h', hy, rfl, e⟩ | ⟨w, w1, h', rfl, e⟩ |
      ⟨w, w1, h', rfl, e⟩ | ⟨w, hw, rfl, e⟩ | ⟨w, m, hw, hm, rfl, e⟩
    · exact absurd (e ▸ lp_tt) not_lp_im
    · obtain ⟨rfl, _⟩ := tt_inj e; exact absurd hy not_nem_emp
    · exact absurd (e ▸ lp_tt) not_lp_sb
    · exact absurd e tt_ne_bb
    · obtain ⟨_, rfl⟩ := tt_inj e; rfl
    · exact absurd e tt_ne_rr
  · rcases h' with ⟨y, w, w1, h', rfl, e⟩ | ⟨y, w, w1, h', hy, rfl, e⟩ | ⟨w, w1, h', rfl, e⟩ |
      ⟨w, w1, h', rfl, e⟩ | ⟨w, hw, rfl, e⟩ | ⟨w, m, hw, hm, rfl, e⟩
    · exact absurd (e ▸ lp_rr) not_lp_im
    · exact absurd e.symm tt_ne_rr
    · exact absurd (e ▸ lp_rr) not_lp_sb
    · exact absurd e.symm bb_ne_rr
    · exact absurd e.symm tt_ne_rr
    · obtain ⟨rfl, rfl⟩ := rr_inj e; rfl

/-- `g` is injective except at the value `∅`. -/
theorem g_inj {v v' : K} (hs : NEm (g v)) (e : g v = g v') : v = v' := by
  have h := gr_g v
  have h' := gr_g v'
  rw [← e] at h'
  rcases h with h | ⟨h, hv⟩ <;> rcases h' with h' | ⟨h', hv'⟩
  · exact cl_inj hs h h'
  · rcases cl_dom h with h0 | h1
    · rw [h0] at hs; exact absurd hs not_nem_emp
    · rw [hv'] at h1; exact absurd h1 h'
  · rcases cl_dom h' with h0 | h1
    · rw [h0] at hs; exact absurd hs not_nem_emp
    · rw [hv] at h1; exact absurd h1 h
  · exact hv.symm.trans hv'

/-- `g` is onto. -/
theorem g_surj (s : K) : ∃ v, g v = s := by
  by_cases h : ∃ t, Cl s t
  · obtain ⟨t, h⟩ := h
    rcases h with ⟨x, z, z1, h, rfl, rfl⟩ | ⟨x, z, z1, h, hx, rfl, rfl⟩ | ⟨z, z1, h, rfl, rfl⟩ |
      ⟨z, z1, h, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩ | ⟨z, n, hz, hn, rfl, rfl⟩
    · by_cases hx : NEm x
      · exact ⟨_, g_eq (.inl (.inr (.inl ⟨x, z, z1, h, hx, rfl, rfl⟩)))⟩
      · rw [not_nem hx]
        exact ⟨_, g_eq (.inl (.inr (.inr (.inr (.inr (.inl ⟨z1, (sr_zz h).2, rfl, rfl⟩))))))⟩
    · exact ⟨_, g_tt h x⟩
    · exact ⟨_, g_eq (.inl (.inr (.inr (.inr (.inl ⟨z, z1, h, rfl, rfl⟩)))))⟩
    · exact ⟨_, g_bb h⟩
    · exact ⟨_, g_eq (.inl (.inr (.inr (.inr (.inr (.inr ⟨z, _, hz, nn_zero, rfl, rfl⟩))))))⟩
    · exact ⟨_, g_eq (.inl (.inr (.inr (.inr (.inr (.inr ⟨z, _, hz, nn_suc hn, rfl, rfl⟩))))))⟩
  · exact ⟨s, g_eq (.inr ⟨h, rfl⟩)⟩

theorem g_emp : g (emp : K) = emp := by
  refine g_eq (.inr ⟨?_, rfl⟩)
  rintro ⟨s, ⟨x, z, z1, h, e, _⟩ | ⟨x, z, z1, h, ⟨u, hu⟩, e, _⟩ | ⟨z, z1, h, e, _⟩ |
      ⟨z, z1, h, e, _⟩ | ⟨z, hz, e, _⟩ | ⟨z, n, hz, hn, e, _⟩⟩
  · exact kp_ne_emp e.symm
  · have : tt u z ε im x z := mem_im.2 ⟨u, hu, rfl⟩
    rw [← e] at this; exact not_mem_emp this
  · exact kp_ne_emp e.symm
  · exact sing_ne_emp e.symm
  · exact kp_ne_emp e.symm
  · exact kp_ne_emp e.symm

/-- The objects with value `∅` are `∅` and the `t(∅, z)`. -/
theorem g_eq_emp {v : K} (h : g v = emp) : v = emp ∨ ∃ z, ZZ z ∧ v = tt emp z := by
  have h' := gr_g v
  rw [h] at h'
  rcases h' with h' | ⟨_, h'⟩
  · rcases h' with ⟨x, z, z1, hr, rfl, e⟩ | ⟨x, z, z1, hr, _, rfl, e⟩ | ⟨z, z1, hr, rfl, e⟩ |
      ⟨z, z1, hr, rfl, e⟩ | ⟨z, hz, rfl, e⟩ | ⟨z, n, hz, hn, rfl, e⟩
    · refine .inr ⟨z1, (sr_zz hr).2, ?_⟩
      by_cases hx : NEm x
      · obtain ⟨u, hu⟩ := hx
        have : tt u z ε im x z := mem_im.2 ⟨u, hu, rfl⟩
        rw [← e] at this; exact absurd this not_mem_emp
      · rw [not_nem hx]
    · exact absurd e.symm kp_ne_emp
    · exact absurd e.symm sing_ne_emp
    · exact absurd e.symm kp_ne_emp
    · exact absurd e.symm kp_ne_emp
    · exact absurd e.symm kp_ne_emp
  · exact .inl h'.symm
end IZ
