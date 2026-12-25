/-
The set `X` of Boffa's shift, with a set-coded pairing function `X × X → X`; the natural numbers
inside `X`, and the automorphism `θ` of them induced by `j`.
-/
import InternalZ.Direct.Calc
import InternalZ.Direct.Chain
namespace IZ.Dir
universe u

/-- `c = ⟨a, b⟩` for the pairing function on `X` given by its two projections `p`, `q`, which are
sets of ordered pairs. -/
abbrev PP {M : Type u} (E : M → M → Prop) (p q c a b : M) : Prop := SRel E p c a ∧ SRel E q c b

/-- The data taken from Boffa's shift. -/
structure Fr {M : Type u} (E : M → M → Prop) (S : M → Prop) (j : M → M) where
  h : IsBoffa0 E S j
  X : M
  β : M
  p : M
  q : M
  k0 : M
  k1 : M
  k0X : E k0 X
  k1X : E k1 X
  kne : k0 ≠ k1
  b_ex : ∀ y, E y (j X) → ∃ s, S s ∧ (∀ q, E q s → E q X) ∧ ∀ s', SRel E β y s' ↔ s' = s
  b_surj : ∀ s, S s → (∀ q, E q s → E q X) → ∃ y, E y (j X) ∧ SRel E β y s
  b_inj : ∀ y y' s, E y (j X) → E y' (j X) → SRel E β y s → SRel E β y' s → y = y'
  m : M
  m_j : j m = m
  m_X : ¬ E m X
  m_v : ∀ v, E v X → ¬ E m v
  pr_ex : ∀ a b, E a X → E b X → ∃ c, E c X ∧ PP E p q c a b
  pr_inj : ∀ c a b a' b', E c X → PP E p q c a b → PP E p q c a' b' → a = a' ∧ b = b'
  pr_u : ∀ c c' a b, E c X → E c' X → PP E p q c a b → PP E p q c' a b → c = c'

namespace Fr
variable {M : Type u} {E : M → M → Prop} {S : M → Prop} {j : M → M} (F : Fr E S j)
include F
abbrev Xt := {x : M // E x F.X}
theorem srel_j (r a b : M) : SRel E (j r) (j a) (j b) ↔ SRel E r a b := Boffa.it_rel F.h 1 r a b
theorem eq_j {a b : M} : j a = j b ↔ a = b := ⟨F.h.j_inj _ _, fun e => e ▸ rfl⟩

noncomputable def pp (a b : F.Xt) : F.Xt :=
  ⟨(F.pr_ex a.1 b.1 a.2 b.2).choose, (F.pr_ex a.1 b.1 a.2 b.2).choose_spec.1⟩
theorem pp_spec (a b : F.Xt) : PP E F.p F.q (F.pp a b).1 a.1 b.1 :=
  (F.pr_ex a.1 b.1 a.2 b.2).choose_spec.2
theorem pp_iff {c : M} (hc : E c F.X) (a b : F.Xt) : PP E F.p F.q c a.1 b.1 ↔ c = (F.pp a b).1 :=
  ⟨fun h => F.pr_u _ _ _ _ hc (F.pp a b).2 h (F.pp_spec a b), fun e => e ▸ F.pp_spec a b⟩
theorem pp_inj {a b c d : F.Xt} (h : F.pp a b = F.pp c d) : a = c ∧ b = d := by
  have := F.pr_inj _ _ _ _ _ (F.pp a b).2 (F.pp_spec a b) (h ▸ F.pp_spec c d)
  exact ⟨Subtype.ext this.1, Subtype.ext this.2⟩
/-- The pairing function transported by `j`. -/
theorem ppj_iff {c : M} (hc : E c (j F.X)) (a b : F.Xt) :
    PP E (j F.p) (j F.q) c (j a.1) (j b.1) ↔ c = j (F.pp a b).1 := by
  obtain ⟨c, rfl⟩ := F.h.j_surj c
  rw [PP, F.srel_j, F.srel_j, F.eq_j]
  exact F.pp_iff ((F.h.j_mem _ _).1 hc) a b
theorem inj {c : M} (hc : E c (j F.X)) : ∃ x : F.Xt, c = j x.1 := by
  obtain ⟨c, rfl⟩ := F.h.j_surj c
  exact ⟨⟨c, (F.h.j_mem _ _).1 hc⟩, rfl⟩

/-! ### Natural numbers in `X` -/
def K0 : F.Xt := ⟨F.k0, F.k0X⟩
def K1 : F.Xt := ⟨F.k1, F.k1X⟩
theorem K01 : F.K0 ≠ F.K1 := fun e => F.kne (congrArg Subtype.val e)
noncomputable def ze : F.Xt := F.pp F.K1 F.K1
noncomputable def sc (a : F.Xt) : F.Xt := F.pp F.K0 a
/-- `C` is closed under successor. -/
abbrev Cl (C : M) : Prop := ∀ m, E m C → ∀ c, E c F.X → PP E F.p F.q c F.k0 m → E c C
theorem cl_sc {C : M} (h : F.Cl C) {a : F.Xt} (ha : E a.1 C) : E (F.sc a).1 C :=
  h _ ha _ (F.sc a).2 (F.pp_spec F.K0 a)
theorem ns_ex : ∃ N, S N ∧ ∀ n, E n N ↔ E n F.X ∧ ∀ C, E F.ze.1 C → F.Cl C → E n C :=
  haveI := F.h.ne
  cmp F.h 0 (p := fun n => ∀ C, E F.ze.1 C → F.Cl C → E n C) (by unfold Cl PP; st) F.X
noncomputable def Ns : M := F.ns_ex.choose
theorem mem_Ns {n : M} : E n F.Ns ↔ E n F.X ∧ ∀ C, E F.ze.1 C → F.Cl C → E n C :=
  F.ns_ex.choose_spec.2 n
abbrev Nt := {n : M // E n F.Ns}
variable {F} in
def Nt.x (n : F.Nt) : F.Xt := ⟨n.1, (F.mem_Ns.1 n.2).1⟩
noncomputable def nz : F.Nt := ⟨F.ze.1, F.mem_Ns.2 ⟨F.ze.2, fun _ h _ => h⟩⟩
noncomputable def ns (n : F.Nt) : F.Nt :=
  ⟨(F.sc n.x).1, F.mem_Ns.2 ⟨(F.sc n.x).2, fun C h h' => F.cl_sc h' ((F.mem_Ns.1 n.2).2 C h h')⟩⟩
theorem ns_iff {c : M} (hc : E c F.X) (n : F.Nt) : PP E F.p F.q c F.k0 n.1 ↔ c = (F.ns n).1 :=
  F.pp_iff hc F.K0 n.x
theorem nsj_iff {c : M} (hc : E c (j F.X)) (n : F.Nt) :
    PP E (j F.p) (j F.q) c (j F.k0) (j n.1) ↔ c = j (F.ns n).1 := F.ppj_iff hc F.K0 n.x
theorem ns_inj {a b : F.Nt} (h : F.ns a = F.ns b) : a = b := by
  have h : F.sc a.x = F.sc b.x := Subtype.ext (congrArg (fun n : F.Nt => n.1) h)
  exact Subtype.ext (congrArg (fun n : F.Xt => n.1) (F.pp_inj h).2)
theorem ns_ne (a : F.Nt) : F.ns a ≠ F.nz := fun h => by
  have h : F.sc a.x = F.ze := Subtype.ext (congrArg (fun n : F.Nt => n.1) h)
  exact F.K01 (F.pp_inj h).1

/-- Internal sets of numbers. -/
def IN (p : F.Nt → Prop) : Prop := ∃ C, ∀ n : F.Nt, p n ↔ E n.1 C
theorem in_of (i : Nat) {p : M → Prop} (hp : Def E [i] (fun e => p e.1)) : F.IN fun n => p n.1 := by
  obtain ⟨C, _, hC⟩ := cmp F.h i hp F.Ns
  exact ⟨C, fun n => ⟨fun h => (hC _).2 ⟨n.2, h⟩, fun h => ((hC _).1 h).2⟩⟩
theorem in_ofj (i : Nat) {p : M → Prop} (hp : Def E [i] (fun e => p e.1)) :
    F.IN fun n => p (j n.1) := by
  obtain ⟨C, _, hC⟩ := cmp F.h i hp (j F.Ns)
  obtain ⟨C, rfl⟩ := F.h.j_surj C
  exact ⟨C, fun n => ⟨fun h => (F.h.j_mem _ _).1 ((hC _).2 ⟨(F.h.j_mem _ _).2 n.2, h⟩),
    fun h => ((hC _).1 ((F.h.j_mem _ _).2 h)).2⟩⟩
theorem in_congr {p q : F.Nt → Prop} (h : F.IN p) (e : ∀ n, p n ↔ q n) : F.IN q := by
  obtain ⟨C, hC⟩ := h; exact ⟨C, fun n => (e n).symm.trans (hC n)⟩
theorem ind {p : F.Nt → Prop} (hp : F.IN p) (h0 : p F.nz) (hs : ∀ n, p n → p (F.ns n)) (n : F.Nt) :
    p n := by
  haveI := F.h.ne
  obtain ⟨C, hC⟩ := hp
  obtain ⟨D, _, hD⟩ := cmp F.h 0 (p := fun n => E n C) (by st) F.Ns
  refine (hC n).2 ((hD _).1 ((F.mem_Ns.1 n.2).2 D ((hD _).2 ⟨F.nz.2, (hC _).1 h0⟩) ?_)).2
  intro m hm c hc hp
  have hm := (hD m).1 hm
  rw [F.ns_iff hc ⟨m, hm.1⟩] at hp
  subst hp
  exact (hD _).2 ⟨(F.ns _).2, (hC _).1 (hs _ ((hC ⟨m, hm.1⟩).2 hm.2))⟩

/-! ### The isomorphism between the numbers and their image under `j` -/
noncomputable def sg (a : M) : M := (sg_ex F.h a).choose
theorem sg_spec (a : M) : Sg E (F.sg a) a := (sg_ex F.h a).choose_spec
theorem sg_iff {c a : M} : Sg E c a ↔ c = F.sg a :=
  ⟨fun h => sg_uniq F.h h (F.sg_spec a), fun e => e ▸ F.sg_spec a⟩
theorem sg_eq {a b : M} (h : F.sg a = F.sg b) : a = b := sg_inj (F.sg_spec a) (h ▸ F.sg_spec b)
theorem ps_ex (A : M) : ∃ B, ∀ c, E c B ↔ ∃ a, E a A ∧ c = F.sg a := by
  haveI := F.h.ne
  obtain ⟨P, _, hP⟩ := F.h.power A
  obtain ⟨B, _, hB⟩ := cmp F.h 1 (p := fun c => ∃ a, E a A ∧ Sg E c a) (by st) P
  refine ⟨B, fun c => (hB c).trans ⟨fun ⟨_, a, h1, h2⟩ => ⟨a, h1, F.sg_iff.1 h2⟩, fun ⟨a, h1, h2⟩ =>
    ⟨(hP c).2 fun w hw => ?_, a, h1, F.sg_iff.2 h2⟩⟩⟩
  rw [((F.sg_iff.2 h2) w).1 hw]; exact h1
abbrev TR (c m : M) : Prop := ∀ R, (∀ c, Sg E c F.ze.1 → SRel E R c (j F.ze.1)) →
  (∀ a b, SRel E R a b → ∀ n, Sg E a n → ∀ n', E n' F.X → PP E F.p F.q n' F.k0 n → ∀ a', Sg E a' n' →
    ∀ b', E b' (j F.X) → PP E (j F.p) (j F.q) b' (j F.k0) b → SRel E R a' b') → SRel E R c m
theorem tau_ex : ∃ r, ∀ a b, SRel E r a b ↔ E a (F.ps_ex F.Ns).choose ∧ E b (j F.Ns) ∧ F.TR a b :=
  haveI := F.h.ne
  rel_ex F.h 1 (R := F.TR) (by unfold TR PP Sg; st) _ _
noncomputable def τ : M := F.tau_ex.choose
theorem τ_iff {a b : M} : SRel E F.τ a b ↔ E a (F.ps_ex F.Ns).choose ∧ E b (j F.Ns) ∧ F.TR a b :=
  F.tau_ex.choose_spec a b
theorem mem_sN (n : F.Nt) : E (F.sg n.1) (F.ps_ex F.Ns).choose :=
  ((F.ps_ex F.Ns).choose_spec _).2 ⟨_, n.2, rfl⟩
def TT (n m : F.Nt) : Prop := SRel E F.τ (F.sg n.1) (j m.1)
theorem mem_jN (n : F.Nt) : E (j n.1) (j F.Ns) := (F.h.j_mem _ _).2 n.2
theorem tt0 : F.TT F.nz F.nz := F.τ_iff.2 ⟨F.mem_sN _, F.mem_jN _, fun _ h _ => h _ (F.sg_spec _)⟩
theorem tts {a b : F.Nt} (h : F.TT a b) : F.TT (F.ns a) (F.ns b) :=
  F.τ_iff.2 ⟨F.mem_sN _, F.mem_jN _, fun R h0 hR =>
    hR _ _ ((F.τ_iff.1 h).2.2 R h0 hR) _ (F.sg_spec _) _ (F.ns a).x.2 ((F.ns_iff (F.ns a).x.2 a).2 rfl) _ (F.sg_spec _)
      _ ((F.h.j_mem _ _).2 (F.ns b).x.2) ((F.nsj_iff ((F.h.j_mem _ _).2 (F.ns b).x.2) b).2 rfl)⟩
theorem τ_ty {a b : M} (h : SRel E F.τ a b) : ∃ n m : F.Nt, a = F.sg n.1 ∧ b = j m.1 ∧ F.TT n m := by
  obtain ⟨h1, h2, _⟩ := F.τ_iff.1 h
  obtain ⟨b, rfl⟩ := F.h.j_surj b
  obtain ⟨a, h3, rfl⟩ := ((F.ps_ex F.Ns).choose_spec _).1 h1
  exact ⟨⟨a, h3⟩, ⟨b, (F.h.j_mem _ _).1 h2⟩, rfl, rfl, h⟩
theorem tt_inv {n m : F.Nt} (h : F.TT n m) :
    (n = F.nz ∧ m = F.nz) ∨ ∃ a b, F.TT a b ∧ n = F.ns a ∧ m = F.ns b := by
  haveI := F.h.ne
  obtain ⟨R, hR⟩ := rel_ex F.h 1 (R := fun c m => SRel E F.τ c m ∧ ((Sg E c F.ze.1 ∧ m = j F.ze.1) ∨
    ∃ a b, SRel E F.τ a b ∧ (∃ n k, Sg E c n ∧ Sg E a k ∧ E n F.X ∧ PP E F.p F.q n F.k0 k) ∧
      PP E (j F.p) (j F.q) m (j F.k0) b))
    (by unfold PP Sg; st) (F.ps_ex F.Ns).choose (j F.Ns)
  have := ((hR _ _).1 ((F.τ_iff.1 h).2.2 R (fun c hc => ?_) ?_)).2.2.2
  · rcases this with ⟨h1, h2⟩ | ⟨a, b, h1, ⟨n', k, h4, h5, h6, h7⟩, h3⟩
    · exact .inl ⟨Subtype.ext (sg_inj (F.sg_spec _) h1), Subtype.ext (F.eq_j.1 h2)⟩
    · obtain ⟨a, b, rfl, rfl, h1⟩ := F.τ_ty h1
      have e := sg_inj (F.sg_spec _) h4; subst e
      have e := sg_inj (F.sg_spec _) h5; subst e
      exact .inr ⟨a, b, h1, Subtype.ext ((F.ns_iff h6 a).1 h7),
        Subtype.ext (F.eq_j.1 ((F.nsj_iff ((F.h.j_mem _ _).2 m.x.2) b).1 h3))⟩
  · rw [F.sg_iff.1 hc]
    exact (hR _ _).2 ⟨F.mem_sN F.nz, F.mem_jN F.nz, F.tt0, .inl ⟨F.sg_spec _, rfl⟩⟩
  · intro a b hab k hk n' hn' hpa a' ha' b' hb' hpb
    obtain ⟨_, _, hab, _⟩ := (hR _ _).1 hab
    have hab0 := hab
    obtain ⟨a, b, rfl, rfl, hab⟩ := F.τ_ty hab
    have e := sg_inj (F.sg_spec _) hk; subst e
    have e1 := (F.ns_iff hn' a).1 hpa
    have e2 := (F.nsj_iff hb' b).1 hpb
    have e3 := F.sg_iff.1 ha'
    refine (hR _ _).2 ⟨by rw [e3, e1]; exact F.mem_sN _, e2 ▸ F.mem_jN _, ?_,
      .inr ⟨_, _, hab0, ⟨_, _, ha', hk, hn', hpa⟩, hpb⟩⟩
    rw [e3, e1, e2]; exact F.tts hab
theorem tt_ex (n : F.Nt) : ∃ m, F.TT n m := by
  haveI := F.h.ne
  refine F.ind (p := fun n => ∃ m, F.TT n m) (F.in_congr (F.in_of 0 (p := fun n => ∃ c m, Sg E c n ∧ SRel E F.τ c m) (by st)) fun n => ?_)
    ⟨_, F.tt0⟩ (fun n ⟨m, h⟩ => ⟨_, F.tts h⟩) n
  refine ⟨fun ⟨c, m, hc, h⟩ => ?_, fun ⟨m, h⟩ => ⟨_, _, F.sg_spec _, h⟩⟩
  obtain ⟨_, m', _, rfl, _⟩ := F.τ_ty h
  exact ⟨m', by rw [F.sg_iff.1 hc] at h; exact h⟩
theorem tt_ex' (m : F.Nt) : ∃ n, F.TT n m := by
  haveI := F.h.ne
  refine F.ind (p := fun m => ∃ n, F.TT n m) (F.in_congr (F.in_ofj 1 (p := fun m => ∃ n, SRel E F.τ n m) (by st)) fun n => ?_)
    ⟨_, F.tt0⟩ (fun n ⟨m, h⟩ => ⟨_, F.tts h⟩) m
  refine ⟨fun ⟨m, h⟩ => ?_, fun ⟨m, h⟩ => ⟨_, h⟩⟩
  obtain ⟨n', _, rfl, _, _⟩ := F.τ_ty h
  exact ⟨n', h⟩
theorem tt_fun {n m m' : F.Nt} (h : F.TT n m) (h' : F.TT n m') : m = m' := by
  haveI := F.h.ne
  have key : ∀ n : F.Nt, ∀ m m', F.TT n m → F.TT n m' → m = m' := by
    refine F.ind (F.in_congr (F.in_of 0 (p := fun n => ∀ c, Sg E c n → ∀ m m', SRel E F.τ c m → SRel E F.τ c m' → m = m')
      (by st)) fun n => ?_) ?_ ?_
    · refine ⟨fun H m m' h h' => Subtype.ext (F.eq_j.1 (H _ (F.sg_spec _) _ _ h h')), fun H c hc m m' h h' => ?_⟩
      rw [F.sg_iff.1 hc] at h h'
      obtain ⟨_, m1, _, rfl, _⟩ := F.τ_ty h
      obtain ⟨_, m2, _, rfl, _⟩ := F.τ_ty h'
      rw [H _ _ h h']
    · intro m m' h h'
      rcases F.tt_inv h with ⟨_, rfl⟩ | ⟨a, _, _, e, _⟩
      · rcases F.tt_inv h' with ⟨_, rfl⟩ | ⟨a, _, _, e, _⟩
        · rfl
        · exact absurd e.symm (F.ns_ne a)
      · exact absurd e.symm (F.ns_ne a)
    · intro n ih m m' h h'
      rcases F.tt_inv h with ⟨e, _⟩ | ⟨a, b, h1, e1, rfl⟩
      · exact absurd e (F.ns_ne n)
      · rcases F.tt_inv h' with ⟨e, _⟩ | ⟨a', b', h2, e2, rfl⟩
        · exact absurd e (F.ns_ne n)
        · rw [← F.ns_inj e1] at h1; rw [← F.ns_inj e2] at h2; rw [ih _ _ h1 h2]
  exact key n m m' h h'
theorem TT_inj {n n' m : F.Nt} (h : F.TT n m) (h' : F.TT n' m) : n = n' := by
  haveI := F.h.ne
  have key : ∀ m : F.Nt, ∀ n n', F.TT n m → F.TT n' m → n = n' := by
    refine F.ind (F.in_congr (F.in_ofj 1 (p := fun m => ∀ n n', SRel E F.τ n m → SRel E F.τ n' m → n = n')
      (by st)) fun n => ?_) ?_ ?_
    · refine ⟨fun H m m' h h' => Subtype.ext (F.sg_eq (H _ _ h h')), fun H m m' h h' => ?_⟩
      obtain ⟨m1, _, rfl, _, _⟩ := F.τ_ty h
      obtain ⟨m2, _, rfl, _, _⟩ := F.τ_ty h'
      rw [H _ _ h h']
    · intro m m' h h'
      rcases F.tt_inv h with ⟨rfl, _⟩ | ⟨_, a, _, _, e⟩
      · rcases F.tt_inv h' with ⟨rfl, _⟩ | ⟨_, a, _, _, e⟩
        · rfl
        · exact absurd e.symm (F.ns_ne a)
      · exact absurd e.symm (F.ns_ne a)
    · intro n ih m m' h h'
      rcases F.tt_inv h with ⟨_, e⟩ | ⟨a, b, h1, rfl, e1⟩
      · exact absurd e (F.ns_ne n)
      · rcases F.tt_inv h' with ⟨_, e⟩ | ⟨a', b', h2, rfl, e2⟩
        · exact absurd e (F.ns_ne n)
        · rw [← F.ns_inj e1] at h1; rw [← F.ns_inj e2] at h2; rw [ih _ _ h1 h2]
  exact key m n n' h h'
noncomputable def θ (n : F.Nt) : F.Nt := (F.tt_ex n).choose
theorem θ_iff {n m : F.Nt} : F.TT n m ↔ m = F.θ n :=
  ⟨fun h => F.tt_fun h (F.tt_ex n).choose_spec, fun e => e ▸ (F.tt_ex n).choose_spec⟩
theorem θ_spec (n : F.Nt) : F.TT n (F.θ n) := F.θ_iff.2 rfl

/-! ### Order and parity -/
abbrev Le (n m : M) : Prop := ∀ C, E n C → F.Cl C → E m C
abbrev Ev (n : M) : Prop := ∀ C, E F.ze.1 C → (∀ m, E m C → ∀ c, E c F.X → PP E F.p F.q c F.k0 m →
  ∀ d, E d F.X → PP E F.p F.q d F.k0 c → E d C) → E n C
theorem in_of_mem (C : M) : F.IN fun n => E n.1 C := ⟨C, fun _ => Iff.rfl⟩

theorem le_z (a : F.Nt) : F.Le a.1 F.nz.1 ↔ a = F.nz := by
  haveI := F.h.ne
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨C, _, hC⟩ := cmp F.h 0 (p := fun n => n ≠ F.nz.1) (by st) F.Ns
    refine ((hC _).1 (h C ((hC _).2 ⟨a.2, fun e => hn (Subtype.ext e)⟩) ?_)).2 rfl
    intro m hm c hc hp
    have hm := (hC _).1 hm
    rw [F.ns_iff hc ⟨m, hm.1⟩] at hp
    exact (hC _).2 ⟨hp ▸ (F.ns _).2, fun e => F.ns_ne _ (Subtype.ext (hp.symm.trans e))⟩
  · rintro rfl C h _; exact h
theorem le_s (a b : F.Nt) : F.Le a.1 (F.ns b).1 ↔ F.Le a.1 b.1 ∨ a = F.ns b := by
  haveI := F.h.ne
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have h1 : ¬ F.Le a.1 b.1 := fun h => hn (.inl h)
    have h2 : a ≠ F.ns b := fun h => hn (.inr h)
    obtain ⟨C, hC⟩ := Classical.not_forall.1 h1
    obtain ⟨c1, hC⟩ := Classical.not_imp.1 hC
    obtain ⟨c2, c3⟩ := Classical.not_imp.1 hC
    obtain ⟨D, _, hD⟩ := cmp F.h 0 (p := fun n => E n C ∧ n ≠ (F.ns b).1) (by st) F.Ns
    refine ((hD _).1 (h D ((hD _).2 ⟨a.2, c1, fun e => h2 (Subtype.ext e)⟩) ?_)).2.2 rfl
    intro m hm c hc hp
    have hm := (hD _).1 hm
    have hp' := hp
    rw [F.ns_iff hc ⟨m, hm.1⟩] at hp
    refine (hD _).2 ⟨hp ▸ (F.ns _).2, c2 _ hm.2.1 _ hc hp', fun e => ?_⟩
    have := F.ns_inj (Subtype.ext (hp.symm.trans e))
    exact c3 (this ▸ hm.2.1)
  · rintro (h | rfl) C h1 h2
    · exact h2 _ (h C h1 h2) _ (F.ns b).x.2 ((F.ns_iff (F.ns b).x.2 b).2 rfl)
    · exact h1
theorem ev_z : F.Ev F.nz.1 := fun _ h _ => h
theorem ev_ss {a : F.Nt} (h : F.Ev a.1) : F.Ev (F.ns (F.ns a)).1 := fun C h1 h2 =>
  h2 _ (h C h1 h2) _ (F.ns a).x.2 ((F.ns_iff (F.ns a).x.2 a).2 rfl) _ (F.ns (F.ns a)).x.2
    ((F.ns_iff (F.ns (F.ns a)).x.2 (F.ns a)).2 rfl)
theorem ev_ind {p : F.Nt → Prop} (hp : F.IN p) (h0 : p F.nz)
    (hs : ∀ n, F.Ev n.1 → p n → p (F.ns (F.ns n))) {n : F.Nt} (h : F.Ev n.1) : p n := by
  haveI := F.h.ne
  obtain ⟨C, hC⟩ := hp
  obtain ⟨D, _, hD⟩ := cmp F.h 0 (p := fun n => E n C ∧ F.Ev n) (by unfold Ev PP; st) F.Ns
  refine (hC n).2 ((hD _).1 (h D ((hD _).2 ⟨F.nz.2, (hC _).1 h0, F.ev_z⟩) ?_)).2.1
  intro m hm c hc hp d hd hp'
  have hm := (hD m).1 hm
  rw [F.ns_iff hc ⟨m, hm.1⟩] at hp
  subst hp
  rw [F.ns_iff hd (F.ns _)] at hp'
  subst hp'
  exact (hD _).2 ⟨(F.ns _).2, (hC _).1 (hs _ hm.2.2 ((hC ⟨m, hm.1⟩).2 hm.2.1)), F.ev_ss hm.2.2⟩
theorem ev_s (a : F.Nt) : F.Ev (F.ns a).1 ↔ ¬ F.Ev a.1 := by
  haveI := F.h.ne
  constructor
  · intro h1 h2
    refine F.ev_ind (p := fun n => ¬ F.Ev (F.ns n).1) ?_ ?_ ?_ h2 h1
    · refine F.in_congr (F.in_of 0 (p := fun n => ∀ c, E c F.X → PP E F.p F.q c F.k0 n → ¬ F.Ev c)
        (by unfold Ev PP; st)) fun n => ?_
      refine ⟨fun H => H _ (F.ns n).x.2 ((F.ns_iff (F.ns n).x.2 n).2 rfl), fun H c hc hp => ?_⟩
      rw [(F.ns_iff hc n).1 hp]; exact H
    · intro h
      refine F.ev_ind (p := fun n => n ≠ F.ns F.nz) ?_ (fun e => F.ns_ne _ e.symm)
        (fun n _ _ e => F.ns_ne _ (F.ns_inj e)) h rfl
      exact F.in_congr (F.in_of 0 (p := fun n => n ≠ (F.ns F.nz).1) (by st)) fun n =>
        not_congr ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩
    · intro n _ hn h
      refine F.ev_ind (p := fun m => m ≠ F.ns (F.ns (F.ns n))) ?_ (fun e => F.ns_ne _ e.symm)
        (fun m hm _ e => hn (F.ns_inj (F.ns_inj e) ▸ hm)) h rfl
      exact F.in_congr (F.in_of 0 (p := fun m => m ≠ (F.ns (F.ns (F.ns n))).1) (by st)) fun n =>
        not_congr ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩
  · intro h
    refine (F.ind (p := fun n => F.Ev n.1 ∨ F.Ev (F.ns n).1) ?_ (.inl F.ev_z) ?_ a).resolve_left h
    · refine F.in_congr (F.in_of 0 (p := fun n => F.Ev n ∨ ∃ c, E c F.X ∧ PP E F.p F.q c F.k0 n ∧ F.Ev c)
        (by unfold Ev PP; st)) fun n => or_congr Iff.rfl ?_
      refine ⟨fun ⟨c, hc, hp, H⟩ => (F.ns_iff hc n).1 hp ▸ H,
        fun H => ⟨_, (F.ns n).x.2, (F.ns_iff (F.ns n).x.2 n).2 rfl, H⟩⟩
    · rintro n (h | h)
      · exact .inr (F.ev_ss h)
      · exact .inl h

/-- The chain structure on the numbers of `X`. -/
noncomputable def cs : CS F.Nt :=
  haveI := F.h.ne
  { z := F.nz, s := F.ns, θ := F.θ, I := F.IN, le := fun a b => F.Le a.1 b.1, ev := fun a => F.Ev a.1
    ind := F.ind
    s_inj := F.ns_inj
    s_ne := F.ns_ne
    θ_inj := fun {a b} e => F.TT_inj (F.θ_spec a) (e ▸ F.θ_spec b)
    θ_surj := fun b => let ⟨a, h⟩ := F.tt_ex' b; ⟨a, (F.θ_iff.1 h).symm⟩
    θ_z := (F.θ_iff.1 F.tt0).symm
    θ_s := fun a => (F.θ_iff.1 (F.tts (F.θ_spec a))).symm
    I_congr := F.in_congr
    I_not := fun ⟨C, hC⟩ => F.in_congr (F.in_of 0 (p := fun n => ¬ E n C) (by st)) fun n => not_congr (hC n).symm
    I_and := fun ⟨C, hC⟩ ⟨D, hD⟩ => F.in_congr (F.in_of 0 (p := fun n => E n C ∧ E n D) (by st)) fun n =>
      and_congr (hC n).symm (hD n).symm
    I_all := fun {p} ⟨C, hC⟩ => F.in_congr (F.in_of 0
      (p := fun n => ∀ k, E k F.Ns → F.Le k n → E k C) (by unfold Le Cl PP; st)) fun n =>
        ⟨fun H k hk => (hC k).2 (H k.1 k.2 hk), fun H k hk h => (hC ⟨k, hk⟩).1 (H ⟨k, hk⟩ h)⟩
    I_s := fun {p} ⟨C, hC⟩ => F.in_congr (F.in_of 0
      (p := fun n => ∃ c, E c F.X ∧ PP E F.p F.q c F.k0 n ∧ E c C) (by unfold PP; st)) fun n =>
        ⟨fun ⟨c, hc, hp, H⟩ => (hC _).2 ((F.ns_iff hc n).1 hp ▸ H),
          fun H => ⟨_, (F.ns n).x.2, (F.ns_iff (F.ns n).x.2 n).2 rfl, (hC _).1 H⟩⟩
    I_θ := fun {p} ⟨C, hC⟩ => F.in_congr (F.in_of 0
      (p := fun n => ∃ c m, Sg E c n ∧ SRel E F.τ c m ∧ E m (j C)) (by st)) fun n => by
        constructor
        · rintro ⟨c, m, hc, h, H⟩
          rw [F.sg_iff.1 hc] at h
          obtain ⟨_, m, _, rfl, _⟩ := F.τ_ty h
          rw [← F.θ_iff.1 h]; exact (hC _).2 ((F.h.j_mem _ _).1 H)
        · exact fun H => ⟨_, _, F.sg_spec _, F.θ_spec n, (F.h.j_mem _ _).2 ((hC _).1 H)⟩
    I_le := fun a => F.in_of 0 (p := fun n => F.Le a.1 n) (by unfold Le Cl PP; st)
    I_ge := fun a => F.in_of 0 (p := fun n => F.Le n a.1) (by unfold Le Cl PP; st)
    I_eq := fun a => F.in_congr (F.in_of 0 (p := fun n => n = a.1) (by st)) fun n =>
      ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩
    I_ev := F.in_of 0 (p := F.Ev) (by unfold Ev PP; st)
    le_z := F.le_z
    le_s := F.le_s
    ev_z := F.ev_z
    ev_s := F.ev_s }
end Fr
end IZ.Dir
