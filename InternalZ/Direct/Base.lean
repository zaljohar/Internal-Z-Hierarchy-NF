/-
The base objects: the tier objects `tt x z` and the indices `bb z`, for `x ∈ X` and integers `z`.
The members of `tt x z'` are the `tt w z` with `z' = z + 1` and `w` in the subset of `X` that
Boffa's shift assigns to `j(x)`; the only member of `bb z'` is `bb z`.
-/
import InternalZ.Direct.Frame
import InternalZ.Direct.Schemata
namespace IZ.Dir
universe u
namespace Fr
variable {M : Type u} {E : M → M → Prop} {S : M → Prop} {j : M → M} (F : Fr E S j)
include F
open CS CS.Zt
abbrev Z := Zt F.Nt
noncomputable def enc : F.Z → F.Xt
  | pos n => F.pp F.K0 n.x
  | neg n => F.pp F.K1 n.x
theorem x_inj {a b : F.Nt} (h : a.x = b.x) : a = b := Subtype.ext (congrArg (fun n : F.Xt => n.1) h)
theorem enc_inj {z z' : F.Z} (h : F.enc z = F.enc z') : z = z' := by
  cases z <;> cases z' <;> have h := F.pp_inj h
  · rw [F.x_inj h.2]
  · exact absurd h.1 F.K01
  · exact absurd h.1.symm F.K01
  · rw [F.x_inj h.2]
noncomputable def tt (x : F.Xt) (z : F.Z) : F.Xt := F.pp F.K0 (F.pp x (F.enc z))
noncomputable def bb (z : F.Z) : F.Xt := F.pp F.K1 (F.enc z)
theorem tt_inj {x x' : F.Xt} {z z' : F.Z} (h : F.tt x z = F.tt x' z') : x = x' ∧ z = z' := by
  have := F.pp_inj (F.pp_inj h).2; exact ⟨this.1, F.enc_inj this.2⟩
theorem bb_inj {z z' : F.Z} (h : F.bb z = F.bb z') : z = z' := F.enc_inj (F.pp_inj h).2
theorem tt_bb {x : F.Xt} {z z' : F.Z} (h : F.tt x z = F.bb z') : False := F.K01 (F.pp_inj h).1

abbrev IsT (c x z : M) : Prop := E c F.X ∧ ∃ d, E d F.X ∧ PP E F.p F.q c F.k0 d ∧ PP E F.p F.q d x z
abbrev IsTj (c x z : M) : Prop := E c (j F.X) ∧ ∃ d, E d (j F.X) ∧ PP E (j F.p) (j F.q) c (j F.k0) d ∧
  PP E (j F.p) (j F.q) d x z
theorem isT_iff {c : M} (x : F.Xt) (z : F.Z) : F.IsT c x.1 (F.enc z).1 ↔ c = (F.tt x z).1 := by
  constructor
  · rintro ⟨hc, d, hd, h1, h2⟩
    have := (F.pp_iff hd x _).1 h2; subst this
    exact (F.pp_iff hc F.K0 _).1 h1
  · rintro rfl
    exact ⟨(F.tt x z).2, _, (F.pp x (F.enc z)).2, F.pp_spec _ _, F.pp_spec _ _⟩
theorem isTj_iff {c : M} (x : F.Xt) (z : F.Z) : F.IsTj c (j x.1) (j (F.enc z).1) ↔ c = j (F.tt x z).1 := by
  constructor
  · rintro ⟨hc, d, hd, h1, h2⟩
    have := (F.ppj_iff hd x _).1 h2; subst this
    exact (F.ppj_iff hc F.K0 _).1 h1
  · rintro rfl
    have k : ∀ x : F.Xt, E (j x.1) (j F.X) := fun x => (F.h.j_mem _ _).2 x.2
    exact ⟨k _, _, k (F.pp x (F.enc z)), (F.ppj_iff (k _) F.K0 _).2 rfl, (F.ppj_iff (k _) _ _).2 rfl⟩
theorem isB_iff {c : M} (hc : E c F.X) (z : F.Z) : PP E F.p F.q c F.k1 (F.enc z).1 ↔ c = (F.bb z).1 :=
  F.pp_iff hc F.K1 _
theorem isBj_iff {c : M} (hc : E c (j F.X)) (z : F.Z) :
    PP E (j F.p) (j F.q) c (j F.k1) (j (F.enc z).1) ↔ c = j (F.bb z).1 := F.ppj_iff hc F.K1 _

theorem zs_ex : ∃ C, ∀ c, E c C ↔ ∃ z, c = (F.enc z).1 := by
  haveI := F.h.ne
  obtain ⟨C, _, hC⟩ := cmp F.h 0 (p := fun c => ∃ n, E n F.Ns ∧ (PP E F.p F.q c F.k0 n ∨ PP E F.p F.q c F.k1 n))
    (by unfold PP; st) F.X
  refine ⟨C, fun c => (hC c).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hc, n, hn, h | h⟩
    · exact ⟨pos ⟨n, hn⟩, (F.pp_iff hc F.K0 (Nt.x ⟨n, hn⟩)).1 h⟩
    · exact ⟨neg ⟨n, hn⟩, (F.pp_iff hc F.K1 (Nt.x ⟨n, hn⟩)).1 h⟩
  · rintro ⟨z, rfl⟩
    refine ⟨(F.enc z).2, ?_⟩
    cases z with
    | pos n => exact ⟨n.1, n.2, .inl (F.pp_spec F.K0 n.x)⟩
    | neg n => exact ⟨n.1, n.2, .inr (F.pp_spec F.K1 n.x)⟩
noncomputable def Zs : M := F.zs_ex.choose
theorem mem_Zs {c : M} : E c F.Zs ↔ ∃ z, c = (F.enc z).1 := F.zs_ex.choose_spec c
theorem mem_jZs {c : M} : E c (j F.Zs) ↔ ∃ z, c = j (F.enc z).1 := by
  obtain ⟨c, rfl⟩ := F.h.j_surj c
  rw [F.h.j_mem, F.mem_Zs]; simp only [F.eq_j]

/-- The successor relation of the integers as a set. -/
theorem nu_ex : ∃ ν, ∀ a y, SRel E ν a y ↔ ∃ z z', F.cs.Nx z z' ∧ a = F.sg (F.enc z).1 ∧ y = j (F.enc z').1 := by
  haveI := F.h.ne
  have jx : ∀ x : F.Xt, E (j x.1) (j F.X) := fun x => (F.h.j_mem _ _).2 x.2
  obtain ⟨ν, hν⟩ := rel_ex F.h 1 (R := fun a y =>
      (∃ c n a' m w, Sg E a c ∧ PP E F.p F.q c F.k0 n ∧ E c F.X ∧ Sg E a' n ∧ SRel E F.τ a' m ∧ E w (j F.X) ∧
        PP E (j F.p) (j F.q) w (j F.k0) m ∧ PP E (j F.p) (j F.q) y (j F.k0) w) ∨
      (a = F.sg (F.enc (neg F.nz)).1 ∧ y = j (F.enc (pos F.nz)).1) ∨
      ∃ c v n a' m, Sg E a c ∧ E c F.X ∧ PP E F.p F.q c F.k1 v ∧ E v F.X ∧ PP E F.p F.q v F.k0 n ∧ Sg E a' n ∧
        SRel E F.τ a' m ∧ PP E (j F.p) (j F.q) y (j F.k1) m)
    (by unfold PP Sg; st) (F.ps_ex F.Zs).choose (j F.Zs)
  refine ⟨ν, fun a y => (hν a y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, hy, h⟩
    obtain ⟨z', rfl⟩ := F.mem_jZs.1 hy
    have hy : E (j (F.enc z').1) (j F.X) := (F.h.j_mem _ _).2 (F.enc z').2
    rcases h with ⟨c, n, a', m, w, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨rfl, h⟩ | ⟨c, v, n, a', m, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · obtain ⟨n', m', rfl, rfl, h9⟩ := F.τ_ty h5
      have := sg_inj h4 (F.sg_spec _); subst this
      have := (F.nsj_iff h6 m').1 h7; subst this
      have e := F.θ_iff.1 h9; subst e
      refine ⟨pos n', _, .p n', ?_, (F.ppj_iff hy F.K0 (F.ns (F.θ n')).x).1 h8⟩
      rw [(F.pp_iff h3 F.K0 n'.x).1 h2] at h1; exact F.sg_iff.1 h1
    · exact ⟨_, _, .o, rfl, h⟩
    · obtain ⟨n', m', rfl, rfl, h9⟩ := F.τ_ty h7
      have := sg_inj h6 (F.sg_spec _); subst this
      have := (F.ns_iff h4 n').1 h5; subst this
      have e := F.θ_iff.1 h9; subst e
      refine ⟨neg (F.ns n'), _, .n n', ?_, (F.ppj_iff hy F.K1 (F.θ n').x).1 h8⟩
      rw [(F.pp_iff h2 F.K1 (F.ns n').x).1 h3] at h1; exact F.sg_iff.1 h1
  · rintro ⟨z, z', h, rfl, rfl⟩
    refine ⟨((F.ps_ex F.Zs).choose_spec _).2 ⟨_, F.mem_Zs.2 ⟨z, rfl⟩, rfl⟩, F.mem_jZs.2 ⟨z', rfl⟩, ?_⟩
    cases h with
    | p n =>
      exact .inl ⟨_, n.1, _, _, j (F.ns (F.θ n)).1, F.sg_spec _, F.pp_spec F.K0 n.x, (F.enc _).2, F.sg_spec _,
        F.θ_spec n, jx (F.ns _).x, (F.nsj_iff (jx (F.ns _).x) _).2 rfl, (F.ppj_iff (jx _) F.K0 (F.ns _).x).2 rfl⟩
    | o => exact .inr (.inl ⟨rfl, rfl⟩)
    | n n =>
      exact .inr (.inr ⟨_, (F.ns n).1, n.1, _, _, F.sg_spec _, (F.enc _).2, F.pp_spec F.K1 (F.ns n).x, (F.ns n).x.2,
        (F.ns_iff (F.ns n).x.2 n).2 rfl, F.sg_spec _, F.θ_spec n, (F.ppj_iff (jx _) F.K1 (F.θ n).x).2 rfl⟩)
noncomputable def ν : M := F.nu_ex.choose
theorem ν_iff (z z' : F.Z) : SRel E F.ν (F.sg (F.enc z).1) (j (F.enc z').1) ↔ F.cs.Nx z z' := by
  rw [ν, F.nu_ex.choose_spec]
  constructor
  · rintro ⟨a, b, h, h1, h2⟩
    rw [F.enc_inj (Subtype.ext (F.sg_eq h1)), F.enc_inj (Subtype.ext (F.eq_j.1 h2))]; exact h
  · exact fun h => ⟨z, z', h, rfl, rfl⟩
theorem ν_ty {a y : M} (h : SRel E F.ν a y) : ∃ z z', F.cs.Nx z z' ∧ a = F.sg (F.enc z).1 ∧ y = j (F.enc z').1 :=
  (F.nu_ex.choose_spec a y).1 h

/-- `w` belongs to the subset of `X` assigned to `j(x)`. -/
def wi (w x : F.Xt) : Prop := ∃ s, SRel E F.β (j x.1) s ∧ E w.1 s
theorem wi_ext {x x' : F.Xt} (h : ∀ w, F.wi w x ↔ F.wi w x') : x = x' := by
  have hx := (F.h.j_mem x.1 F.X).2 x.2
  have hx' := (F.h.j_mem x'.1 F.X).2 x'.2
  obtain ⟨s, h1, h2, h3⟩ := F.b_ex _ hx
  obtain ⟨s', h1', h2', h3'⟩ := F.b_ex _ hx'
  have k : ∀ q (hq : E q F.X), (E q s ↔ E q s') := fun q hq => by
    have := h ⟨q, hq⟩
    constructor
    · intro hs
      obtain ⟨t, ht, hw⟩ := this.1 ⟨s, (h3 s).2 rfl, hs⟩
      rw [(h3' t).1 ht] at hw; exact hw
    · intro hs
      obtain ⟨t, ht, hw⟩ := this.2 ⟨s', (h3' s').2 rfl, hs⟩
      rw [(h3 t).1 ht] at hw; exact hw
  have e : s = s' := F.h.ext _ _ h1 h1' fun q =>
    ⟨fun hq => (k q (h2 q hq)).1 hq, fun hq => (k q (h2' q hq)).2 hq⟩
  exact Subtype.ext (F.eq_j.1 (F.b_inj _ _ s hx hx' ((h3 s).2 rfl) ((h3' s).2 e)))
/-- Every subset of `X` is assigned to some `j(x)`. -/
theorem wi_ex (i : Nat) {p : M → Prop} (hp : Def E [i] (fun e => p e.1)) : ∃ x : F.Xt, ∀ w, F.wi w x ↔ p w.1 := by
  obtain ⟨s, h1, h2⟩ := cmp F.h i hp F.X
  obtain ⟨y, h3, h4⟩ := F.b_surj s h1 fun q hq => ((h2 q).1 hq).1
  obtain ⟨x, rfl⟩ := F.inj h3
  obtain ⟨s', _, _, h6⟩ := F.b_ex _ h3
  refine ⟨x, fun w => ⟨fun ⟨t, ht, hw⟩ => ?_, fun h => ⟨s, h4, (h2 _).2 ⟨w.2, h⟩⟩⟩⟩
  rw [(h6 t).1 ht, ← (h6 s).1 h4] at hw; exact ((h2 _).1 hw).2

theorem B_ex : ∃ B, ∀ c, E c B ↔ ∃ z, (∃ x, c = (F.tt x z).1) ∨ c = (F.bb z).1 := by
  haveI := F.h.ne
  obtain ⟨B, _, hB⟩ := cmp F.h 0 (p := fun c => ∃ z, E z F.Zs ∧ ((∃ x, E x F.X ∧ F.IsT c x z) ∨ PP E F.p F.q c F.k1 z))
    (by unfold IsT PP; st) F.X
  refine ⟨B, fun c => (hB c).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hc, z, hz, ⟨x, hx, h⟩ | h⟩ <;> obtain ⟨z, rfl⟩ := F.mem_Zs.1 hz
    · exact ⟨z, .inl ⟨⟨x, hx⟩, (F.isT_iff ⟨x, hx⟩ z).1 h⟩⟩
    · exact ⟨z, .inr ((F.isB_iff hc z).1 h)⟩
  · rintro ⟨z, ⟨x, rfl⟩ | rfl⟩
    · exact ⟨(F.tt x z).2, _, F.mem_Zs.2 ⟨z, rfl⟩, .inl ⟨x.1, x.2, (F.isT_iff x z).2 rfl⟩⟩
    · exact ⟨(F.bb z).2, _, F.mem_Zs.2 ⟨z, rfl⟩, .inr ((F.isB_iff (F.bb z).2 z).2 rfl)⟩
noncomputable def BB : M := F.B_ex.choose
theorem mem_BB {c : M} : E c F.BB ↔ ∃ z, (∃ x, c = (F.tt x z).1) ∨ c = (F.bb z).1 := F.B_ex.choose_spec c
theorem BB_X {c : M} (h : E c F.BB) : E c F.X := by
  obtain ⟨z, ⟨x, rfl⟩ | rfl⟩ := F.mem_BB.1 h
  · exact (F.tt x z).2
  · exact (F.bb z).2
theorem tt_B (x : F.Xt) (z : F.Z) : E (F.tt x z).1 F.BB := F.mem_BB.2 ⟨z, .inl ⟨x, rfl⟩⟩
theorem bb_B (z : F.Z) : E (F.bb z).1 F.BB := F.mem_BB.2 ⟨z, .inr rfl⟩

theorem rho_ex : ∃ ρ, ∀ a y, SRel E ρ a y ↔
    (∃ w x z z', F.cs.Nx z z' ∧ F.wi w x ∧ a = F.sg (F.tt w z).1 ∧ y = j (F.tt x z').1) ∨
    ∃ z z', F.cs.Nx z z' ∧ a = F.sg (F.bb z).1 ∧ y = j (F.bb z').1 := by
  haveI := F.h.ne
  obtain ⟨ρ, hρ⟩ := rel_ex F.h 1 (R := fun a y =>
      (∃ c w z x' z' a' s, Sg E a c ∧ E w F.X ∧ F.IsT c w z ∧ E x' (j F.X) ∧ F.IsTj y x' z' ∧ Sg E a' z ∧
        SRel E F.ν a' z' ∧ SRel E F.β x' s ∧ E w s) ∨
      ∃ c z z' a', Sg E a c ∧ E c F.X ∧ PP E F.p F.q c F.k1 z ∧ E y (j F.X) ∧ PP E (j F.p) (j F.q) y (j F.k1) z' ∧
        Sg E a' z ∧ SRel E F.ν a' z')
    (by unfold IsT IsTj PP Sg; st) (F.ps_ex F.BB).choose (j F.BB)
  refine ⟨ρ, fun a y => (hρ a y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, _, ⟨c, w, z, x', z', a', s, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ |
      ⟨c, z, z', a', h1, h2, h3, h4, h5, h6, h7⟩⟩
    · obtain ⟨z, z', h, rfl, rfl⟩ := F.ν_ty h7
      have := sg_inj h6 (F.sg_spec _); subst this
      obtain ⟨x, rfl⟩ := F.inj h4
      refine .inl ⟨⟨w, h2⟩, x, z, z', h, ⟨s, h8, h9⟩, ?_, (F.isTj_iff x z').1 h5⟩
      rw [← F.sg_iff, ← (F.isT_iff ⟨w, h2⟩ z).1 h3]; exact h1
    · obtain ⟨z, z', h, rfl, rfl⟩ := F.ν_ty h7
      have := sg_inj h6 (F.sg_spec _); subst this
      refine .inr ⟨z, z', h, ?_, (F.isBj_iff h4 z').1 h5⟩
      rw [← F.sg_iff, ← (F.isB_iff h2 z).1 h3]; exact h1
  · have k : ∀ {c}, E c F.BB → E (F.sg c) (F.ps_ex F.BB).choose := fun h =>
      ((F.ps_ex F.BB).choose_spec _).2 ⟨_, h, rfl⟩
    rintro (⟨w, x, z, z', h, ⟨s, h1, h2⟩, rfl, rfl⟩ | ⟨z, z', h, rfl, rfl⟩)
    · exact ⟨k (F.tt_B w z), (F.h.j_mem _ _).2 (F.tt_B x z'), .inl ⟨_, w.1, _, _, _, _, s, F.sg_spec _, w.2,
        (F.isT_iff w z).2 rfl, (F.h.j_mem _ _).2 x.2, (F.isTj_iff x z').2 rfl, F.sg_spec _, (F.ν_iff z z').2 h, h1, h2⟩⟩
    · exact ⟨k (F.bb_B z), (F.h.j_mem _ _).2 (F.bb_B z'), .inr ⟨_, _, _, _, F.sg_spec _, (F.bb z).2,
        (F.isB_iff (F.bb z).2 z).2 rfl, (F.h.j_mem _ _).2 (F.bb z').2,
        (F.isBj_iff ((F.h.j_mem _ _).2 (F.bb z').2) z').2 rfl, F.sg_spec _, (F.ν_iff z z').2 h⟩⟩
noncomputable def ρ : M := F.rho_ex.choose
/-- Membership of base objects. -/
theorem ρ_tt {u : M} {x : F.Xt} {z' : F.Z} : SRel E F.ρ (F.sg u) (j (F.tt x z').1) ↔
    ∃ w z, F.cs.Nx z z' ∧ F.wi w x ∧ u = (F.tt w z).1 := by
  rw [ρ, F.rho_ex.choose_spec]
  constructor
  · rintro (⟨w, x', z, w', h, h1, h2, h3⟩ | ⟨z, w', _, _, h3⟩)
    · obtain ⟨rfl, rfl⟩ := F.tt_inj (Subtype.ext (F.eq_j.1 h3))
      exact ⟨w, z, h, h1, F.sg_eq h2⟩
    · exact (F.tt_bb (Subtype.ext (F.eq_j.1 h3))).elim
  · rintro ⟨w, z, h, h1, rfl⟩; exact .inl ⟨w, x, z, z', h, h1, rfl, rfl⟩
theorem ρ_bb {u : M} {z' : F.Z} : SRel E F.ρ (F.sg u) (j (F.bb z').1) ↔ ∃ z, F.cs.Nx z z' ∧ u = (F.bb z).1 := by
  rw [ρ, F.rho_ex.choose_spec]
  constructor
  · rintro (⟨w, x', z, w', _, _, _, h3⟩ | ⟨z, w', h, h2, h3⟩)
    · exact (F.tt_bb (Subtype.ext (F.eq_j.1 h3)).symm).elim
    · rw [F.bb_inj (Subtype.ext (F.eq_j.1 h3))]; exact ⟨z, h, F.sg_eq h2⟩
  · rintro ⟨z, h, rfl⟩; exact .inr ⟨z, z', h, rfl, rfl⟩
theorem ρ_ty (a y : M) (h : SRel E F.ρ a y) : ∃ u v, E u F.BB ∧ E v F.BB ∧ Sg E a u ∧ y = j v := by
  rcases (F.rho_ex.choose_spec a y).1 h with ⟨w, x, z, z', _, _, rfl, rfl⟩ | ⟨z, z', _, rfl, rfl⟩
  · exact ⟨_, _, F.tt_B w z, F.tt_B x z', F.sg_spec _, rfl⟩
  · exact ⟨_, _, F.bb_B z, F.bb_B z', F.sg_spec _, rfl⟩
theorem b_ext (v v' : M) (hv : E v F.BB) (hv' : E v' F.BB) (h : ∃ c, SRel E F.ρ c (j v))
    (he : ∀ c, SRel E F.ρ c (j v) ↔ SRel E F.ρ c (j v')) : v = v' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨u, _, _, _, hu, _⟩ := F.ρ_ty _ _ hc
  rw [F.sg_iff] at hu; subst hu
  have hc' := (he _).1 hc
  obtain ⟨z, ⟨x, rfl⟩ | rfl⟩ := F.mem_BB.1 hv <;> obtain ⟨z', ⟨x', rfl⟩ | rfl⟩ := F.mem_BB.1 hv'
  · obtain ⟨w, y, h1, _, e⟩ := F.ρ_tt.1 hc
    obtain ⟨w', y', h2, _, e'⟩ := F.ρ_tt.1 hc'
    rw [← (F.tt_inj (Subtype.ext (e.symm.trans e'))).2] at h2
    have := F.cs.nx_fun h1 h2; subst this
    have k : ∀ {x x' : F.Xt}, (∀ c, SRel E F.ρ c (j (F.tt x z).1) ↔ SRel E F.ρ c (j (F.tt x' z).1)) →
        ∀ w, F.wi w x → F.wi w x' := fun he w hw => by
      obtain ⟨t, _, _, h3, e⟩ := F.ρ_tt.1 ((he _).1 (F.ρ_tt.2 ⟨w, y, h1, hw, rfl⟩))
      rw [(F.tt_inj (Subtype.ext e)).1]; exact h3
    rw [F.wi_ext fun w => ⟨k he w, k (fun c => (he c).symm) w⟩]
  · obtain ⟨w, y, h1, _, e⟩ := F.ρ_tt.1 hc
    obtain ⟨y', h2, e'⟩ := F.ρ_bb.1 hc'
    exact (F.tt_bb (Subtype.ext (e.symm.trans e'))).elim
  · obtain ⟨y', h2, e'⟩ := F.ρ_bb.1 hc
    obtain ⟨w, y, h1, _, e⟩ := F.ρ_tt.1 hc'
    exact (F.tt_bb (Subtype.ext (e.symm.trans e'))).elim
  · obtain ⟨y, h1, e⟩ := F.ρ_bb.1 hc
    obtain ⟨y', h2, e'⟩ := F.ρ_bb.1 hc'
    rw [← F.bb_inj (Subtype.ext (e.symm.trans e'))] at h2
    rw [F.cs.nx_fun h1 h2]

theorem emb_tt (z : F.Z) : ∃ f, Emb E f F.BB F.BB ∧ ∀ a b, SRel E f a b ↔ E a F.BB ∧ F.IsT b a (F.enc z).1 := by
  haveI := F.h.ne
  obtain ⟨f, hf, hf'⟩ := emb_of F.h 0 (R := fun a b => F.IsT b a (F.enc z).1) (by unfold IsT PP; st)
    (A := F.BB) (B := F.BB) (fun a ha => ⟨_, F.tt_B ⟨a, F.BB_X ha⟩ z, (F.isT_iff ⟨a, F.BB_X ha⟩ z).2 rfl⟩)
    (fun a a' b b' ha ha' _ _ h h' => by
      have h := (F.isT_iff ⟨a, F.BB_X ha⟩ z).1 h
      have h' := (F.isT_iff ⟨a', F.BB_X ha'⟩ z).1 h'
      subst h; subst h'
      exact ⟨fun e => by subst e; rfl, fun e => congrArg Subtype.val (F.tt_inj (Subtype.ext e)).1⟩)
  refine ⟨f, hf, fun a b => (hf' a b).trans ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩⟩
  rw [(F.isT_iff ⟨a, F.BB_X h.1⟩ z).1 h.2]; exact F.tt_B _ _
theorem kappa_ex {PB : M} (hP : ∀ s, E s PB ↔ S s ∧ ∀ q, E q s → E q F.BB) : ∃ κ, Emb E κ PB (j F.BB) := by
  haveI := F.h.ne
  let z := pos F.nz
  have k : ∀ {y s}, E y (j F.X) → SRel E F.β y s → ∀ s', SRel E F.β y s' ↔ s' = s := fun {y s} h1 h2 => by
    obtain ⟨t, _, _, h3⟩ := F.b_ex y h1
    rw [(h3 s).1 h2]; exact h3
  obtain ⟨κ, h, _⟩ := emb_of F.h 0 (R := fun s y => ∃ y', E y' (j F.X) ∧ SRel E F.β y' s ∧ F.IsTj y y' (j (F.enc z).1))
    (by unfold IsTj PP; st) (A := PB) (B := j F.BB)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := (hP s).1 hs
      obtain ⟨y, h3, h4⟩ := F.b_surj s h1 fun q hq => F.BB_X (h2 q hq)
      obtain ⟨x, rfl⟩ := F.inj h3
      exact ⟨_, (F.h.j_mem _ _).2 (F.tt_B x z), _, h3, h4, (F.isTj_iff x z).2 rfl⟩)
    (fun s s' y y' _ _ _ _ ⟨t, h1, h2, h3⟩ ⟨t', h1', h2', h3'⟩ => by
      obtain ⟨x, rfl⟩ := F.inj h1
      obtain ⟨x', rfl⟩ := F.inj h1'
      have h3 := (F.isTj_iff x z).1 h3
      have h3' := (F.isTj_iff x' z).1 h3'
      subst h3; subst h3'
      constructor
      · rintro rfl; rw [Subtype.ext (F.eq_j.1 (F.b_inj _ _ s h1 h1' h2 h2'))]
      · intro e
        have := (F.tt_inj (Subtype.ext (F.eq_j.1 e))).1; subst this
        exact ((k h1 h2 s').1 h2').symm)
  exact ⟨κ, h⟩
theorem omega_ex {PB : M} (hP : ∀ s, E s PB ↔ S s ∧ ∀ q, E q s → E q F.BB) : ∃ ω, Emb E ω (j F.BB) PB ∧
    ∀ x s, SRel E ω x s → ∀ z, ¬ E (F.bb z).1 s := by
  haveI := F.h.ne
  let z := pos F.nz
  have key : ∀ (x : F.Xt) (s : M), (∀ u, E u s ↔ ∃ w, E w F.X ∧ (∃ t, SRel E F.β (j x.1) t ∧ E w t) ∧ F.IsT u w (F.enc z).1) →
      ∀ u, E u s ↔ ∃ w, F.wi w x ∧ u = (F.tt w z).1 := fun x s h u => (h u).trans
    ⟨fun ⟨w, h1, h2, h3⟩ => ⟨⟨w, h1⟩, h2, (F.isT_iff ⟨w, h1⟩ z).1 h3⟩,
      fun ⟨w, h1, h2⟩ => ⟨w.1, w.2, h1, (F.isT_iff w z).2 h2⟩⟩
  obtain ⟨ω, h, h'⟩ := emb_of F.h 1 (R := fun x s => ∀ u, E u s ↔ ∃ w, E w F.X ∧ (∃ t, SRel E F.β x t ∧ E w t) ∧
      F.IsT u w (F.enc z).1) (by unfold IsT PP; st) (A := j F.BB) (B := PB)
    (fun x hx => by
      obtain ⟨s, h1, h2⟩ := cmp F.h 0 (p := fun u => ∃ w, E w F.X ∧ (∃ t, SRel E F.β x t ∧ E w t) ∧
        F.IsT u w (F.enc z).1) (by unfold IsT PP; st) F.BB
      exact ⟨s, (hP s).2 ⟨h1, fun q hq => ((h2 q).1 hq).1⟩, fun u => (h2 u).trans ⟨fun h => h.2,
        fun h => ⟨by obtain ⟨w, hw, _, h⟩ := h; rw [(F.isT_iff ⟨w, hw⟩ z).1 h]; exact F.tt_B _ _, h⟩⟩⟩)
    (fun x x' s s' hx hx' hs hs' h h' => by
      obtain ⟨x, rfl⟩ := F.h.j_surj x; obtain ⟨x', rfl⟩ := F.h.j_surj x'
      have h := key ⟨x, F.BB_X ((F.h.j_mem _ _).1 hx)⟩ s h
      have h' := key ⟨x', F.BB_X ((F.h.j_mem _ _).1 hx')⟩ s' h'
      constructor
      · intro e
        have := F.eq_j.1 e; subst this
        exact F.h.ext _ _ ((hP s).1 hs).1 ((hP s').1 hs').1 fun u => (h u).trans (h' u).symm
      · rintro rfl
        have k : ∀ {x x' : F.Xt}, (∀ u, E u s ↔ ∃ w, F.wi w x ∧ u = (F.tt w z).1) →
            (∀ u, E u s ↔ ∃ w, F.wi w x' ∧ u = (F.tt w z).1) → ∀ w, F.wi w x → F.wi w x' := fun h h' w hw => by
          obtain ⟨t, ht, e⟩ := (h' _).1 ((h _).2 ⟨w, hw, rfl⟩)
          rw [(F.tt_inj (Subtype.ext e)).1]; exact ht
        exact congrArg (fun x : F.Xt => j x.1) (F.wi_ext fun w => ⟨k h h' w, k h' h w⟩))
  refine ⟨ω, h, fun x s hs z' hz => ?_⟩
  obtain ⟨hx, _, hR⟩ := (h' _ _).1 hs
  obtain ⟨x, rfl⟩ := F.h.j_surj x
  obtain ⟨w, _, e⟩ := (key ⟨x, F.BB_X ((F.h.j_mem _ _).1 hx)⟩ s hR _).1 hz
  exact F.tt_bb (Subtype.ext e).symm

noncomputable def bas : Bas E S j where
  h := F.h
  m := F.m
  m_j := F.m_j
  B := F.BB
  ρ := F.ρ
  m_B h := F.m_X (F.BB_X h)
  m_v v hv := F.m_v v (F.BB_X hv)
  ρ_ty := F.ρ_ty
  b_ext := F.b_ext
  b0 := (F.bb (pos F.nz)).1
  b1 := (F.bb (neg F.nz)).1
  b0B := F.bb_B _
  b1B := F.bb_B _
  b01 v c c' h1 h2 h3 h4 := by
    obtain ⟨_, v, _, hv, _, rfl⟩ := F.ρ_ty _ _ h3
    rw [F.sg_iff.1 h1] at h3; rw [F.sg_iff.1 h2] at h4
    obtain ⟨z, ⟨x, rfl⟩ | rfl⟩ := F.mem_BB.1 hv
    · obtain ⟨_, _, _, _, e⟩ := F.ρ_tt.1 h3
      exact F.tt_bb (Subtype.ext e.symm)
    · obtain ⟨z1, h5, e1⟩ := F.ρ_bb.1 h3
      obtain ⟨z2, h6, e2⟩ := F.ρ_bb.1 h4
      rw [← F.bb_inj (Subtype.ext e1)] at h5
      rw [← F.bb_inj (Subtype.ext e2)] at h6
      cases F.cs.nx_inj h5 h6
  i0 := (F.emb_tt (pos F.nz)).choose
  i1 := (F.emb_tt (neg F.nz)).choose
  i0E := (F.emb_tt (pos F.nz)).choose_spec.1
  i1E := (F.emb_tt (neg F.nz)).choose_spec.1
  i01 a a' c h1 h2 := by
    have h1 := ((F.emb_tt (pos F.nz)).choose_spec.2 _ _).1 h1
    have h2 := ((F.emb_tt (neg F.nz)).choose_spec.2 _ _).1 h2
    have e1 := (F.isT_iff ⟨a, F.BB_X h1.1⟩ _).1 h1.2
    have e2 := (F.isT_iff ⟨a', F.BB_X h2.1⟩ _).1 h2.2
    cases (F.tt_inj (Subtype.ext (e1.symm.trans e2))).2
  PB := (pw_ex F.h F.BB).choose
  PB_iff := (pw_ex F.h F.BB).choose_spec.2
  κ := (F.kappa_ex (pw_ex F.h F.BB).choose_spec.2).choose
  κE := (F.kappa_ex (pw_ex F.h F.BB).choose_spec.2).choose_spec
  ω := (F.omega_ex (pw_ex F.h F.BB).choose_spec.2).choose
  ωE := (F.omega_ex (pw_ex F.h F.BB).choose_spec.2).choose_spec.1
  ω0 x s h := ⟨(F.omega_ex (pw_ex F.h F.BB).choose_spec.2).choose_spec.2 x s h _,
    (F.omega_ex (pw_ex F.h F.BB).choose_spec.2).choose_spec.2 x s h _⟩
end Fr
end IZ.Dir
