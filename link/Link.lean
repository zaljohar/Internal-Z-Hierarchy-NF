/-
The link between this repository and HANSON-PROOF, checked as one theorem:
`Con(ZF)` implies that the integer-indexed hierarchy with acyclic sets has a model.
-/
import Boffa.BoffaForward
import InternalZ.Direct.Infinite

namespace Link
open Boffa Boffa.MembershipLanguage Boffa.InternalSets Boffa.InternalFunctionFormulas
  Boffa.InternalWellOrdering Boffa.InternalSetRanks
universe u
variable {M : Type u} {E : M → M → Prop}

/-! Formulas with named variables and formulas with bound variables counted from inside. -/
def tr : {n : Nat} → (Nat → Fin n) → IZ.Fm → Formula n
  | _, ρ, .mem i k => .member (ρ i) (ρ k)
  | _, ρ, .eq i k => .equal (ρ i) (ρ k)
  | _, _, .fls => .falsum
  | _, ρ, .imp p q => .implies (tr ρ p) (tr ρ q)
  | _, ρ, .all i p => .all (tr (fun k => if k = i then 0 else (ρ k).succ) p)
theorem tr_sat (N : Nat) : ∀ (φ : IZ.Fm) {n : Nat} (ρ : Nat → Fin n) (v : Nat → M) (env : Fin n → M),
    φ.Lt N → (∀ i, i < N → env (ρ i) = v i) → (Realize E (tr ρ φ) env ↔ φ.sat E v) := by
  intro φ
  induction φ with
  | mem i k => intro n ρ v env h1 h2; simp only [tr, Realize, IZ.Fm.sat, h2 i h1.1, h2 k h1.2]
  | eq i k => intro n ρ v env h1 h2; simp only [tr, Realize, IZ.Fm.sat, h2 i h1.1, h2 k h1.2]
  | fls => intro n ρ v env _ _; exact Iff.rfl
  | imp p q hp hq => intro n ρ v env h1 h2; exact imp_congr (hp ρ v env h1.1 h2) (hq ρ v env h1.2 h2)
  | all i p hp =>
    intro n ρ v env h1 h2
    refine forall_congr' fun x => hp _ _ _ h1.2 fun k hk => ?_
    by_cases e : k = i
    · simp only [e, IZ.upd, ite_true]; rfl
    · simp only [e, IZ.upd, ite_false]; exact h2 k hk

theorem sep' (hz : ZFModel E) (φ : IZ.Fm) (v : Nat → M) (a : M) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ φ.sat E (IZ.upd v 0 x) := by
  obtain ⟨N, hN⟩ := φ.lt_ex
  obtain ⟨b, hb⟩ := hz.separation N (tr (fun i => if h : i ≠ 0 ∧ i < N then (⟨i, h.2⟩ : Fin N).succ else 0) φ)
    (fun i => v i) a
  refine ⟨b, fun x => (hb x).trans (and_congr_right fun _ => tr_sat N φ _ _ _ hN fun i hi => ?_)⟩
  by_cases e : i = 0
  · subst e; simp only [ne_eq, not_true_eq_false, false_and, dite_false, IZ.upd, ite_true]; rfl
  · simp only [ne_eq, e, not_false_eq_true, hi, and_self, dite_true, IZ.upd, ite_false]; rfl

theorem rep' (hz : ZFModel E) (φ : IZ.Fm) (v : Nat → M) (a : M)
    (hf : ∀ x, E x a → ∃ y, φ.sat E (IZ.upd (IZ.upd v 0 x) 1 y) ∧ ∀ y', φ.sat E (IZ.upd (IZ.upd v 0 x) 1 y') → y' = y) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ φ.sat E (IZ.upd (IZ.upd v 0 x) 1 y) := by
  obtain ⟨N, hN⟩ := φ.lt_ex
  let ρ : Nat → Fin (N+1+1) := fun i => if i = 0 then 0 else if h : i ≠ 1 ∧ i < N then (⟨i, h.2⟩ : Fin N).succ.succ else (0 : Fin (N+1)).succ
  have key : ∀ x y, Realize E (tr ρ φ) (extend x (extend y fun i : Fin N => v i)) ↔ φ.sat E (IZ.upd (IZ.upd v 0 x) 1 y) := fun x y => by
    refine tr_sat N φ _ _ _ hN fun i hi => ?_
    by_cases e : i = 0
    · subst e; simp only [ρ, IZ.upd, ite_true]; rfl
    · by_cases e1 : i = 1
      · subst e1; simp only [ρ, IZ.upd, ite_true, ne_eq, not_true_eq_false, false_and, dite_false, one_ne_zero, ite_false]; rfl
      · simp only [ρ, e, e1, ne_eq, not_false_eq_true, hi, and_self, dite_true, IZ.upd, ite_false]; rfl
  obtain ⟨b, hb⟩ := hz.replacement N (tr ρ φ) (fun i => v i) a fun x hx => by
    obtain ⟨y, h1, h2⟩ := hf x hx
    exact ⟨y, (key x y).2 h1, fun y' h3 => h2 y' ((key x y').1 h3)⟩
  exact ⟨b, fun y => (hb y).trans (exists_congr fun x => and_congr_right fun _ => key x y)⟩

/-! The two definitions of ordered pairs, of equinumerosity and of Scott cardinals agree. -/
theorem pair_iff (hz : ZFModel E) (p a b : M) : IsOrderedPair E p a b ↔ IZ.SPair E p a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩ z
    rw [hp z]
    exact or_congr ⟨by rintro rfl; exact hs, fun h => hz.extensionality _ _ fun w => (h w).trans (hs w).symm⟩
      ⟨by rintro rfl; exact ht, fun h => hz.extensionality _ _ fun w => (h w).trans (ht w).symm⟩
  · intro h
    obtain ⟨s, hs⟩ := hz.pairing a a
    obtain ⟨t, ht⟩ := hz.pairing a b
    have hs : IsSingleton E s a := fun w => (hs w).trans or_self_iff
    refine ⟨s, t, hs, ht, fun z => (h z).trans (or_congr ?_ ?_)⟩
    · exact ⟨fun h => hz.extensionality _ _ fun w => (h w).trans (hs w).symm, by rintro rfl; exact hs⟩
    · exact ⟨fun h => hz.extensionality _ _ fun w => (h w).trans (ht w).symm, by rintro rfl; exact ht⟩
theorem rel_iff (hz : ZFModel E) (f a b : M) : Rel E f a b ↔ IZ.SRel E f a b :=
  exists_congr fun p => by rw [pair_iff hz, and_comm]
theorem equi_iff (hz : ZFModel E) (a b : M) : ScottCardinals.Equip E a b ↔ IZ.Equi E a b := by
  have : Nonempty M := ⟨a⟩
  constructor
  · rintro ⟨f, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    have ty : ∀ {x y}, Rel E f x y → E x a ∧ E y b := fun {x y} ⟨p, hp, hpf⟩ => by
      obtain ⟨x', hx, y', hy, hp'⟩ := h1 p hpf
      obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).1 ((isOrderedPair_iff hz _ _ _).1 hp ▸ (isOrderedPair_iff hz _ _ _).1 hp')
      exact ⟨hx, hy⟩
    refine ⟨f, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy⟩ := h3 x hx
      exact ⟨y, ⟨(ty hy).2, (rel_iff hz _ _ _).1 hy⟩, fun y' h => h2 _ _ _ ((rel_iff hz _ _ _).2 h.2) hy⟩
    · obtain ⟨x, hx⟩ := h5 y hy
      exact ⟨x, ⟨(ty hx).1, (rel_iff hz _ _ _).1 hx⟩, fun x' h => h4 _ _ _ ((rel_iff hz _ _ _).2 h.2) hx⟩
  · rintro ⟨g, h1, h2⟩
    obtain ⟨f, hf⟩ := IZ.Dir.fsep (sep' hz) (p := fun p => ∃ x y, E x a ∧ E y b ∧ IZ.SPair E p x y) (by unfold IZ.SPair; fo) g
    have hf' : ∀ x y, Rel E f x y ↔ E x a ∧ E y b ∧ IZ.SRel E g x y := fun x y => by
      rw [rel_iff hz]
      constructor
      · rintro ⟨p, hp, hxy⟩
        obtain ⟨h3, x', y', hx, hy, h4⟩ := (hf p).1 hp
        obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).1 ((isOrderedPair_iff hz _ _ _).1 ((pair_iff hz _ _ _).2 hxy) ▸
          (isOrderedPair_iff hz _ _ _).1 ((pair_iff hz _ _ _).2 h4))
        exact ⟨hx, hy, p, h3, hxy⟩
      · rintro ⟨hx, hy, p, hp, hxy⟩; exact ⟨p, (hf p).2 ⟨hp, x, y, hx, hy, hxy⟩, hxy⟩
    refine ⟨f, ⟨⟨⟨fun p hp => ?_, fun x y z hy hz' => ?_⟩, fun x hx => ?_⟩, fun x y z hx hy => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨_, x, y, hx, hy, h4⟩ := (hf p).1 hp; exact ⟨x, hx, y, hy, (pair_iff hz _ _ _).2 h4⟩
    · obtain ⟨a1, a2, a3⟩ := (hf' _ _).1 hy
      obtain ⟨_, b2, b3⟩ := (hf' _ _).1 hz'
      obtain ⟨_, _, u⟩ := h1 x a1
      rw [u y ⟨a2, a3⟩, u z ⟨b2, b3⟩]
    · obtain ⟨y, ⟨a1, a2⟩, _⟩ := h1 x hx; exact ⟨y, (hf' _ _).2 ⟨hx, a1, a2⟩⟩
    · obtain ⟨a1, a2, a3⟩ := (hf' _ _).1 hx
      obtain ⟨b1, _, b3⟩ := (hf' _ _).1 hy
      obtain ⟨_, _, u⟩ := h2 z a2
      rw [u x ⟨a1, a3⟩, u y ⟨b1, b3⟩]
    · obtain ⟨x, ⟨a1, a2⟩, _⟩ := h2 y hy; exact ⟨x, (hf' _ _).2 ⟨a1, hy, a2⟩⟩

/-- `y` has a smaller rank than `x`. -/
def Lower (E : M → M → Prop) (y x : M) : Prop := ∃ α β, IsRank E y α ∧ IsRank E x β ∧ E α β
theorem scott (hz : ZFModel E) {x c : M} (hc : ScottCardinals.Scott E x c) : IZ.Scott E (Lower E) c x := by
  obtain ⟨α, ⟨y0, e0, r0⟩, hm, hc⟩ := hc
  refine ⟨⟨y0, (hc y0).2 ⟨e0, r0⟩⟩, fun y => (hc y).trans ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩⟩
  · exact (equi_iff hz _ _).1 (ScottCardinals.symm hz h1)
  · rintro y' h3 ⟨α', β, h4, h5, h6⟩
    rw [rank_unique hz h5 h2] at h6
    exact hm α' h6 ⟨y', ScottCardinals.symm hz ((equi_iff hz _ _).2 h3), h4⟩
  · exact ScottCardinals.symm hz ((equi_iff hz _ _).2 h1)
  · have e := ScottCardinals.symm hz ((equi_iff hz _ _).2 h1)
    have r := isRank_rank hz y
    rcases InternalOrdinals.ordinal_trichotomy hz (isRank_isOrdinal hz r) (isRank_isOrdinal hz r0) with h | h | h
    · exact (hm _ h ⟨y, e, r⟩).elim
    · exact h ▸ r
    · exact (h2 y0 ((equi_iff hz _ _).1 (ScottCardinals.symm hz e0)) ⟨_, _, r0, r, h⟩).elim

/-- A model of `ZF` with a shifting automorphism, as in HANSON-PROOF, is a model of the theory of
version 3 as stated in this repository. -/
theorem isBoffaZF (hz : ZFModel E) (j : MembershipIso E E) (hs : ScottCardinals.ShiftModel E j) :
    IZ.IsBoffaZF E (Lower E) j.toEquiv where
  ext := hz.extensionality
  empty := hz.empty_set
  pairing := hz.pairing
  union a := let ⟨b, hb⟩ := hz.union a; ⟨b, fun x => (hb x).trans (exists_congr fun _ => and_comm)⟩
  power := hz.power_set
  infinity := by
    obtain ⟨i, e, h1, h2, h3⟩ := hz.infinity
    exact ⟨i, ⟨e, h1, h2⟩, fun x hx => let ⟨s, h4, h5⟩ := h3 x hx; ⟨s, h5, h4⟩⟩
  foundation := hz.foundation
  sep := sep' hz
  rep := rep' hz
  j_inj _ _ e := j.toEquiv.injective e
  j_surj := j.toEquiv.surjective
  j_mem := j.map_mem
  shift := by
    obtain ⟨x, c, p, h1, h2, h3⟩ := hs
    obtain ⟨α, ⟨y0, e0, r0⟩, h4⟩ := id h1
    have hy : E y0 c := (h4.2 y0).2 ⟨e0, r0⟩
    obtain ⟨q, hq⟩ := hz.power_set y0
    have e1 : ScottCardinals.Equip E p q := by
      obtain ⟨f, hf⟩ := e0
      have u : ∀ {a p}, IsPowerset E a p → p = power hz a := fun h => hz.extensionality _ _ fun z =>
        (h z).trans (mem_power hz _ _).symm
      rw [u h2, u hq]
      exact ScottCardinals.power_equip hz hf.1 hf.1.1 hf.2
    exact ⟨c, y0, q, hy, scott hz (ScottCardinals.congr hz e0 h1), hq, scott hz (ScottCardinals.congr hz e1 h3)⟩

/-- **Con(ZF) implies the consistency of the integer-indexed hierarchy with acyclic sets.** -/
theorem hza_of_conZF (h : BoffaTheory.ConZF) : ∃ (U : Type) (A : IZ.Str U), IZ.IsHZA A := by
  obtain ⟨M, _, E, j, hz, hs⟩ := BoffaTheory.countableShift_of_countableZF (BoffaTheory.conZF_iff.mp h)
  exact IZ.Dir.zf_to_hza (isBoffaZF hz j hs)
/-- `Con(ZF)` implies that the starting theory has a model. -/
theorem boffa_of_conZF (h : BoffaTheory.ConZF) : ∃ (M : Type) (E : M → M → Prop) (S : M → Prop) (j : M → M),
    IZ.IsBoffa E S j := by
  obtain ⟨M, _, E, j, hz, hs⟩ := BoffaTheory.countableShift_of_countableZF (BoffaTheory.conZF_iff.mp h)
  exact ⟨M, E, _, _, IZ.Dir.zf_boffa (isBoffaZF hz j hs)⟩
end Link
