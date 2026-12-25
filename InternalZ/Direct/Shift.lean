/-
From Boffa's shift to the data of `Frame.lean`: the shift passes from a set to its power set and to
its set of singletons, which gives a set `X` with a pairing function and with elements that avoid
the marker `{∅}`.
-/
import InternalZ.Direct.Hier
namespace IZ.Dir
universe u
variable {M : Type u} {E : M → M → Prop} {S : M → Prop} {j : M → M}

/-- `X` has a shift: a set-coded bijection of `j(X)` onto the power set of `X`. -/
structure Sh (E : M → M → Prop) (S : M → Prop) (j : M → M) (X β : M) : Prop where
  ex : ∀ y, E y (j X) → ∃ s, S s ∧ (∀ q, E q s → E q X) ∧ ∀ s', SRel E β y s' ↔ s' = s
  surj : ∀ s, S s → (∀ q, E q s → E q X) → ∃ y, E y (j X) ∧ SRel E β y s
  inj : ∀ y y' s, E y (j X) → E y' (j X) → SRel E β y s → SRel E β y' s → y = y'

section
variable (h : IsBoffa0 E S j)
include h
theorem Sh.pw {X β Q : M} (hs : Sh E S j X β) (hQ : ∀ s, E s Q ↔ S s ∧ ∀ q, E q s → E q X) :
    ∃ β', Sh E S j Q β' := by
  haveI := h.ne
  have hjQ : ∀ Y, E Y (j Q) ↔ S Y ∧ ∀ y, E y Y → E y (j X) := fun Y => by
    obtain ⟨Y, rfl⟩ := h.j_surj Y
    rw [h.j_mem, hQ, h.j_set]
    refine and_congr Iff.rfl ⟨fun H y hy => ?_, fun H q hq => (h.j_mem _ _).1 (H _ ((h.j_mem _ _).2 hq))⟩
    obtain ⟨y, rfl⟩ := h.j_surj y
    exact (h.j_mem _ _).2 (H _ ((h.j_mem _ _).1 hy))
  obtain ⟨P, _, hP⟩ := pw_ex h Q
  obtain ⟨β', hβ⟩ := rel_ex h 1 (R := fun Y s => ∀ t, E t s ↔ ∃ y, E y Y ∧ SRel E β y t) (by st) (j Q) P
  refine ⟨β', fun Y hY => ?_, fun s h1 h2 => ?_, fun Y Y' s hY hY' h1 h2 => ?_⟩
  · obtain ⟨s, h1, h2⟩ := cmp h 0 (p := fun t => ∃ y, E y Y ∧ SRel E β y t) (by st) Q
    have h3 : ∀ t, E t s ↔ ∃ y, E y Y ∧ SRel E β y t := fun t => (h2 t).trans
      ⟨fun h => h.2, fun ⟨y, h3, h4⟩ => ⟨by
        obtain ⟨s, a1, a2, a3⟩ := hs.ex y (((hjQ Y).1 hY).2 y h3)
        rw [(a3 t).1 h4]; exact (hQ _).2 ⟨a1, a2⟩, y, h3, h4⟩⟩
    refine ⟨s, h1, fun q hq => ((h2 q).1 hq).1, fun s' => ⟨fun h4 => ?_, ?_⟩⟩
    · obtain ⟨_, a1, a2⟩ := (hβ _ _).1 h4
      exact h.ext _ _ ((hP _).1 a1).1 h1 fun t => (a2 t).trans (h3 t).symm
    · rintro rfl; exact (hβ _ _).2 ⟨hY, (hP _).2 ⟨h1, fun q hq => ((h2 q).1 hq).1⟩, h3⟩
  · obtain ⟨Y, h3, h4⟩ := cmp h 0 (p := fun y => ∃ t, E t s ∧ SRel E β y t) (by st) (j X)
    have hY : E Y (j Q) := (hjQ Y).2 ⟨h3, fun y hy => ((h4 y).1 hy).1⟩
    refine ⟨Y, hY, (hβ _ _).2 ⟨hY, (hP _).2 ⟨h1, h2⟩, fun t => ⟨fun ht => ?_, ?_⟩⟩⟩
    · obtain ⟨a1, a2⟩ := (hQ t).1 (h2 t ht)
      obtain ⟨y, a3, a4⟩ := hs.surj t a1 a2
      exact ⟨y, (h4 y).2 ⟨a3, t, ht, a4⟩, a4⟩
    · rintro ⟨y, hy, hyt⟩
      obtain ⟨a1, t', a2, a3⟩ := (h4 y).1 hy
      obtain ⟨_, _, _, a4⟩ := hs.ex y a1
      rw [(a4 t).1 hyt, ← (a4 t').1 a3]; exact a2
  · have k : ∀ {Y Y'}, E Y (j Q) → E Y' (j Q) → SRel E β' Y s → SRel E β' Y' s → ∀ y, E y Y → E y Y' := by
      intro Y Y' hY hY' h1 h2 y hy
      have a1 := ((hjQ Y).1 hY).2 y hy
      obtain ⟨t, _, _, a2⟩ := hs.ex y a1
      have a2 := (a2 t).2 rfl
      obtain ⟨y', a3, a4⟩ := (((hβ _ _).1 h2).2.2 t).1 ((((hβ _ _).1 h1).2.2 t).2 ⟨y, hy, a2⟩)
      rw [hs.inj y y' t a1 (((hjQ Y').1 hY').2 y' a3) a2 a4]; exact a3
    exact h.ext _ _ ((hjQ _).1 hY).1 ((hjQ _).1 hY').1 fun y => ⟨k hY hY' h1 h2 y, k hY' hY h2 h1 y⟩

theorem psg_ex (A : M) : ∃ B, S B ∧ ∀ c, E c B ↔ ∃ a, E a A ∧ Sg E c a := by
  haveI := h.ne
  obtain ⟨P, _, hP⟩ := h.power A
  obtain ⟨B, h1, hB⟩ := cmp h 1 (p := fun c => ∃ a, E a A ∧ Sg E c a) (by st) P
  exact ⟨B, h1, fun c => (hB c).trans ⟨fun h => h.2, fun ⟨a, h1, h2⟩ =>
    ⟨(hP c).2 fun w hw => (h2 w).1 hw ▸ h1, a, h1, h2⟩⟩⟩
theorem sg_j {c a : M} : Sg E (j c) (j a) ↔ Sg E c a := by
  constructor
  · exact fun H w => (h.j_mem w c).symm.trans ((H _).trans ⟨h.j_inj _ _, congrArg _⟩)
  · intro H w
    obtain ⟨w, rfl⟩ := h.j_surj w
    exact (h.j_mem w c).trans ((H w).trans ⟨congrArg _, h.j_inj _ _⟩)
theorem Sh.sg {X β Q : M} (hs : Sh E S j X β) (hQ : ∀ c, E c Q ↔ ∃ a, E a X ∧ Sg E c a) :
    ∃ β', Sh E S j Q β' := by
  haveI := h.ne
  have hjQ : ∀ Y, E Y (j Q) ↔ ∃ y, E y (j X) ∧ Sg E Y y := fun Y => by
    obtain ⟨Y, rfl⟩ := h.j_surj Y
    rw [h.j_mem, hQ]
    constructor
    · rintro ⟨a, h1, h2⟩; exact ⟨j a, (h.j_mem _ _).2 h1, (sg_j h).2 h2⟩
    · rintro ⟨y, h1, h2⟩
      obtain ⟨y, rfl⟩ := h.j_surj y
      exact ⟨y, (h.j_mem _ _).1 h1, (sg_j h).1 h2⟩
  obtain ⟨P, _, hP⟩ := pw_ex h Q
  obtain ⟨β', hβ⟩ := rel_ex h 2 (R := fun Y s => ∃ y t, Sg E Y y ∧ SRel E β y t ∧
    ∀ c, E c s ↔ ∃ w, E w t ∧ Sg E c w) (by st) (j Q) P
  refine ⟨β', fun Y hY => ?_, fun s h1 h2 => ?_, fun Y Y' s hY hY' h1 h2 => ?_⟩
  · obtain ⟨y, hy, hYy⟩ := (hjQ Y).1 hY
    obtain ⟨t, a1, a2, a3⟩ := hs.ex y hy
    obtain ⟨s, b1, b2⟩ := psg_ex h t
    have b3 : ∀ q, E q s → E q Q := fun q hq => by
      obtain ⟨a, c1, c2⟩ := (b2 q).1 hq; exact (hQ q).2 ⟨a, a2 a c1, c2⟩
    refine ⟨s, b1, b3, fun s' => ⟨fun h4 => ?_, ?_⟩⟩
    · obtain ⟨_, c1, y', t', c2, c3, c4⟩ := (hβ _ _).1 h4
      have := sg_inj hYy c2; subst this
      have := (a3 t').1 c3; subst this
      exact h.ext _ _ ((hP _).1 c1).1 b1 fun c => (c4 c).trans (b2 c).symm
    · rintro rfl; exact (hβ _ _).2 ⟨hY, (hP _).2 ⟨b1, b3⟩, y, t, hYy, (a3 t).2 rfl, b2⟩
  · obtain ⟨t, a1, a2⟩ := cmp h 0 (p := fun w => ∃ c, E c s ∧ Sg E c w) (by st) X
    obtain ⟨y, a3, a4⟩ := hs.surj t a1 fun q hq => ((a2 q).1 hq).1
    obtain ⟨Y, hY⟩ := sg_ex h y
    have hYQ := (hjQ Y).2 ⟨y, a3, hY⟩
    refine ⟨Y, hYQ, (hβ _ _).2 ⟨hYQ, (hP _).2 ⟨h1, h2⟩, y, t, hY, a4, fun c => ⟨fun hc => ?_, ?_⟩⟩⟩
    · obtain ⟨a, b1, b2⟩ := (hQ c).1 (h2 c hc)
      exact ⟨a, (a2 a).2 ⟨b1, c, hc, b2⟩, b2⟩
    · rintro ⟨w, hw, hcw⟩
      obtain ⟨_, c', b1, b2⟩ := (a2 w).1 hw
      rw [sg_uniq h hcw b2]; exact b1
  · obtain ⟨y, hy, hYy⟩ := (hjQ Y).1 hY
    obtain ⟨y', hy', hYy'⟩ := (hjQ Y').1 hY'
    obtain ⟨_, _, z, t, c1, c2, c3⟩ := (hβ _ _).1 h1
    obtain ⟨_, _, z', t', c1', c2', c3'⟩ := (hβ _ _).1 h2
    have := sg_inj hYy c1; subst this
    have := sg_inj hYy' c1'; subst this
    have k : ∀ {t t'}, (∀ c, E c s ↔ ∃ w, E w t ∧ Sg E c w) → (∀ c, E c s ↔ ∃ w, E w t' ∧ Sg E c w) →
        ∀ w, E w t → E w t' := fun h1 h2 w hw => by
      obtain ⟨c, hc⟩ := sg_ex h w
      obtain ⟨w', e1, e2⟩ := (h2 c).1 ((h1 c).2 ⟨w, hw, hc⟩)
      rw [sg_inj hc e2]; exact e1
    obtain ⟨r, d1, _, d2⟩ := hs.ex y hy
    obtain ⟨r', d1', _, d2'⟩ := hs.ex y' hy'
    have e := (d2 t).1 c2; subst e
    have e := (d2' t').1 c2'; subst e
    have : t = t' := h.ext _ _ d1 d1' fun w => ⟨k c3 c3' w, k c3' c3 w⟩
    subst this
    have := hs.inj _ _ _ hy hy' c2 c2'; subst this
    exact sg_uniq h hYy hYy'

/-- Two set-coded injections of `A` into itself with disjoint ranges. -/
def Two (E : M → M → Prop) (A f g : M) : Prop := Emb E f A A ∧ Emb E g A A ∧ ∀ a b c, SRel E f a c → ¬ SRel E g b c
theorem Emb.sg {f A Q : M} (hf : Emb E f A A) (hQ : ∀ c, E c Q ↔ ∃ a, E a A ∧ Sg E c a) :
    ∃ g, Emb E g Q Q ∧ ∀ c d, SRel E g c d → ∃ a b, Sg E c a ∧ Sg E d b ∧ SRel E f a b := by
  haveI := h.ne
  obtain ⟨g, h1, h2⟩ := emb_of h 1 (R := fun c d => ∃ a b, Sg E c a ∧ Sg E d b ∧ SRel E f a b) (by st) (A := Q) (B := Q)
    (fun c hc => by
      obtain ⟨a, ha, hca⟩ := (hQ c).1 hc
      obtain ⟨b, hb⟩ := hf.ex ha
      obtain ⟨d, hd⟩ := sg_ex h b
      exact ⟨d, (hQ d).2 ⟨b, (hf.ty hb).2, hd⟩, a, b, hca, hd, hb⟩)
    (fun c c' d d' _ _ _ _ ⟨a, b, h1, h2, h3⟩ ⟨a', b', h1', h2', h3'⟩ => by
      have := hf.iff h3 h3'
      constructor
      · rintro rfl; have e := this.1 (sg_inj h1 h1'); subst e; exact sg_uniq h h2 h2'
      · rintro rfl; have e := this.2 (sg_inj h2 h2'); subst e; exact sg_uniq h h1 h1')
  exact ⟨g, h1, fun c d hcd => ((h2 c d).1 hcd).2.2⟩
theorem Two.sg {A f g Q : M} (hf : Two E A f g) (hQ : ∀ c, E c Q ↔ ∃ a, E a A ∧ Sg E c a) : ∃ f' g', Two E Q f' g' := by
  obtain ⟨f', h1, h2⟩ := hf.1.sg h hQ
  obtain ⟨g', h3, h4⟩ := hf.2.1.sg h hQ
  refine ⟨f', g', h1, h3, fun a b c h5 h6 => ?_⟩
  obtain ⟨_, _, _, e1, h7⟩ := h2 _ _ h5
  obtain ⟨_, _, _, e2, h8⟩ := h4 _ _ h6
  rw [sg_inj e1 e2] at h7; exact hf.2.2 _ _ _ h7 h8
/-- An injection of `X` into itself that misses a point gives two on the power set. -/
theorem two_pw {X i c Q : M} (hc : E c X) (h1 : ∀ a, E a X → ∃ b, E b X ∧ b ≠ c ∧ SRel E i a b)
    (h2 : ∀ a a' b b', SRel E i a b → SRel E i a' b' → (a = a' ↔ b = b'))
    (hQ : ∀ s, E s Q ↔ S s ∧ ∀ q, E q s → E q X) : ∃ f g, Two E Q f g := by
  haveI := h.ne
  have h3 : ∀ a b, E a X → SRel E i a b → E b X ∧ b ≠ c := fun a b ha hb => by
    obtain ⟨b', h3, h4, h5⟩ := h1 a ha
    rw [(h2 a a b b' hb h5).1 rfl]; exact ⟨h3, h4⟩
  have back : ∀ {A A' : M}, E A Q → E A' Q → (∀ b, b ≠ c → ((∃ a, E a A ∧ SRel E i a b) ↔ ∃ a, E a A' ∧ SRel E i a b)) → A = A' := by
    intro A A' hA hA' he
    have k : ∀ {A A' : M}, E A Q → (∀ b, b ≠ c → ((∃ a, E a A ∧ SRel E i a b) → ∃ a, E a A' ∧ SRel E i a b)) →
        ∀ a, E a A → E a A' := fun {A A'} hA he a ha => by
      obtain ⟨b, _, hb, hab⟩ := h1 a (((hQ A).1 hA).2 a ha)
      obtain ⟨a', h4, h5⟩ := he b hb ⟨a, ha, hab⟩
      rw [(h2 _ _ _ _ hab h5).2 rfl]; exact h4
    exact h.ext _ _ ((hQ _).1 hA).1 ((hQ _).1 hA').1 fun a =>
      ⟨k hA (fun b hb => (he b hb).1) a, k hA' (fun b hb => (he b hb).2) a⟩
  obtain ⟨f, hf, hf'⟩ := emb_of h 1 (R := fun A B => ∀ b, E b B ↔ ∃ a, E a A ∧ SRel E i a b) (by st) (A := Q) (B := Q)
    (fun A hA => by
      obtain ⟨B, h4, h5⟩ := cmp h 0 (p := fun b => ∃ a, E a A ∧ SRel E i a b) (by st) X
      exact ⟨B, (hQ B).2 ⟨h4, fun q hq => ((h5 q).1 hq).1⟩, fun b => (h5 b).trans ⟨fun h => h.2,
        fun ⟨a, ha, hb⟩ => ⟨(h3 a b (((hQ A).1 hA).2 a ha) hb).1, a, ha, hb⟩⟩⟩)
    (fun A A' B B' hA hA' hB hB' h4 h5 => ⟨by
      rintro rfl; exact h.ext _ _ ((hQ _).1 hB).1 ((hQ _).1 hB').1 fun b => (h4 b).trans (h5 b).symm, by
      rintro rfl; exact back hA hA' fun b _ => (h4 b).symm.trans (h5 b)⟩)
  obtain ⟨g, hg, hg'⟩ := emb_of h 1 (R := fun A B => ∀ b, E b B ↔ b = c ∨ ∃ a, E a A ∧ SRel E i a b) (by st) (A := Q) (B := Q)
    (fun A hA => by
      obtain ⟨B, h4, h5⟩ := cmp h 0 (p := fun b => b = c ∨ ∃ a, E a A ∧ SRel E i a b) (by st) X
      refine ⟨B, (hQ B).2 ⟨h4, fun q hq => ((h5 q).1 hq).1⟩, fun b => (h5 b).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
      rcases h with rfl | ⟨a, ha, hb⟩
      · exact hc
      · exact (h3 a b (((hQ A).1 hA).2 a ha) hb).1)
    (fun A A' B B' hA hA' hB hB' h4 h5 => ⟨by
      rintro rfl; exact h.ext _ _ ((hQ _).1 hB).1 ((hQ _).1 hB').1 fun b => (h4 b).trans (h5 b).symm, by
      rintro rfl; exact back hA hA' fun b hb => by
        have := (h4 b).symm.trans (h5 b); simpa [hb] using this⟩)
  refine ⟨f, g, hf, hg, fun A A' B h4 h5 => ?_⟩
  obtain ⟨hA, _, h4⟩ := (hf' _ _).1 h4
  obtain ⟨_, _, h5⟩ := (hg' _ _).1 h5
  obtain ⟨a, ha, hac⟩ := (h4 c).1 ((h5 c).2 (.inl rfl))
  exact (h3 a c (((hQ A).1 hA).2 a ha) hac).2 rfl

/-- The pairing function on the power set. -/
theorem pr_ex' {X0 f g X : M} (ht : Two E X0 f g) (hX : ∀ s, E s X ↔ S s ∧ ∀ q, E q s → E q X0) :
    ∃ p q, (∀ a b, E a X → E b X → ∃ c, E c X ∧ PP E p q c a b) ∧
      (∀ c a b a' b', E c X → PP E p q c a b → PP E p q c a' b' → a = a' ∧ b = b') ∧
      ∀ c c' a b, E c X → E c' X → PP E p q c a b → PP E p q c' a b → c = c' := by
  haveI := h.ne
  obtain ⟨hf, hg, hd⟩ := ht
  have key : ∀ r : M, ∃ p, ∀ c a, SRel E p c a ↔ E c X ∧ E a X ∧ ((∀ w, E w c → ∃ v, SRel E f v w ∨ SRel E g v w) ∧
      ∀ v, E v a ↔ ∃ w, E w c ∧ SRel E r v w) := fun r => rel_ex h 1 (by st) X X
  obtain ⟨p, hp⟩ := key f
  obtain ⟨q, hq⟩ := key g
  refine ⟨p, q, fun a b ha hb => ?_, fun c a b a' b' _ h1 h2 => ?_, fun c c' a b hc hc' h1 h2 => ?_⟩
  · obtain ⟨c, h1, h2⟩ := cmp h 0 (p := fun w => (∃ v, E v a ∧ SRel E f v w) ∨ ∃ v, E v b ∧ SRel E g v w) (by st) X0
    have h3 : ∀ w, E w c ↔ (∃ v, E v a ∧ SRel E f v w) ∨ ∃ v, E v b ∧ SRel E g v w := fun w => (h2 w).trans
      ⟨fun h => h.2, fun h => ⟨h.elim (fun ⟨_, _, h⟩ => (hf.ty h).2) fun ⟨_, _, h⟩ => (hg.ty h).2, h⟩⟩
    have hc : E c X := (hX c).2 ⟨h1, fun q hq => ((h2 q).1 hq).1⟩
    have h4 : ∀ w, E w c → ∃ v, SRel E f v w ∨ SRel E g v w := fun w hw =>
      ((h3 w).1 hw).elim (fun ⟨v, _, h⟩ => ⟨v, .inl h⟩) fun ⟨v, _, h⟩ => ⟨v, .inr h⟩
    refine ⟨c, hc, (hp _ _).2 ⟨hc, ha, h4, fun v => ⟨fun hv => ?_, ?_⟩⟩, (hq _ _).2 ⟨hc, hb, h4, fun v => ⟨fun hv => ?_, ?_⟩⟩⟩
    · obtain ⟨w, hw⟩ := hf.ex (((hX a).1 ha).2 v hv)
      exact ⟨w, (h3 w).2 (.inl ⟨v, hv, hw⟩), hw⟩
    · rintro ⟨w, hw, hv⟩
      rcases (h3 w).1 hw with ⟨v', h5, h6⟩ | ⟨v', _, h6⟩
      · rw [(hf.iff hv h6).2 rfl]; exact h5
      · exact absurd h6 (hd _ _ _ hv)
    · obtain ⟨w, hw⟩ := hg.ex (((hX b).1 hb).2 v hv)
      exact ⟨w, (h3 w).2 (.inr ⟨v, hv, hw⟩), hw⟩
    · rintro ⟨w, hw, hv⟩
      rcases (h3 w).1 hw with ⟨v', _, h6⟩ | ⟨v', h5, h6⟩
      · exact absurd hv (hd _ _ _ h6)
      · rw [(hg.iff hv h6).2 rfl]; exact h5
  · obtain ⟨_, a1, _, a2⟩ := (hp _ _).1 h1.1
    obtain ⟨_, a1', _, a2'⟩ := (hp _ _).1 h2.1
    obtain ⟨_, b1, _, b2⟩ := (hq _ _).1 h1.2
    obtain ⟨_, b1', _, b2'⟩ := (hq _ _).1 h2.2
    exact ⟨h.ext _ _ ((hX _).1 a1).1 ((hX _).1 a1').1 fun v => (a2 v).trans (a2' v).symm,
      h.ext _ _ ((hX _).1 b1).1 ((hX _).1 b1').1 fun v => (b2 v).trans (b2' v).symm⟩
  · have k : ∀ {c c'}, PP E p q c a b → PP E p q c' a b → ∀ w, E w c → E w c' := fun h1 h2 w hw => by
      obtain ⟨_, _, a3, a2⟩ := (hp _ _).1 h1.1
      obtain ⟨_, _, _, a2'⟩ := (hp _ _).1 h2.1
      obtain ⟨_, _, _, b2⟩ := (hq _ _).1 h1.2
      obtain ⟨_, _, _, b2'⟩ := (hq _ _).1 h2.2
      obtain ⟨v, hv | hv⟩ := a3 w hw
      · obtain ⟨w', h3, h4⟩ := (a2' v).1 ((a2 v).2 ⟨w, hw, hv⟩)
        rw [(hf.iff hv h4).1 rfl]; exact h3
      · obtain ⟨w', h3, h4⟩ := (b2' v).1 ((b2 v).2 ⟨w, hw, hv⟩)
        rw [(hg.iff hv h4).1 rfl]; exact h3
    exact h.ext _ _ ((hX _).1 hc).1 ((hX _).1 hc').1 fun w => ⟨k h1 h2 w, k h2 h1 w⟩

/-- The data of `Frame.lean` exist. -/
theorem fr_ex {X1 β1 i c : M} (s1 : Sh E S j X1 β1) (i1 : E c X1)
    (i2 : ∀ a, E a X1 → ∃ b, E b X1 ∧ b ≠ c ∧ SRel E i a b)
    (i3 : ∀ a a' b b', SRel E i a b → SRel E i a' b' → (a = a' ↔ b = b')) : Nonempty (Fr E S j) := by
  obtain ⟨X2, _, hX2⟩ := pw_ex h X1
  obtain ⟨X3, _, hX3⟩ := psg_ex h X2
  obtain ⟨X0, sX0, hX0⟩ := psg_ex h X3
  obtain ⟨X, _, hX⟩ := pw_ex h X0
  obtain ⟨_, s2⟩ := s1.pw h hX2
  obtain ⟨_, s3⟩ := s2.sg h hX3
  obtain ⟨_, s4⟩ := s3.sg h hX0
  obtain ⟨β, s5⟩ := s4.pw h hX
  obtain ⟨_, _, t2⟩ := two_pw h i1 i2 i3 hX2
  obtain ⟨_, _, t3⟩ := t2.sg h hX3
  obtain ⟨_, _, t4⟩ := t3.sg h hX0
  obtain ⟨p, q, p1, p2, p3⟩ := pr_ex' h t4 hX
  obtain ⟨e, he, h0⟩ := h.empty
  have je : j e = e := h.ext _ _ ((h.j_set e).2 he) he fun z => ⟨fun hz => by
    obtain ⟨z, rfl⟩ := h.j_surj z; exact absurd ((h.j_mem _ _).1 hz) (h0 z), fun hz => absurd hz (h0 z)⟩
  obtain ⟨m, hm⟩ := sg_ex h e
  obtain ⟨x3, hx3⟩ := sg_ex h e
  obtain ⟨x0, hx0⟩ := sg_ex h x3
  have m0 : E x0 X0 := (hX0 _).2 ⟨x3, (hX3 _).2 ⟨e, (hX2 _).2 ⟨he, fun q hq => absurd hq (h0 q)⟩, hx3⟩, hx0⟩
  exact ⟨{
    h := h, X := X, β := β, p := p, q := q, k0 := e, k1 := X0
    k0X := (hX _).2 ⟨he, fun q hq => absurd hq (h0 q)⟩
    k1X := (hX _).2 ⟨sX0, fun _ h => h⟩
    kne := fun hh => h0 x0 (hh ▸ m0)
    b_ex := s5.ex, b_surj := s5.surj, b_inj := s5.inj
    m := m
    m_j := sg_uniq h (a := e) (by have := (sg_j h).2 hm; rwa [je] at this) hm
    m_X := fun hh => by
      obtain ⟨a, _, ha⟩ := (hX0 e).1 (((hX m).1 hh).2 e ((hm e).2 rfl))
      exact h0 a ((ha a).2 rfl)
    m_v := fun v hv hh => by
      obtain ⟨a, ha, ha'⟩ := (hX0 m).1 (((hX v).1 hv).2 m hh)
      have := sg_inj hm ha'; subst this
      obtain ⟨b, _, hb⟩ := (hX3 _).1 ha
      exact h0 b ((hb b).2 rfl)
    pr_ex := p1, pr_inj := p2, pr_u := p3 }⟩
end

/-- **Main theorem.**  Every model of stratified Boffa set theory without Foundation yields a model of
the acyclic theory of the integer-indexed power hierarchy.  The construction uses the membership and
the automorphism of the given model only. -/
theorem boffa_to_hza (h : IsBoffa E S j) : ∃ (U : Type u) (A : Str U), IsHZA A := by
  obtain ⟨X, β, b1, b2, b3, i, c, i1, i2, i3⟩ := h.shift
  obtain ⟨F⟩ := fr_ex h.core ⟨b1, b2, b3⟩ i1 i2 i3
  exact ⟨_, _, F.isHZA⟩
end IZ.Dir
