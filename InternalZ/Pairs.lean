/-
Kuratowski pairs in structures with Extensionality and Pairing.
-/
import InternalZ.Theory
namespace IZ
universe u
variable {U : Type u}

structure Str.EP (A : Str U) : Prop where
  ext : ∀ x y, A.IsSet x → A.IsSet y → (∀ z, A.mem z x ↔ A.mem z y) → x = y
  pairing : ∀ x y, ∃ s, A.IsSet s ∧ A.UPair s x y
theorem Str.Base.ep {A : Str U} (h : A.Base) : A.EP := ⟨h.ext, h.pairing⟩

variable {A : Str U} (H : A.EP)
include H
theorem sing_ex' (a : U) : ∃ s, A.Sing s a := by
  obtain ⟨s, _, hs⟩ := H.pairing a a
  exact ⟨s, fun z => (hs z).trans or_self_iff⟩
theorem sing_uniq {s t a : U} (h : A.Sing s a) (h' : A.Sing t a) : s = t :=
  H.ext _ _ (.inr ⟨a, (h a).2 rfl⟩) (.inr ⟨a, (h' a).2 rfl⟩) fun z => (h z).trans (h' z).symm
omit H in
theorem sing_inj' {s a b : U} (h : A.Sing s a) (h' : A.Sing s b) : a = b :=
  (h' a).1 ((h a).2 rfl)
theorem opair_ex (a b : U) : ∃ p, A.IsSet p ∧ A.OPair p a b := by
  obtain ⟨s, hs, h1⟩ := H.pairing a a
  obtain ⟨t, ht, h2⟩ := H.pairing a b
  obtain ⟨p, hp, h3⟩ := H.pairing s t
  have h1' : A.Sing s a := fun z => (h1 z).trans or_self_iff
  refine ⟨p, hp, fun z => (h3 z).trans ⟨?_, ?_⟩⟩
  · rintro (rfl | rfl)
    · exact .inl h1'
    · exact .inr h2
  · rintro (h | h)
    · exact .inl (H.ext _ _ (.inr ⟨a, (h a).2 rfl⟩) hs fun w => (h w).trans (h1' w).symm)
    · exact .inr (H.ext _ _ (.inr ⟨a, (h a).2 (.inl rfl)⟩) ht fun w => (h w).trans (h2 w).symm)

theorem opair_inj {p a b c d : U} (h : A.OPair p a b) (h' : A.OPair p c d) : a = c ∧ b = d := by
  obtain ⟨s, _, hs⟩ := H.pairing a a
  have hs : ∀ z, A.mem z s ↔ z = a := fun z => (hs z).trans or_self_iff
  obtain ⟨t, _, ht⟩ := H.pairing a b
  obtain ⟨t', _, ht'⟩ := H.pairing c d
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

omit H in
theorem app_uniq {f : U} (h : A.FunJ f) (E : A.EP) {a y y' : U} (h1 : A.App f a y)
    (h2 : A.App f a y') : y = y' := by
  obtain ⟨p, hp, ho⟩ := h1
  obtain ⟨b, z, hb, ho'⟩ := h.2.1 p hp
  obtain ⟨rfl, _⟩ := opair_inj E ho ho'
  obtain ⟨w, _, hw⟩ := h.2.2 a hb
  exact (hw y ⟨p, hp, ho⟩).trans (hw y' h2).symm

end IZ
