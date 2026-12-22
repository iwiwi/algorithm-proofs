module

public import RangeMode.AgRimWrite

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Band (Strip)
open Probe

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {A : I → List Nat} {c : I → Tint.Card}
  {S : I → Deep.Mask} {x k : I → Nat}

structure CardData (e : Env I) (a : I → Band.Params) (c : I → Tint.Card) : Prop
    extends Scalars e a where
  bounded : ∀ i k, (c i).val k≤(a i).N
  value : Instant e (fun i => (c i).val)
  marks : Scans e a (fun i => (a i).bins.span) (fun i => (c i).choose) 3

theorem CardData.pull (h : CardData e a c) (hf : Refines e g f) :
    CardData g (fun i => a (f i)) (fun i => c (f i)) :=
  ⟨h.toScalars.pull hf,fun _ => h.bounded _,h.value.pull hf,h.marks.pull hf⟩

theorem Scoring.cardBound (h : Scoring e a A) (i : I) (left : Bool) (x k : Nat) :
    Band.Strip.encode left ((a i).common.P (A i)) x (a i).common k≤(a i).N := by
  unfold Band.Strip.encode
  split
  · split
    · exact Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)
    exact h.quotBound _ _ _
  exact Nat.zero_le _

theorem Scoring.encode (h : Scoring e a A) (left : Bool) (hx : Know e x)
    (hi : ∀ i, x i<(a i).G) (hk : Know e k) :
    Know e (fun i => Band.Strip.encode left ((a i).common.P (A i)) (x i) (a i).common (k i)) := by
  have hu := h.quot hx hi hk
  cases left
  · exact hk.ltIf h.kD hu (Know.zero _)
  exact hk.ltIf h.kD ((h.N.sub h.room.one).sub hu) (Know.zero _)

theorem Scoring.card (h : Scoring e a A) (left : Bool) (hx : Know e x)
    (hi : ∀ i, x i<(a i).G) (hm : Scans e a (fun i => (a i).bins.span) S 3) :
    CardData e a (fun i => ⟨S i,Band.Strip.encode left ((a i).common.P (A i))
      (x i) (a i).common⟩) :=
  ⟨h.toScalars,fun _ _ => h.cardBound _ _ _ _,
    ⟨fun hf hk => (h.pull hf).encode left (hx.pull hf) (fun _ => hi _) hk⟩,hm⟩

theorem Survey.choose (h : Survey e a A) (r : Bool) (hx : Know e x)
    (hi : ∀ i, x i<(a i).G) (hm : Scans e a (fun i => (a i).bins.span) S 3) :
    Scans e a (fun i => (a i).bins.span)
      (fun i => Band.Strip.choose (a i).common ((a i).common.P (A i)) r (x i) (S i)) 3 := by
  cases r
  · exact ⟨fun hf hk hl => (hm.test hf hk hl).congr (fun _ => by simp [Band.Strip.choose])⟩
  constructor
  intro J g f k hf hk hl
  have ht := (h.pull hf).free (hx.pull hf) (fun _ => hi _) hk
  exact (hm.test hf hk hl).and (ht.mono
    (fun _ => Nat.le_trans (oneZ _) ((a _).power (by decide))))

end RangeMode.AG
