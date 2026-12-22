module

public import RangeMode.AgScalars

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

variable {I : Type} {e : Env I} {n : I → Nat} {key val cost : I → Nat → Nat}

structure Each (e : Env I) (n : I → Nat) (key cost : I → Nat → Nat) : Prop where
  get : ∀ {J : Type} {g : Env J} {f : J → I} {x : J → Nat}, Refines e g f →
    Know g x → (∀ i, x i<n (f i)) →
    Eval g (fun j => key (f j) (x j)) (fun j => cost (f j) (x j))

theorem Each.champion (h : Each e n val cost) (he : Room e)
    (hn : Know e n) (hp : ∀ i, 0<n i) :
    Eval e (fun i => Directory.champion (val i) (n i))
      (fun i => n i+total (n i) (cost i)) := by
  apply tournament (key:=fun _ j => j) he hn hp
  intro J g f x hf hx hi
  exact ⟨hx.eval _,h.get hf hx hi⟩

theorem Each.select (h : Each e n key cost) (he : Room e)
    (hn : Know e n) (hp : ∀ i, 0<n i) (hs : Instant e val) :
    Eval e (fun i => key i (Directory.champion (fun j => val i (key i j)) (n i)))
      (fun i => n i+total (n i) (cost i)) := contest he hn hp hs h.get

theorem Instant.select (h : Instant e key) (he : Room e)
    (hn : Know e n) (hp : ∀ i, 0<n i) (hs : Instant e val) :
    Eval e (fun i => key i (Directory.champion (fun j => val i (key i j)) (n i))) n := by
  have h₁ : Each e n key (fun _ _ => 0) := ⟨fun hf hx _ => h.get hf hx⟩
  apply (Each.select h₁ he hn hp hs).mono
  intro i; simp [total_const]

theorem Each.race {w : I → Nat → Work Nat}
    (h : Each e n (fun i j => (w i j).val) (fun i j => (w i j).time))
    (he : Room e) (hn : Know e n) (hp : ∀ i, 0<n i) (hs : Instant e val) :
    Eval e (fun i => (Meet.race (val i) (w i) (n i)).val)
      (fun i => (Meet.race (val i) (w i) (n i)).time) := by
  apply (Each.select h he hn hp hs).mono
  intro i; simp only [Meet.race]; omega

theorem Each.uniform {t : I → Nat} (h : Each e n key (fun i _ => t i))
    (he : Room e) (hn : Know e n) (hp : ∀ i, 0<n i) (hs : Instant e val) :
    Eval e (fun i => key i (Directory.champion (fun j => val i (key i j)) (n i)))
      (fun i => n i*(1+t i)) := by
  apply (Each.select h he hn hp hs).mono
  intro i; simp [total_const,Nat.mul_add]

theorem Each.maximum {t : I → Nat} (h : Each e n val (fun i _ => t i))
    (he : Room e) (hn : Know e n) (hp : ∀ i, 0<n i) :
    Eval e (fun i => Directory.champion (val i) (n i)) (fun i => n i*(1+t i)) := by
  apply (Each.champion h he hn hp).mono
  intro i; simp [total_const,Nat.mul_add]

end RangeMode.AG
