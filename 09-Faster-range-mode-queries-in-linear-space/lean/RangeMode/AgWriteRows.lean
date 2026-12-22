module

public import RangeMode.AgWriteEach

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Ladder
variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {l h d x y z n m s t u : I → Nat} {v : I → Nat → Mem} {w τ : I → Tape}

theorem partial_total {m n : Nat} (h : m≤n) (f : Tape) : total m f≤total n f := by
  induction n with
  | zero => have : m=0 := by omega
            rw [this]
            exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with hx|hx
    · rw [total]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)
    rw [hx]; exact Nat.le_refl _

theorem Zone.on (p : Zone e l h d z) (f : J → I) :
    Zone (e.on f) (fun i => l (f i)) (fun i => h (f i)) (fun i => d (f i))
      (fun i => z (f i)) :=
  ⟨p.room.pull (e.on_refines _),p.header.pull ((e.showing l).on_refines f),
    p.dest.pull ((e.showing l).on_refines f),fun _ => p.low _,fun _ => p.frozen _,
    fun _ => p.before _,fun _ => p.fit _,fun _ => p.blank _⟩

theorem Zone.safe {m : I → Tape} (p : Zone e l h d z)
    (hl : ∀ i, EqTo (l i) (m i) (e.m i))
    (hd : ∀ i j, j<z i → m i (d i+j)=e.m i (d i+j)) :
    Zone (e.replace m) l h d z :=
  ⟨p.room.replace _,p.header.pull (e.hold hl),p.dest.pull (e.hold hl),
    p.low,p.frozen,p.before,p.fit,fun i j hj => (hd i j hj).trans (p.blank i j hj)⟩

theorem Zone.start (p : Zone e l h d z) :
    Act e (fun i => put (e.m i) (h i) 0) (fun _ => 0) :=
  Act.write p.room (p.header.pull p.fixed) (Know.zero _) p.low p.limit

theorem Zone.started (p : Zone e l h d z) :
    Zone (e.replace (fun i => put (e.m i) (h i) 0)) l h d z :=
  p.safe (fun i => EqTo.after (p.frozen i) _ _)
    (fun i _ _ => ite_eq_right (by have := p.before i; omega))

def Pieces (e : Env I) (n : I → Nat) (w : I → Tape) (v : I → Nat → Mem)
    (τ : I → Tape) (s : I → Nat) :=
  ∀ ⦃J : Type⦄ ⦃g : Env J⦄ ⦃f : J → I⦄ ⦃j : J → Nat⦄,
    Refines e g f → Know g j → (∀ i, j i<n (f i)) →
    Writes g (fun i => w (f i) (j i)) (fun i => v (f i) (j i))
      (fun i => τ (f i) (j i)) (fun i => s (f i))

theorem Pieces.pull (p : Pieces e n w v τ s) (hf : Refines e g f) :
    Pieces g (fun i => n (f i)) (fun i => w (f i)) (fun i => v (f i))
      (fun i => τ (f i)) (fun i => s (f i)) :=
  fun _ _ _ _ hg => p (hf.trans hg)

theorem Zone.rows (p : Zone e l h d (fun i => 2*total (n i) (w i)+s i))
    (hn : Know (e.showing l) n) (hw : Pieces (e.showing l) n w v τ s) :
    Act e (output e h d (fun i => total (n i) (w i))
      (fun i => concat (w i) (v i) (n i))) (fun i => n i+total (n i) (τ i)) := by
  let r := fun i j => outcome (e.m i) (h i) (d i) (total j (w i)) (concat (w i) (v i) j)
  have hb : Act (e.replace (fun i => put (e.m i) (h i) 0)) (fun i => r i (n i))
      (fun i => n i+total (n i) (τ i)) := by
    apply Act.times (v:=r) (τ:=τ) p.started.room
      (hn.pull (e.keep p.visible p.room.mem (fun i => EqTo.after (p.frozen i) _ _)))
    · intro i; simp only [r,outcome,total,Nat.mul_zero,paint_zero,Env.replace]
      exact EqTo.refl _ _
    let k := Iter.i (n:=n)
    let a := (e.on k).next Iter.j
    let b := a.showing (fun i => l (k i))
    have hf : Refines (e.showing l) b k :=
      ((e.showing l).on_refines k).trans (Env.next_refines _ Iter.j)
    have hj : Know b Iter.j := Know.bound ((e.showing l).on k) _
    have h1 := hw hf hj Iter.lt
    let m := fun i : Iter n => total i.j (w i.i)
    have hz := (p.on k).next Iter.j
    have hu : Zone a (l ∘ k) (h ∘ k) (d ∘ k)
        (fun i => 2*(m i+w i.i i.j)+s i.i) := by
      apply hz.shrink
      intro i
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (partial_total i.lt _)) _
    exact hu.extend (fun i => concat (w i.i) (v i.i) i.j) h1
  exact (p.start.mono (fun i => Nat.zero_le _)).thenDo hb

theorem Pieces.concat (p : Pieces e n w v τ s) (hn : Know e n) :
    Writes e (fun i => total (n i) (w i)) (fun i => Ladder.concat (w i) (v i) (n i))
      (fun i => n i+total (n i) (τ i)) s := by
  intro J g f l h d hf hz
  exact hz.rows (hn.pull hf) (p.pull hf)

theorem repeat_rows (n m : Nat) (v : Nat → Mem) :
    Agrees (n*m) (Ladder.concat (fun _ => m) v n) (Thin.pack m v) := by
  intro j hj
  have hm : 0<m := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
  have he := (Nat.div_lt_iff_lt_mul hm).mpr hj
  have ht := Nat.mod_lt j hm
  have ha := concat_ok (w:=fun _ => m) (f:=v) (fun _ _ => rfl) he (j%m) ht
  rw [view,total_const,Nat.div_add_mod'] at ha
  exact ha

theorem Writes.pack (hn : Know e n)
    (row : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Writes g (fun i => m (f i)) (fun i => v (f i) (j i)) (fun i => τ (f i) (j i))
        (fun i => s (f i))) :
    Writes e (fun i => n i*m i) (fun i => Thin.pack (m i) (v i))
      (fun i => n i+total (n i) (τ i)) s := by
  have h : Pieces e n (fun i _ => m i) v τ s := fun _ _ _ _ => row
  exact ((h.concat hn).resize (fun _ => total_const ..)).congr (fun _ => repeat_rows _ _ _)

theorem Writes.grid (hn : Know e n)
    (row : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Writes g (fun i => m (f i)) (fun i => v (f i) (j i)) (fun i => t (f i))
        (fun i => s (f i))) :
    Writes e (fun i => n i*m i) (fun i => Thin.pack (m i) (v i))
      (fun i => steps (n i) (t i)) s := by
  apply (Writes.pack (τ:=fun i _ => t i) hn row).mono
  intro i; rw [total_const,steps,Nat.mul_succ]; omega

end RangeMode.AG
