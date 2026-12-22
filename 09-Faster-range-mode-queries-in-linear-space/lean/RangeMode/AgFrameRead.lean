module

public import RangeMode.AgFrames

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I : Type} {e : Env I} {d j k n : I → Nat} {v : I → Rows}

def Placed (e : Env I) (d n : I → Nat) (v : I → Rows) (j : I → Nat) :=
  Stored e d (fun i => frame (n i) (v i) (j i))

theorem Placed.pull {J : Type} {g : Env J} {f : J → I} (h : Placed e d n v j)
    (hf : Refines e g f) :
    Placed g (fun p => d (f p)) (fun p => n (f p)) (fun p => v (f p)) (fun p => j (f p)) :=
  Stored.pull h hf

theorem Placed.bound (h : Placed e d n v j) (hj : ∀ i, j i ≤ n i) (i : I) :
    d i+1+place (n i) (v i) (j i) ≤ e.seen i := by
  have ht := Buffer.fit h i
  rw [frame_length (hj i)] at ht
  omega

theorem Placed.size (h : Placed e d n v j) (hj : ∀ i, j i ≤ n i) :
    Know e (fun i => place (n i) (v i) (j i)) :=
  (Stored.length h).congr (fun i => frame_length (hj i))

theorem Placed.row (h : Placed e d n v j) (hj : ∀ i, j i ≤ n i)
    (hx : Know e k) (hk : ∀ i, k i<j i) :
    ∃ x, Stored e x (fun i => v i (k i)) := by
  let a := fun i => place (n i) (v i) (k i)
  have ha : Know e a := (Stored.cell h hx (fun i => by
    rw [frame_length (hj i)]
    have := hk i; have := hj i
    unfold place; omega)).congr (fun i => frame_pointer (hk i))
  have hf : ∀ i, d i+1+a i+((v i (k i)).length+1) ≤ e.seen i := by
    intro i
    have hp := place_le (n i) (v i) (hk i)
    rw [place_succ] at hp
    have := h.bound hj i
    dsimp [a]; omega
  have he := Buffer.room h
  have hb := (Buffer.base h).add he.one (he.atWord (fun i => by have := hf i; omega))
  have hc := hb.add ha (he.atWord (fun i => by have := hf i; omega))
  refine ⟨_,he,hc,hf,?_⟩
  intro i r hr
  change r<(v i (k i)).length+1 at hr
  have hm : a i+r+1 < (frame (n i) (v i) (j i)).length+1 := by
    rw [frame_length (hj i)]
    have hp := place_le (n i) (v i) (hk i)
    rw [place_succ] at hp
    dsimp [a]; omega
  rw [show d i+1+a i+r=d i+(a i+r+1) by omega,Buffer.content h i _ hm]
  exact frame_read (hk i) (hj i) hr

structure Shelf (e : Env I) (n : I → Nat) (v : I → Rows) : Prop where
  row : ∀ {J : Type} {g : Env J} {f : J → I} {k : J → Nat},
    Refines e g f → Know g k → (∀ i, k i<n (f i)) → RandomList g (fun i => v (f i) (k i))

theorem Shelf.pull {J : Type} {g : Env J} {f : J → I} (h : Shelf e n v) (hf : Refines e g f) :
    Shelf g (fun p => n (f p)) (fun p => v (f p)) :=
  ⟨fun hg => h.row (hf.trans hg)⟩

theorem Stored.shelf (h : Stored e d (fun i => bundle (n i) (v i))) : Shelf e n v := by
  refine ⟨?_⟩
  intro J g f k hf hk hi
  obtain ⟨_,hr⟩ := Placed.row (n:=fun p => n (f p)) (v:=fun p => v (f p))
    (j:=fun p => n (f p)) (h.pull hf) (fun _ => Nat.le_refl _) hk hi
  exact hr.random

end RangeMode.AG
