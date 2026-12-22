module

public import RangeMode.AgJumpLayer

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Jump Sweep

def jumpLevel (a : Band.Params) (A : List Nat) (n : Nat) : Tape :=
  match n with
  | 0 => stream a A
  | j+1 => coarse a.t (jumpLevel a A j)

theorem jump_top {a : Band.Params} {A : List Nat}
    (h : Fine.Linked Bulk.standard A.length a) :
    jumpLevel a A 4 a.pages=capacity a A := by
  change stream a A (a.pages*a.t*a.t*a.t*a.t)=_
  rw [a.jumps]
  exact (stream_rows h).flat_start _

theorem jump_size {a : Band.Params} {A : List Nat}
    (_h : Fine.Linked Bulk.standard A.length a) :
    1+(cells a.t+(a.pages+(size (capacity a A)+(size (capacity a A)+
      (size (capacity a A)+size (4*A.length-3*capacity a A))))))=
      Four.words A.length a.pages a.t := by
  have := capacity_le a A
  unfold Four.words size; omega

variable {I : Type} {e : Env I} {a : I → Band.Params}
  {A : I → List Nat} {n q s : I → Nat} {v : I → Tape}

theorem JumpData.group (p : JumpData e a n v) (he : ∀ i, q i*(a i).t=n i) :
    Know e q := (p.known.div p.t).congr (fun i => by
      rw [←he,Nat.mul_div_cancel _ (a i).tp])

theorem JumpData.reduce (p : JumpData e a n v) (he : ∀ i, q i*(a i).t=n i) :
    JumpData e a q (fun i => coarse (a i).t (v i)) := p.sparse (p.group he) he

theorem JumpData.pagesWrite (p : JumpData e a (fun i => (a i).pages) v) (s : I → Nat) :
    Writes e (fun i => (a i).pages) (fun i j => (v i j : Int))
      (fun i => near (a i) 10) s := by
  apply (Writes.nat (t:=fun i => (a i).L+1) p.known
    ⟨fun hf hj hi => p.values.get hf hj (fun i => Nat.lt_succ_of_lt (hi i))⟩).mono
  intro i
  exact Nat.le_trans (near_step _ (Nat.le_trans (a i).pages_le (W_near _ 0))
    (depth_cost _)) (near_mono _ (by decide))

theorem Writes.repeatCell (he : Room e) (h : Know e n) (s : I → Nat) :
    Writes e (fun _ => 1) (fun i _ => (n i : Int)) (fun _ => 1) s :=
  Writes.constant he.one ⟨fun hf _ _ => h.pull hf⟩

theorem Cumulative.capacity (p : Cumulative e a A) :
    Know e (fun i => AG.capacity (a i) (A i)) :=
  p.totals.at (r:=fun i => sums (a i) (A i)) p.d (fun _ => Nat.lt_succ_self _)

theorem Cumulative.jumpWidth (p : Cumulative e a A) :
    Know e (fun i => 4*(A i).length-3*AG.capacity (a i) (A i)) := by
  have hx (i) := link_small (p.link i)
  exact ((p.lit 4 (by decide)).mul p.n (p.broad (by intro i; have := hx i; omega))).sub
    (p.room.three.mul p.capacity (p.broad (by
      intro i; have := hx i; have := capacity_le (a i) (A i); omega)))

def prefixBlock (a : Band.Params) (A : List Nat) :=
  Four.writeRows a.Q a.pages a.t (a.common.P A)

theorem Cumulative.jump (p : Cumulative e a A) (s : I → Nat) :
    Writes e (fun i => Four.words (A i).length (a i).pages (a i).t)
      (fun i => prefixBlock (a i) (A i)) (fun i => near (a i) 10) s := by
  let T := fun i => near (a i) 10
  let k := fun i => (a i).pages
  let j := fun i => k i*(a i).t
  let l := fun i => j i*(a i).t
  let r := fun i => l i*(a i).t
  have hk (i) : 0<k i := Nat.pow_pos (by decide)
  have hj (i) : 0<j i := Nat.mul_pos (hk i) (a i).tp
  have hl (i) : 0<l i := Nat.mul_pos (hj i) (a i).tp
  have hr (i) : 0<r i := Nat.mul_pos (hl i) (a i).tp
  have hd (i) : AG.capacity (a i) (A i)≤4*(a i).N := by
    have := capacity_le (a i) (A i); have := link_small (p.link i); omega
  have hf (i) : 4*(A i).length-3*AG.capacity (a i) (A i)≤4*(a i).N :=
    Nat.le_trans (Nat.sub_le ..) (Nat.mul_le_mul_left _ (Nat.le_of_lt (link_small (p.link i))))
  have h₀ := p.flat
  have h₁ := h₀.reduce (q:=r) (fun i => (a i).jumps)
  have h₂ := h₁.reduce (q:=l) (fun _ => rfl)
  have h₃ := h₂.reduce (q:=j) (fun _ => rfl)
  have h₄ := h₃.reduce (q:=k) (fun _ => rfl)
  have b₄ := h₄.pagesWrite s
  have b₃ := h₃.layer h₄.known (fun _ => rfl) hk p.capacity hd s
  have b₂ := h₂.layer h₃.known (fun _ => rfl) hj p.capacity hd s
  have b₁ := h₁.layer h₂.known (fun _ => rfl) hl p.capacity hd s
  have b₀ := h₀.layer h₁.known (fun i => (a i).jumps) hr p.jumpWidth hf s
  have h := (Writes.repeatCell p.room p.capacity s).mono (u:=T)
    (fun i => Nat.le_trans (Wp _) (W_near _ _))
  have hb := h.join ((p.jumpTable s).join (b₄.join (b₃.join (b₂.join (b₁.join b₀)))))
  apply (hb.resize (fun i => jump_size (p.link i))).congr
  intro i
  have he : coarse (a i).t (coarse (a i).t (coarse (a i).t
      (coarse (a i).t (stream (a i) (A i))))) (a i).pages=AG.capacity (a i) (A i) :=
    jump_top (p.link i)
  unfold prefixBlock Four.writeRows Four.write
  unfold stream at he
  dsimp only; rw [he]; exact fun _ _ => rfl

end RangeMode.AG
