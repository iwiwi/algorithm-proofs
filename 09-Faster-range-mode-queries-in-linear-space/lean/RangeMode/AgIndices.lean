module

public import RangeMode.AgStripeRead

@[expose] public section

namespace RangeMode.AG
open Thin Bulk Packet

def indexWords (H : Index) := H.C*packetWords H.L H.k H.s

def indexTime (H : Index) :=
  steps H.C (packetTime H.L H.k H.s (steps H.k H.k))

def stripeTape (w : Nat) (H : Index) (c i : Nat) (X : Matrix) (m : Mem) (j : Nat) :=
  packetTape w H.L (H.t.paths H.k c) H.k H.s (H.stripe X i j)
    (view (view m (i*H.rowWords)) (j*H.unitWords))

def indexTape (w : Nat) (H : Index) (c i : Nat) (X : Matrix) (m : Mem) :=
  grid (packetWords H.L H.k H.s) (stripeTape w H c i X m)

theorem index_pos (H : Index) : 0<indexWords H := Nat.mul_pos H.hc (packet_pos ..)

theorem index_le (H : Index) : indexWords H ≤ indexTime H :=
  Nat.mul_le_mul_left _ (Nat.le_trans (packet_le ..) (Nat.le_succ _))

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {H : I → Index} {q c r j d l : I → Nat} {m : I → Mem} {X : I → Matrix}

/-- Scalars used at one compressed index. The tile and the packet
operator family are fixed for the whole program. -/
structure IndexData (e : Env I) (H : I → Index) (q : I → Nat) : Prop where
  room : Room e
  fixed : ∃ T b, ∀ i, (H i).t=T ∧ (H i).L=b
  K : Know e (fun i => (H i).k)
  S : Know e (fun i => (H i).s)
  C : Know e (fun i => (H i).C)
  width : Know e (fun i => (H i).width)
  stride : Know e (fun i => (H i).L.stride (H i).k (H i).s)
  vol : Know e (fun i => (H i).L.volume (H i).k (H i).s)
  base : Word e (fun i => (H i).L.raw)
  M : Word e (fun i => (H i).t.M)
  raw : Word e (fun i => (H i).L.raw^(H i).k)
  codes : Word e (fun i => 2^(H i).k)
  all : Word e (fun i => indexWords (H i))
  rows : Word e (fun i => q i*(H i).t.R^(H i).k)
  cols : Word e (fun i => (H i).lanes*(H i).t.D^(H i).k)

theorem IndexData.pull (h : IndexData e H q) (hf : Refines e g f) :
    IndexData g (fun j => H (f j)) (fun j => q (f j)) :=
  ⟨h.room.pull hf,by obtain ⟨T,b,h⟩ := h.fixed; exact ⟨T,b,fun i => h (f i)⟩,
   h.K.pull hf,h.S.pull hf,h.C.pull hf,h.width.pull hf,h.stride.pull hf,h.vol.pull hf,
   h.base.pull hf,h.M.pull hf,h.raw.pull hf,h.codes.pull hf,h.all.pull hf,
   h.rows.pull hf,h.cols.pull hf⟩

theorem IndexData.packetWord (h : IndexData e H q) :
    Word e (fun i => packetWords (H i).L (H i).k (H i).s) :=
  h.all.le (fun i => Nat.le_mul_of_pos_left _ (H i).hc)

theorem IndexData.volumeWord (h : IndexData e H q) :
    Word e (fun i => (H i).L.volume (H i).k (H i).s) :=
  h.packetWord.le (fun _ => Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))

theorem IndexData.packet (h : IndexData e H q) (hc : Know e c) :
    ∃ b, (∀ i, (H i).L=b) ∧
      PacketSpec e b (fun i => (H i).t.paths (H i).k (c i))
        (fun i => (H i).k) (fun i => (H i).s) := by
  obtain ⟨T,b,hb⟩ := h.fixed
  have ht : ∀ i, (H i).t=T := fun i => (hb i).1
  have he : ∀ i, (H i).L=b := fun i => (hb i).2
  by_cases hI : Nonempty I
  · obtain ⟨i⟩ := hI
    refine ⟨b,he,⟨(H i).g,by rw [←he i]; exact (H i).split⟩,?_,?_,?_,h.S,?_,?_,?_,?_,h.codes⟩
    · intro j; rw [←he j]; exact Tile.path_labels _ (H j).hr _ _
    · exact fun j => Tile.path_len ..
    · simp only [ht]
      apply path_series T h.K hc h.room
      intro j; rw [←ht j]; exact h.M _
    · exact h.stride.congr (fun j => by rw [he])
    · exact h.vol.congr (fun j => by rw [he])
    · intro j; dsimp only; rw [←he j]; exact h.raw _
    · intro j; dsimp only; rw [←he j]; exact h.volumeWord _
  have ha : ∀ i : I, False := fun i => hI ⟨i⟩
  let b' := T.base 1 Nat.zero_lt_one
  refine ⟨b',fun j => (ha j).elim,⟨b'.p,(Nat.mul_one _).symm⟩,fun j => (ha j).elim,
    fun j => Tile.path_len ..,?_,h.S,h.stride.congr (fun j => (ha j).elim),
    h.vol.congr (fun j => (ha j).elim),fun j => (ha j).elim,fun j => (ha j).elim,h.codes⟩
  simp only [ht]
  exact path_series T h.K hc h.room (fun j => (ha j).elim)

theorem IndexData.packetWidth (h : IndexData e H q) :
    Know e (fun i => packetWords (H i).L (H i).k (H i).s) := by
  have hw := h.codes.le (y:=fun i => (H i).k+1) (fun _ => Nat.lt_two_pow_self)
  have hb := h.packetWord.le (y:=fun i => maskWords (H i).L (H i).k (H i).s)
    (fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  exact (h.K.pow h.codes).mul ((h.K.add h.room.one hw).mul h.vol hb) h.packetWord

theorem IndexData.stored (h : IndexData e H q) (hr : Know e r) (hj : Know e j) (hm : Reader e m) :
    Reader e (fun i => view (view (m i) (r i*(H i).rowWords)) (j i*(H i).unitWords)) := by
  have unit := (h.K.pow h.codes).capProduct h.stride h.room
  exact (hm.move (hr.addr.mul (h.C.addr.mul unit h.room) h.room)).move
    (hj.addr.mul unit h.room)

theorem IndexData.stripe (h : IndexData e H q)
    (hx : Entries e (fun i => q i*(H i).t.R^(H i).k) (fun i => (H i).lanes*(H i).t.D^(H i).k) X)
    (hr : Know e r) (hi : ∀ i, r i<q i) (hj : Know e j) (hb : ∀ i, j i<(H i).C) :
    Values e (fun i => (H i).L.raw^(H i).k)
      (fun i => (H i).stripe (X i) (r i) (j i)) (fun i => steps (H i).k (H i).k) := by
  obtain ⟨T,b,hs⟩ := h.fixed
  have ht : ∀ i, (H i).t=T := fun i => (hs i).1
  have he : ∀ i, (H i).L=b := fun i => (hs i).2
  have eq (i) : (H i).L.raw=radix T b.Z := by
    change radix (H i).t (H i).L.Z=_
    rw [ht,he]
  have hh : Stripe e T b.Z (fun i => (H i).k) r j q (fun i => (H i).C) := by
    refine ⟨h.room,b.Z_pos,?_,?_,?_,h.K,hr,hj,hi,hb⟩
    · intro i; rw [←eq i]; exact h.base _
    · intro i; dsimp only; rw [←ht i]; exact h.rows _
    intro i; dsimp only; rw [←ht i,←he i]; exact h.cols _
  simp only [Index.lanes,Index.width,ht,he] at hx
  simp only [eq]
  simp only [Index.stripe,ht,he]
  exact hh.raw hx

end RangeMode.AG
