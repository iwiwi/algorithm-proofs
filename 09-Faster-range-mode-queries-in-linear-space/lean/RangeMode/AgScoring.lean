module

public import RangeMode.AgDirectoryBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Sweep Ladder

def savedIndex (a : Band.Params) (A : List Nat) :=
  Fine.read (Fine.saveArray (indexSize a A.length) (indexData a A))

theorem index_count {a : Band.Params} {A : List Nat} (h : Fine.Linked Bulk.standard A.length a) :
    Four.get a.d a.Q a.pages a.t (view (savedIndex a A) a.d)=a.common.P A := by
  have hh : Agrees (indexSize a A.length) (savedIndex a A) (indexData a A) := Fine.reads _ _
  have hm := right_part hh
  rw [a.eq_d] at hm
  exact Four.get_eq (stream_rows h) a.jumps (capacity_le a A) hm

theorem index_key (a : Band.Params) (A : List Nat) :
    a.common.p.keyRead (savedIndex a A)=a.common.p.key A :=
  Base.key_read (left_part (Fine.reads _ _))

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {A : I → List Nat} {a : I → Band.Params} {k x y s : I → Nat}

structure Scoring (e : Env I) (a : I → Band.Params) (A : I → List Nat) : Prop
    extends Dataset e a A where
  index : Cached e (fun i => indexSize (a i) (A i).length) (fun i => indexData (a i) (A i))

theorem Scoring.pull (p : Scoring e a A) (hf : Refines e g f) :
    Scoring g (fun i => a (f i)) (fun i => A (f i)) :=
  ⟨p.toDataset.pull hf,p.index.pull hf⟩

theorem Scoring.palette (p : Scoring e a A) (hk : Know e k) :
    Know e (fun i => (a i).common.p.key (A i) (k i)) := by
  have hd := p.d.congr (fun i => (a i).eq_d.symm)
  apply (hk.ltIf hd (p.index.reader.nat hk) (Know.zero _)).congr
  intro i
  rw [←index_key]; rfl

theorem Scoring.counts (p : Scoring e a A) (hk : Know e k) (hx : Know e x) :
    Know e (fun i => (a i).common.P (A i) (k i) (x i)) := by
  have hz : Word e (fun i => 2^(a i).t) := p.word (fun _ => z_small _)
  have hw := p.square (x:=fun i => (a i).d*(a i).Q) (fun i => by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (Nat.le_trans (a i).dq (a i).QN) (a i).QN)
  apply ((p.index.reader.view p.d).prefixGet p.room p.pages p.t p.d p.Q hk hx hz hw
    (fun i => (a i).jumps)).congr
  exact fun i => congrFun (congrFun (index_count (p.link i)) (k i)) (x i)

theorem Scoring.score (p : Scoring e a A) (hx : Know e x) (hy : Know e y) :
    Instant e (fun i => RangeMode.score ((a i).common.P (A i)) (x i) (y i)) :=
  ⟨fun hf hk => ((p.pull hf).counts hk (hy.pull hf)).sub ((p.pull hf).counts hk (hx.pull hf))⟩

theorem Cached.copy {v : I → Mem} (p : Cached e k v) (he : Room e) (s : I → Nat) :
    Writes e k v k s :=
  (Writes.batch (v:=v) (s:=s) (t:=fun _ => 0) p.length
    (fun hf hj hi => ((p.pull hf).cell hj hi).signed (he.pull hf) _)).mono
      (fun _ => Nat.le_of_eq (Nat.mul_one _))

end RangeMode.AG
