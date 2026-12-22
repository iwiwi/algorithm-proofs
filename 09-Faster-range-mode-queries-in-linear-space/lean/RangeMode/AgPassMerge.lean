module

public import RangeMode.AgMapFilter

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Pass Format)
open Packed Probe

structure Transformer {I : Type} (e : Env I) (a : I → Band.Params) (z : I → Pass) : Prop where
  before : Codec e a (fun i => (z i).p)
  after : Codec e a (fun i => (z i).q)
  base : Know e (fun i => (z i).base)
  replies : Know e (fun i => (z i).replies)

theorem merged_length (z : Pass) {b c : Nat} (hb : b<z.q.size) (hc : c<z.p.size)
    (s A B : Nat) : (z.merged s b c A B).length≤3*z.q.a := by
  simp only [Pass.merged,Sift.lift,Pass.keep,List.length_append,List.length_map,Format.read_len]
  have hh := List.length_filter_le (fun i => decide (lane z.base A i=lane z.base B i))
    (List.range (z.p.len c))
  rw [List.length_range] at hh
  have := Format.len_le hb; have := Format.len_le hc; have := z.room
  omega

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {z : I → Pass} {x y b c s u k : I → Nat}

theorem Transformer.pull (p : Transformer e a z) (hf : Refines e g f) :
    Transformer g (fun i => a (f i)) (fun i => z (f i)) :=
  ⟨p.before.pull hf,p.after.pull hf,p.base.pull hf,p.replies.pull hf⟩

theorem Transformer.lane (p : Transformer e a z) (hx : Know e x) (hk : Know e k)
    (hi : ∀ i, k i<(z i).p.a) :
    Eval e (fun i => Packed.lane (z i).base (x i) (k i)) (fun i => (a i).Z^3) :=
  ((hx.digitQuot p.base hk p.before.room).mod (p.base.eval _)).mono
    (fun i => Nat.le_trans (Nat.le_of_lt (hi i))
      (Nat.le_trans (p.before.tZ i) ((a i).power (by decide))))

theorem Transformer.shift (p : Transformer e a z) (hc : Know e c)
    (hs : Know e s) (hu : ∀ i, s i<2) (hk : Know e k) (hi : ∀ i, k i<(z i).p.a) :
    Eval e (fun i => s i*(z i).p.n+(z i).p.elem (c i) (k i)) (fun i => (a i).Z^3) := by
  have hm i : s i*(z i).p.n≤(z i).p.n := by
    have h := Nat.mul_le_mul_right (z i).p.n (Nat.le_of_lt_succ (hu i))
    rwa [Nat.one_mul] at h
  have hv := hs.mul p.before.n (p.before.nat (fun i => Nat.le_trans (hm i) (p.before.small i)))
  exact (hv.eval _).add (p.before.elem hc hk hi) (p.before.broad (fun i => by
    have := elem_le (z i).p (c i) (k i); have := hm i; have := p.before.small i; omega))

theorem Transformer.kept (p : Transformer e a z) (hc : Know e c)
    (hl : ∀ i, c i<(z i).p.size) (hx : Know e x) (hy : Know e y)
    (hs : Know e s) (hu : ∀ i, s i<2) (u : I → Nat) :
    Produces e (fun i => Sift.lift (s i*(z i).p.n) ((z i).keep (c i) (x i) (y i)))
      (fun i => (a i).Z^5) u := by
  let test i k := decide (Packed.lane (z i).base (x i) k=Packed.lane (z i).base (y i) k)
  let v i k := s i*(z i).p.n+(z i).p.elem (c i) k
  have hp := Produces.masked (S:=test) (v:=v) (s:=u) (t:=fun i => (a i).Z^3)
    (p.before.len hc)
    ⟨fun hf hk hi => Test.eq (p.before.room.pull hf)
      ((p.pull hf).lane (hx.pull hf) hk (fun i => Nat.lt_of_lt_of_le (hi i) (Format.len_le (hl _))))
      ((p.pull hf).lane (hy.pull hf) hk (fun i => Nat.lt_of_lt_of_le (hi i) (Format.len_le (hl _))))⟩
    ⟨fun hf hk hi => (p.pull hf).shift (hc.pull hf) (hs.pull hf) (fun _ => hu _)
      hk (fun i => Nat.lt_of_lt_of_le (hi i) (Format.len_le (hl _)))⟩
  apply (hp.mono (u:=fun i => (a i).Z^5) (fun i => step_by (a i)
    (Nat.le_trans (Format.len_le (hl i)) (p.before.tZ i)) (Nat.le_refl _))).congr
  intro i; rw [Sift.lift,Pass.keep,List.map_map]; rfl

theorem Transformer.merge (p : Transformer e a z) (hb : Know e b)
    (hh : ∀ i, b i<(z i).q.size) (hc : Know e c)
    (hl : ∀ i, c i<(z i).p.size) (hx : Know e x) (hy : Know e y)
    (hs : Know e s) (hu : ∀ i, s i<2) (u : I → Nat) :
    Produces e (fun i => (z i).merged (s i) (b i) (c i) (x i) (y i))
      (fun i => (a i).Z^5) u :=
  ((p.after.read hb hh u).append (p.kept hc hl hx hy hs hu u)).atTime 2 (by intro i; omega)

end RangeMode.AG
