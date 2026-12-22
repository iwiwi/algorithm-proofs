module

public import RangeMode.AgReplyBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Deep Probe Thin Digits

def centers (a : Band.Params) (A : List Nat) :=
  pack a.G (fun x y => a.core.b.center (a.common.P A) x y)

def pairCount (a : Band.Params) := a.G*a.G

def graphTime (a : Band.Params) := pairCount a*a.d

theorem pairW (a : Band.Params) : pairCount a≤a.W :=
  Nat.le_trans (Nat.mul_le_mul_left _ a.g_le) a.gq

theorem graph_pos (a : Band.Params) : 0<graphTime a := Nat.mul_pos (Nat.mul_pos a.gp a.gp) a.dp

theorem frameD (a : Band.Params) : a.core.b.p.D=a.d := a.dim

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {x y k m n t : I → Nat} {v : I → Tape}

theorem Access.argmax (p : Access e n v t) (he : Room e) (hn : Know e n) (hp : ∀ i, 0<n i) :
    Eval e (fun i => Directory.champion (v i) (n i)) (fun i => steps (n i) (t i)) :=
  (Each.maximum p he hn hp).mono (fun _ => Nat.le_of_eq (by rw [steps,Nat.add_comm 1]))

theorem Access.best (p : Access e n v (fun _ => 0)) (he : Room e)
    (hn : Know e n) (hp : ∀ i, 0<n i) :
    Eval e (fun i => v i (Directory.champion (v i) (n i))) n := by
  have ha := (p.argmax he hn hp).mono (s:=n) (fun _ => Nat.le_of_eq (Nat.mul_one _))
  apply ha.letVal
  intro g hf hx
  exact (p.get hf hx (fun i => (Directory.champion_spec (hp i) _).1)).mono
    (fun _ => Nat.zero_le _)

theorem Scoring.quot (p : Scoring e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hk : Know e k) :
    Know e (fun i => (a i).core.b.quotient ((a i).common.P (A i)) (x i) (k i)) :=
  (p.counts hk (p.startCut hx (fun i => Nat.le_of_lt (hi i)))).div p.M

theorem Scoring.coarse (p : Scoring e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) (hk : Know e k) :
    Know e (fun i => (a i).core.b.coarse ((a i).common.P (A i)) (x i) (y i) (k i)) :=
  ((p.active hx hi hk).and (p.active hy hj hk)).choose
    ((p.quot hy hj hk).sub (p.quot hx hi hk)) (Know.zero _)

theorem Scoring.center (p : Scoring e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Eval e (fun i => (a i).core.b.center ((a i).common.P (A i)) (x i) (y i))
      (fun i => (a i).d) := by
  have hc : Access e (fun i => (a i).core.b.p.D)
      (fun i => (a i).core.b.coarse ((a i).common.P (A i)) (x i) (y i)) (fun _ => 0) :=
    ⟨fun hf hk _ => (p.pull hf).coarse (hx.pull hf) (fun _ => hi _)
      (hy.pull hf) (fun _ => hj _) hk⟩
  exact (hc.best p.room p.keyCount (fun i => (a i).core.dp)).mono
    (fun i => Nat.le_of_eq (frameD (a i)))

theorem Scoring.centers (p : Scoring e a A) :
    Writes e (fun i => pairCount (a i)) (fun i => AG.centers (a i) (A i))
      (fun i => graphTime (a i)) (fun _ => 0) := by
  apply Prints.grid (m:=fun i => (a i).G)
    (w:=fun i x y => ((a i).core.b.center ((a i).common.P (A i)) x y : Int))
    (t:=fun i => (a i).d) p.G (fun _ => Band.Params.gp _) (fun _ => Band.Params.dp _)
  intro J g f x hf hx hi
  apply Prints.nat (p.G.pull hf) (fun _ => Band.Params.dp _)
  exact ⟨fun hh hy hj => (p.pull (hf.trans hh)).center (hx.pull hh) (fun _ => hi _) hy hj⟩

end RangeMode.AG
