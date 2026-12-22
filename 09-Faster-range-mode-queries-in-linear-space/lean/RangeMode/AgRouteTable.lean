module

public import RangeMode.AgStripLink

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

def routeImage (_a : Band.Params) (u : Tint.Family) := pack 4 (fun i => (u.route i).words)

theorem issue_N (a : Band.Params) : issueCount a≤a.N^2 := by
  rw [issue_pair,Nat.pow_two]; exact Nat.mul_le_mul (Nat.le_trans a.g_le a.QN) a.QN

theorem route_time (a : Band.Params) : issueCount a*edgeWork a 9≤surveyWork a := by
  rw [issue_pair,edgeWork]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a.small))
  rw [Nat.mul_assoc a.B,←Nat.pow_add,←Nat.mul_assoc]
  exact stage_mono _ (by decide)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {A : I → List Nat} {u : I → Tint.Family}
  {x y j k d s : I → Nat} {hi : ∀ i, j i<(a i).u}

theorem Scalars.issues (h : Scalars e a) :
    Know e (fun i => issueCount (a i)) :=
  h.commonQ.mul h.G (h.square (fun _ => issue_N _))

structure Routes (e : Env I) (a : I → Band.Params) (u : I → Tint.Family) : Prop where
  table : Cached e (fun i => issueCount (a i)*4) (fun i => routeImage (a i) (u i))

theorem Routes.pull (h : Routes e a u) (hf : Refines e g f) :
    Routes g (fun i => a (f i)) (fun i => u (f i)) := ⟨h.table.pull hf⟩

theorem Routes.field (h : Routes e a u) (p : Scalars e a)
    (hk : Know e k) (hu : ∀ i, k i<issueCount (a i)) (v : Nat) (hv : v<4) :
    Know e (fun i => (((u i).route (k i)).words v).toNat) := by
  have ht := h.table.atAddress
    (hk.addr.pair (Addr.literal p.room v) (Addr.literal p.room 4) p.room)
    (fun i => Digits.pair_lt (hu i) hv)
  apply ht.pos.congr
  intro i
  rw [routeImage,pack,Digits.pair_fst hv,Digits.pair_snd hv]

structure FamilyPlan (e : Env I) (a : I → Band.Params) (j : I → Nat)
    (u : I → Tint.Family) : Prop extends Scalars e a where
  position : Know e j
  valid : ∀ i, j i<(a i).u
  safe : ∀ {J : Type} {g : Env J} {f : J → I} {k : J → Nat}, Refines e g f → Know g k →
    (∀ i, k i<issueCount (a (f i))) →
    ∀ i, LinkSafe (a (f i)) (j (f i)) ((u (f i)).route (k i))
  get : ∀ {J : Type} {g : Env J} {f : J → I} {k : J → Nat}, Refines e g f → Know g k →
    (∀ i, k i<patternCount (a (f i))*(a (f i)).G) →
    CardData g (fun i => a (f i)) (fun i => (u (f i)).left (k i)) ∧
    CardData g (fun i => a (f i)) (fun i => (u (f i)).right (k i))
  filter : ∀ {J : Type} {g : Env J} {f : J → I} {k : J → Nat}, Refines e g f → Know g k →
    (∀ i, k i<(a (f i)).cuts (j (f i))*2) →
    CardData g (fun i => a (f i)) (fun i => (u (f i)).third (k i))

theorem FamilyPlan.pull (h : FamilyPlan e a j u) (hf : Refines e g f) :
    FamilyPlan g (fun i => a (f i)) (fun i => j (f i)) (fun i => u (f i)) :=
  ⟨h.toScalars.pull hf,h.position.pull hf,fun _ => h.valid _,fun hg => h.safe (hf.trans hg),
    fun hg => h.get (hf.trans hg),fun hg => h.filter (hf.trans hg)⟩

theorem StripPlan.routeImage (h : StripPlan e a A j hi) (left : Bool) (hd : Know e d) :
    Writes e (fun i => issueCount (a i)*4)
      (fun i => AG.routeImage (a i)
        (((a i).strip (j i) (hi i)).family ((a i).common.P (A i)) left (d i)))
      (fun i => surveyWork (a i)) s := by
  apply Writes.mono _ (fun i => route_time (a i))
  refine Writes.times (m:=fun _ => 4) (w:=fun i k =>
    (((a i).strip (j i) (hi i)).route ((a i).common.P (A i)) left (d i) k).words)
    h.issues (fun _ => edge_pos ..) ?_
  intro J g f k hf hk hu
  exact ((h.pull hf).route left (hd.pull hf) hk hu).write (h.room.pull hf) _

end RangeMode.AG
