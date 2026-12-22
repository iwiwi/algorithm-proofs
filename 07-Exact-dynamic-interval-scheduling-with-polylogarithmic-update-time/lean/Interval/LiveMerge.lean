module

public import Interval.LiveEdges

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}


/-- If the seam is redundant, remove the first run on the right and
let the last interval of the left tree extend to its far endpoint. -/
def merge (k : Point τ) (l r : Rope τ) : Made τ :=
  let start := front r
  let work := start.2 + 1
  if sameTag l.edge start.1 then
    let y := border false r
    match y.1 with
    | none => ⟨l,work + y.2⟩
    | some z =>
      let t := Rope.after z r
      let s := Rope.join z l t.tree
      ⟨s.tree,work + y.2 + t.steps + s.steps⟩
  else
    let s := Rope.join k l r
    ⟨s.tree,work + s.steps⟩

structure Combined (X : Times τ) (F : Picture) (a b : Nat) (l r : Rope τ)
    (s : Made τ) : Prop where
  page : Page X F a b s.tree
  leaves : runs s.tree ≤ runs l + runs r
  ht : s.tree.height ≤ max l.height r.height + 1
  work : s.steps ≤ 10*(1+l.height+r.height)

variable {X : Times τ} {F G : Picture} {a b : Nat}
  {l r : Rope τ} {k : Point τ}

theorem merge_ok (key : k.Low X) (left : Page X F a (k.val X) l)
    (right : Page X F (k.val X) b r) : Combined X F a b l r (merge k l r) := by
  obtain ⟨safe,eq⟩ := left.valid.edge_ok
  obtain ⟨s,y,time⟩ := front_ok right.valid
  simp only [merge,sameTag_ok safe s,eq,y]
  split
  next same =>
    have cost := border_time right.valid false
    have z := front_run right.valid
    cases e : (border false r).1 <;> rw [e,EndRun] at z
    case none =>
      have h := left.stretch (Nat.le_of_lt right.valid.lt) (fun x ax xb =>
        (z _ ax xb).trans same.symm)
      refine ⟨h,?_,?_,?_⟩ <;> dsimp only <;> omega
    case some v =>
      obtain ⟨lo,kv,vb,m,_⟩ := z
      have z := front_run right.valid
      rw [e,EndRun] at z
      have a' := left.stretch (Nat.le_of_lt kv) (fun x ax xb =>
        (z.2.2.2.2 _ ax xb).trans same.symm)
      have b' := right.right lo kv vb
      have res := a'.join b' lo (right.tight _ m)
      have u := after_ok lo right.valid kv vb
      have := u.short
      have := u.cost
      have j := join_ok lo a'.valid b'.valid
      have := j.cost
      have := j.upper
      refine ⟨res,?_,?_,?_⟩
      · dsimp only
        rw [join_runs]
        have := trim_size v r
        have := runs_pos (Rope.before v r).tree
        omega
      · dsimp only; omega
      · dsimp only; omega
  next diff =>
    have s := join_ok key left.valid right.valid
    have := s.upper
    have := s.cost
    refine ⟨left.join right key diff, Nat.le_of_eq (join_runs _ _ _), s.upper, ?_⟩
    dsimp only; omega

theorem merge_blend (key : k.Low X) (left : Page X F a (k.val X) l)
    (right : Page X G (k.val X) b r) :
    Combined X (blend (k.val X) F G) a b l r (merge k l r) :=
  merge_ok key (left.congr fun _ _ le => by rw [blend,ite_eq_left le])
    (right.congr fun _ le _ => by rw [blend,ite_eq_right (Nat.not_lt.mpr le)])

end Interval.Live
