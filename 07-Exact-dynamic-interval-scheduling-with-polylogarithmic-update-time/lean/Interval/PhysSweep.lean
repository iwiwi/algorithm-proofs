module

public import Interval.PhysMove

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

theorem plan_upper (d n : Nat) (xs : Commands τ) (pos : 0 < n) :
    (gather d n xs).ticks+1 ≤ 2*n := by
  induction d generalizing n xs with
  | zero => simp only [gather]; omega
  | succ d ih =>
    rw [gather]
    split
    · dsimp only; omega
    · have := ih (n/2) xs (by omega)
      have := ih (n-n/2) (gather d (n/2) xs).rest (by omega)
      dsimp only
      omega

theorem copy_clock (u : Table τ) (s : Rope τ) :
    let t := Eval.copying u s
    t.value.heap ≤ t.value.work ∧ t.code.time = t.value.work := by
  obtain ⟨a,b,_⟩ := Eval.copying_ok u s
  simp only [a,b]
  refine ⟨?_,trivial⟩
  unfold copyPage
  split
  · obtain ⟨length,time⟩ := send_count u.mask .bot []
    have := plan_upper (send .bot u.mask []).leaves (send .bot u.mask []).leaves
      (send .bot u.mask []).actions (by omega)
    simp only [compile]
    omega
  · exact Nat.le_refl _

/-- Immutable read space g, fresh allocation space h. -/
def sweeping (g : Heap τ) : Tree τ → Heap τ → Region τ → Base τ → Piece τ
  | .empty,h,u,s =>
    match cargo g u.bag with
    | .one i => .only h ⟨.single i,1⟩
    | _ => .only h ⟨.borrow s,1⟩
  | .node _ x l r,h,u,s =>
    if count g u.bag = 0 then .only h ⟨.borrow s,1⟩
    else
      let a := sweeping g l h (u.left g) (s.left h)
      let b := sweeping g r a.mem (u.right g) (s.right h)
      let y := copying g b.mem (u.view g).table (s.page h)
      let f := parent y.mem x y.value.out a.value.out b.value.out
      ⟨f.mem,⟨f.value,1+a.value.heap+b.value.heap+y.code.time⟩,call (a.code ⋄ b.code ⋄ y.code)⟩

structure Swept (B n : Nat) (t : Tree τ) (h : Heap τ) (p : Piece τ)
    (e : Proc (Sweep τ)) : Prop where
  grow : Grows B h p.mem (5*e.value.cost)
  root : RegionRep p.mem p.value.out e.value.patch
  bound : Board n t e.value.patch
  heap : p.value.heap = e.value.cost
  code : p.code = e.code

variable {B n : Nat} {t : Tree τ} {h g : Heap τ} {a : Base τ} {s : Spine τ}
  {o : Region τ} {old : Book τ}

theorem sweeping_ok (ord : RAM.Ordered g) (ok : Clean B h) (lim : n ≤ B) (le : leaves t ≤ B)
    (source : RegionRep g o old) (data : Board n t old)
    (base : BaseRep h a s) (small : Columns t s) :
    Swept B n t h (sweeping g t h o a) (Eval.sweeping t old s) := by
  induction t generalizing h o old a s with
  | empty =>
    have keys := data.here.slots
    rw [sweeping,Eval.sweeping]
    have rep := source.bag
    generalize o.bag = p at rep ⊢
    generalize old.bag = b at rep keys ⊢
    cases rep with
    | nilO => exact ⟨ok.id _,base.borrow,.reuse small,rfl,rfl⟩
    | localJob i =>
      exact ⟨ok.id _,.single h i,.single (keys i (List.mem_cons_self ..)),rfl,rfl⟩
    | owner e _ _ =>
      simp only [cargo,e]
      exact ⟨ok.id _,base.borrow,.reuse small,rfl,rfl⟩
  | node m x l r il ir =>
    rw [sweeping,Eval.sweeping,count_eq source.bag]
    split
    · exact ⟨ok.id _,base.borrow,.reuse small,rfl,rfl⟩
    rw [leaf_sum] at le
    have d := data.view.table
    have e := small.here.main
    rw [leaf_sum] at d e
    have u := il ok (by omega) source.left data.left base.left small.left
    have v := ir u.grow.clean (by omega) source.right data.right (base.right.lift u.grow) small.right
    have grow := u.grow.add v.grow
    have p := copying_ok ord v.grow.clean le source.view.table d (grow.lift base.page) e
    obtain ⟨f,q⟩ := parent_ok p.grow.clean lim le x p.root p.data
      (u.root.lift (v.grow.add p.grow)) (v.root.lift p.grow) u.bound v.bound
    obtain ⟨cost,time⟩ := copy_clock old.top.table s.top
    exact ⟨((grow.add p.grow).add f).le (by dsimp only; omega),q,u.bound.fork v.bound x p.data m,
      by simp only [p.code,u.heap,v.heap,time],by simp only [u.code,v.code,p.code]⟩

end Phys
end Interval.Live
