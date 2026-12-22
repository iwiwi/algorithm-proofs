module
public import Reach.FoldCopy

@[expose] public section

/-! Both traversals of a persistent update are real computations. No charged dictionary operation is primitive in the machine. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {T S : I → Tree X} {A : I → Option X} {d : I → Bool} {L : I → List Bool}

theorem Quick.headWith (t : Quick Γ T) (v : Quick Γ A) :
    Quick Γ (fun i => (T i).headWith (A i)) :=
  v.node t.kids.first t.kids.second

theorem Quick.restore {F : I → Bool × Tree X} (t : Quick Γ T) (v : Quick Γ F) :
    Quick Γ (fun i => Tree.restore (T i) (F i)) :=
  v.first.ifTrue (v.second.fields.first.node v.second.kids.first t)
    (v.second.fields.first.node t v.second.kids.second)

theorem Quick.zipDown (t : Quick Γ T) (v : Quick Γ L) :
    Makes Γ (fun i => ((T i).sub (L i),(T i).spine (L i))) (fun i => (L i).length) := by
  let val (i : I) (p : List Bool) := ((T i).sub p,(T i).spine p)
  have k : AccSmall Γ.size L val := by
    obtain ⟨c,r⟩ := t.bound.common t.bound
    refine ⟨c,fun j => ⟨Tree.valid_sub (r j.home).2.1 j.pre,?_⟩⟩
    exact Tree.valid_spine (r j.home).1 (r j.home).2.1 j.pre
  apply quick_scan (val:=val) v k (t.pair (empty _))
  intro J Δ π p x l q e r s
  exact ((r.first.bit s).pair ((s.pair r.first).cons r.second)).congr
    (by intro j; simp [val,Tree.sub_snoc,Tree.spine_snoc])

theorem Quick.changeAt (t : Quick Γ T) (v : Quick Γ L) (u : Quick Γ A) :
    Makes Γ (fun i => (T i).changeAt (A i) (L i)) (fun i => (L i).length) := by
  apply (t.zipDown v).join
  intro J Δ π h w
  have q := w.second.foldCopy (w.first.headWith (h.get u)) Tree.copies_restore
    (fun _ _ _ a b => a.restore b)
  exact (q.congr (fun _ => Tree.unfold_change ..)).relax (by intro j; simp [Tree.spine_length])

theorem Quick.set (t : Quick Γ T) (k : Quick Γ a) (v : Quick Γ A) :
    Quick Γ (fun i => (T i).set (a i) (A i)) :=
  (t.changeAt k.digits v).fast (short_digits k.bound)

def Tree.save (t : Tree X) (z : Nat × X) := t.set z.1 (some z.2)
def table (l : List (Nat × X)) := l.foldl Tree.save .tip

theorem Tree.copies_save : Copies (Tree.save (X:=X)) :=
  fun _ l _ z h k => valid_set (v:=some z.2) l h ⟨l,k.2⟩ _

theorem Quick.save {v : I → Nat × X} (q : Quick Γ T) (k : Quick Γ v) :
    Quick Γ (fun i => (T i).save (v i)) := q.set k.first k.second.some

theorem Quick.table {v : I → List (Nat × X)} (k : Quick Γ v) :
    Makes Γ (fun i => Alg.table (v i)) (fun i => (v i).length) :=
  k.foldCopy (leaf _) Tree.copies_save (fun _ _ _ q u => q.save u)

end Reach.Alg
