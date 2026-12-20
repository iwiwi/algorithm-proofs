module

public import DynamicLIS.SquareFootprint

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {R S T U : Region K} {D E : Store K}

variable [LT K] [DecidableLT K] {s s' s'' : Phase K} {mode : Mode K}

theorem Rep.unletter (hx : Rep W ⟨h,r⟩ (letters (A::xs))) :
    ∃ i w,r=.ptr i ∧ h.read i=(.key A,w) ∧ Rep W ⟨h,w⟩ (letters xs) := by
  obtain ⟨i,v,w,hr,hi,he,ha,ht⟩ := hx.data.fields
  have hc := hx.safe.1
  have hs := hc _ hi
  rw [he] at hs
  rw [ha.key_eq] at he
  exact ⟨i,w,hr,he,⟨hc,hs.2⟩,ht⟩

theorem move_keys (hr : R.safe W) (hs : Rep W S y) (hb : b≤W)
    (hx : Rep W ⟨R.heap,r⟩ (letters xs)) (hy : Rep W ⟨S.heap,w⟩ (letters ys)) :
    ∃ T d,Journey W (.transfer R S last b r w) xs.length (.transfer R T last b (.num 0) d) ∧
      Rep W T y ∧ Rep W ⟨T.heap,d⟩ (letters (xs.reverse++ys)) ∧ T.heap.used=S.heap.used+xs.length := by
  induction xs generalizing r w S ys with
  | nil =>
    have he : r=.num 0 := hx.data.num_eq
    subst r
    exact ⟨S,w,Journey.zero _,hs,hy,rfl⟩
  | cons A xs ih =>
    obtain ⟨i,v,rfl,he,ht⟩ := hx.unletter
    have hnew := hy.prepend A
    have hold := hs.keep (S.heap.keeps (.key A) w) hnew.safe.1
    obtain ⟨T,d,hj,hf,hc,hu⟩ := ih hold ht hnew
    change T.heap.used=S.heap.used+1+xs.length at hu
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    refine ⟨T,d,?_,hf,hc,by omega⟩
    refine Journey.enter rfl ⟨hr,hs.safe,hb,hx.safe.2,hy.safe.2⟩ ?_
    rw [tick,he]
    exact hj

theorem Rep.send (hr : Rep W R (.pair x (packet last b part))) (hs : Rep W S z) (hw : 0<W) :
    ∃ T,Journey W ((Mode.serve S).finish R) (part.length+1)
        (.run (.extend R.fst last) (T.launch backupCode)) ∧
      Rep W T (backupArg z last b part) ∧ T.heap.used=S.heap.used+part.length+3 := by
  have live := hr.split.1
  have pack := hr.split.2
  have flag : R.snd.fst.root.truth=last := pack.split.1.data.truth.trans (Value.truth_bool _)
  obtain ⟨eq,hb⟩ := pack.split.2.split.1.nat
  have cap : R.snd.snd.fst.asNat=b := by rw [Region.asNat,eq];rfl
  have tape' : Rep W ⟨R.fst.heap,R.snd.snd.snd.root⟩ (letters part) := pack.split.2.split.2
  have emp : Rep W ⟨S.heap,.num 0⟩ (letters []) :=
    ⟨⟨hs.safe.1,Sized.nat (Nat.zero_le _)⟩,.num _⟩
  obtain ⟨T,d,hj,ht,hd,hu⟩ := move_keys (last:=last) live.safe hs hb tape' emp
  rw [List.append_nil] at hd
  have hfin := ht.withPacket (last:=last) hw hb hd
  rw [Mode.finish,flag,cap]
  refine ⟨_,?_,hfin,?_⟩
  · exact hj.comp (Journey.one rfl ⟨live.safe,ht.safe,hb,Sized.nat (Nat.zero_le _),hd.safe.2⟩)
  · simp only [Region.withPacket,Region.cons,Heap.push,hu]

end DynamicLIS.Square.Dual
