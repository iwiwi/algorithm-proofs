module

public import Convolution.Reserve.Intervals
public import Convolution.Flow.Layers

@[expose] public section
set_option autoImplicit false

/-! Compile restricted table scans and all the work of a single job. -/

namespace MSSC

def TablesIn.pull {A I J : Type} [Model A] {n : I → Nat} {x : I → A} {q : I → Query}
    (h : TablesIn n x q) (g : J → I) :
    TablesIn (fun i => n (g i)) (fun i => x (g i)) (fun i => q (g i)) :=
  ⟨h.N.pull g,h.b.pull g,h.X.pull g,h.Y.pull g,h.Z.pull g⟩

def Fast.branchAct {I A B : Type} [Model A] [Model B]
    {n v b : I → Nat} {x : I → A} {y : I → B} {p : I → Bool} (hp : Fast n x p)
    (ht : Act (fun i : {i // p i = true} => n i) (fun i => v i)
      (fun i => x i) (fun i => y i) (fun i => b i))
    (hf : Act (fun i : {i // p i = false} => n i) (fun i => v i)
      (fun i => x i) (fun i => y i) (fun i => b i)) :
    Act n v x y b := hp.withEnv.beforeAct (.test ht hf)

def ScheduledList.map {I A B C : Type} [Model A] [Model B] [Model C]
    {n v b : I → Nat} {x : I → A} {xs : I → List B} {f : I → B → C}
    (h : ScheduledList n v x xs b)
    (hf : Fast (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val)) :
    ScheduledList n v x (fun i => (xs i).map (f i)) b := by
  refine ⟨h.code.collect (f := f) (w := fun _ _ => 1) (hf.act _ _) ?_,
    by simp only [List.length_map];exact h.count⟩
  simp only [mass_const]
  exact h.count.factor (.const _)

namespace Reserve
variable {A B I : Type} [Model A] [Model B] {n b d : I → Nat} {x : I → A} {q : I → Query}
    {t : I → SplitPlan} {v s : I → Mask} {w : I → Job} {f : I → Table} {l : I → List B}

def gate {u : I → Nat} {P : I → Prop} [DecidablePred P] (hp : Fast n x (fun i => decide (P i)))
    (h : ScheduledList (fun i : Subtype P => n i) (fun i => u i) (fun i => x i) (fun i => l i) (fun i => b i)) :
    ScheduledList n u x (fun i => if P i then l i else []) b := by
  constructor
  · apply hp.branchAct
    · let g := fun i : {i // decide (P i)=true} => (⟨i.val,of_decide_eq_true i.property⟩ : Subtype P)
      exact (h.code.pull g).change fun i => (ite_eq_left (g i).property).symm
    · exact ((Fast.nil _ B).act _ _).change fun i => (ite_eq_right (of_decide_eq_false i.property)).symm
  · obtain ⟨k,hk⟩ := h.count
    refine ⟨k,fun i => ?_⟩
    dsimp only
    split
    · rename_i he; exact hk ⟨i,he⟩
    · exact Nat.zero_le _

def keyWork (hw : Known n x w) (hs : Known n x s) :
    Known n x (fun i => key (w i) (s i)) :=
  hw.snd.fst.pack (hw.fst.extractBits hs true)

def fixedWork (hw : Known n x w) : Known n x (fun i => fixed (w i)) :=
  hw.snd.snd.fst.cup hw.snd.snd.snd

def keysWork (hd : Param n x d) (hw : Known n x w) (hv : Known n x v) :
    let y i := keys (d i) (w i) (v i)
    Certified (Batch n x y (fun i => 2^d i)) (ShortRows n y) := by
  let l i := cube (d i)
  have hs := ShortRows.cube hd.poly
  have he := ((hw.fst.member l).extractBits (hs.arg x) false).eq (hv.member l)
  exact ⟨(hd.fast.cube hd.poly).filter (f := fun i s => decide (base (w i) s = v i)) he,
    hs.filter _⟩

def liftWork (hd : Param n x d) (hw : Known n x w) (hv : Known n x v)
    (hf : Loaded n x f) :
    let y i := lift (d i) (w i) (v i) (f i)
    Certified (Work n x y (fun i => 2^d i)) (ShortTable n y) := by
  let l i := keys (d i) (w i) (v i)
  obtain ⟨g,hs⟩ := keysWork hd hw hv
  have h := (keyWork (hw.member l) (hs.arg x)).pair ((hf.member l).read (hs.arg x))
  exact (g.map (f := fun i s => (key (w i) s,f i s)) h.fast).scatterPair
    (.image h.small) hd.pow2.small

def readWork (h : TablesIn n x q) (hq : ∀ i, (q i).bounded)
    (ht : Configured n x t) (hw : Known n x w) (hl : ∀ i, Legal (q i).n (t i) (w i))
    (cost : ∀ i, (t i).endRoom ≤ 8*2^(q i).n) :
    let y i := (focus (q i) (t i) (w i)).halfTable
    Certified (Act n (fun i => (t i).boost) x y (fun i => 2^(q i).n)) (ShortTable n y) := by
  let r i := focus (q i) (t i) (w i)
  let v i := ((r i).X,(r i).Y,(r i).Z)
  obtain ⟨hx,sx⟩ := liftWork h.N hw hw.snd.snd.fst h.X
  obtain ⟨hy,sy⟩ := liftWork h.N hw hw.snd.snd.snd h.Y
  obtain ⟨hz,sz⟩ := liftWork h.N hw (fixedWork hw) h.Z
  have he := (Fast.id (n := n) (fun i => (x i,v i))).snd
  have hp : Provided n (fun i => (x i,v i)) r :=
    ⟨ht.attach _,h.b.attach _,⟨he.fst,sx⟩,⟨he.snd.fst,sy⟩,⟨he.snd.snd,sz⟩⟩
  obtain ⟨u,e⟩ := hp.flowReadout (fun i => (hl i).fits (hq i))
  exact ⟨(hx.both (hy.both hz)).saveAct (u.budget (.ofFactor (.const 8) fun i =>
    Nat.le_trans (cost i) (Nat.mul_le_mul_left _ (Nat.le_succ _)))),e⟩

def emitWork (h : TablesIn n x q) (hq : ∀ i, (q i).bounded)
    (ht : Configured n x t) (hw : Known n x w) (hl : ∀ i, Legal (q i).n (t i) (w i))
    (cost : ∀ i, (t i).endRoom ≤ 8*2^(q i).n) :
    ScheduledList n (fun i => (t i).boost) x (fun i => emit (q i) (t i) (w i)) (fun i => 2^(q i).n) := by
  let l i := keys (q i).n (w i) (fixed (w i))
  let v i := (focus (q i) (t i) (w i)).halfTable
  let y i := (x i,v i)
  obtain ⟨hw',hs⟩ := readWork h hq ht hw hl cost
  obtain ⟨u,su⟩ := keysWork h.N hw (fixedWork hw)
  have hv := ((Fast.id (n := n) y).snd.member l).read (hs.pull Sigma.fst)
    (keyWork ((hw.attach v).member l) (su.arg y))
  exact ScheduledList.bind hw'.keep ((u.attach v).filter
    (f := fun i s => !(decide (v i (key (w i) s)=0))) (hv.eq (.int _ 0)).not)

end Reserve
end MSSC
