module

public import Convolution.Flow.Iterate

@[expose] public section
set_option autoImplicit false

/-! Lists returned by programs using a shared counter table. -/

namespace MSSC
variable {I A B C : Type} [Model A] [Model B] [Model C]
    {n a b v : I → Nat} {x : I → A} {y : I → C} {xs ys : I → List B}

structure ScheduledList (n v : I → Nat) (x : I → A) (xs : I → List B) (b : I → Nat) where
  code : Act n v x xs b
  count : Within n (fun i => (xs i).length) b

def Batch.schedule (h : Batch n x xs b) (v : I → Nat) : ScheduledList n v x xs b :=
  ⟨h.code.act v,h.count⟩

namespace ScheduledList

def run (h : ScheduledList n v x xs b)
    (g : Batch n (fun i => (x i,xs i)) xs b → Work n (fun i => (x i,xs i)) y b) :
    Act n v x y b :=
  h.code.saveLocal (g ⟨(Fast.id _).snd.work _,h.count⟩)

def bind (h : Act n v x y b) (g : Batch n y xs b) :
    ScheduledList n v x xs b := ⟨h.thenDo (g.code.act v),g.count⟩

def change (h : ScheduledList n v x xs b) (e : ∀ i, xs i = ys i) :
    ScheduledList n v x ys b := funext e ▸ h

def append (h : ScheduledList n v x xs b) (g : ScheduledList n v x ys b) :
    ScheduledList n v x (fun i => xs i ++ ys i) b := by
  apply bind (h.code.both g.code)
  exact Batch.append ⟨(Fast.id _).fst.work _,h.count⟩ ⟨(Fast.id _).snd.work _,g.count⟩

def grow (h : ScheduledList n v x xs a) (ha : Within n a b) : ScheduledList n v x xs b :=
  ⟨h.code.budget ha,h.count.trans ha⟩

def relax {w : I → Nat} (h : ScheduledList n v x xs b) (e : ∀ i, v i ≤ w i) :
    ScheduledList n w x xs b := ⟨h.code.relax e,h.count⟩

def flat {f : I → B → List C} {w : I → B → Nat} (h : ScheduledList n v x xs b)
    (hf : ScheduledList (fun p : AtList xs => n p.1) (fun p => v p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => w p.1 p.2.val))
    (hw : Within n (fun i => mass (xs i) (w i)) b) :
    ScheduledList n v x (fun i => (xs i).flatMap (f i)) b := by
  have hd : Within n (fun i => mass (xs i) (fun u => w i u + 1)) b := by
    simp only [mass_add, mass_const, Nat.mul_one]
    exact hw.add h.count
  have he : Within n (fun i => ((xs i).flatMap (f i)).length) b := by
    apply Within.trans _ hd
    obtain ⟨r,hr⟩ := hf.count
    refine ⟨r, fun i => ?_⟩
    dsimp only
    rw [length_bind,Nat.mul_add,← mass_mul_left]
    exact Nat.le_trans (mass_le fun z hz => hr ⟨i,z,hz⟩) (Nat.le_add_right _ _)
  exact ⟨h.code.concat (w := w) hf.code hd (h.count.add he),he⟩

def flatPoly {f : I → B → List C} (h : ScheduledList n v x xs b)
    (hl : Poly n (fun i => (xs i).length))
    (hf : ScheduledList (fun p : AtList xs => n p.1) (fun p => v p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => b p.1)) :
    ScheduledList n v x (fun i => (xs i).flatMap (f i)) b := by
  apply h.flat (w := fun i _ => b i) hf
  simp only [mass_const]
  exact ((Within.refl n b).factor hl).mono fun _ => Nat.le_of_eq (Nat.mul_comm ..)

def group [Sized B] [DecidableEq B] {l : I → List (B × C)}
    (h : ScheduledList n v x l b)
    (hk : Small (fun p : AtList l => n p.1) (fun p => p.2.val.1)) :
    Act n v x (fun i => MSSC.group (l i)) b :=
  h.run fun g => g.group hk

def scatterPair [Sized B] [DecidableEq B] {l : I → List (B × Int)}
    (h : ScheduledList n v x l b) (hs : ShortRows n l) (hb : Small n b) :
    Certified (Act n v x (fun i => MSSC.scatter (l i)) b)
      (ShortTable n (fun i => MSSC.scatter (l i))) :=
  ⟨h.run fun g => g.scatter hs (Small.ofWithin h.count hb),
    .scatter (Small.ofWithin h.count hb) hs⟩

end ScheduledList
end MSSC
