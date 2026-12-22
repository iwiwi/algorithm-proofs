module

public import Interval.LiveDye

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope Retention
variable {τ : Domain}


def ht (t : Table τ) := t.mask.height + t.full.height
def cells (t : Table τ) := runs t.mask + runs t.full

/-- Both sides refer to the new transition. Extend a mark over the
whole common end run at their seam. -/
def spread (k : Point τ) (l r : Table τ) (v : Value τ) : Made τ :=
  let left := dyeEnd l v
  let right := dyeStart r v
  let t := Live.merge k left.tree right.tree
  ⟨t.tree,1+left.steps+right.steps+t.steps⟩

def joinMask (k : Point τ) (l r : Table τ) : Made τ :=
  let u := front r.full
  let v := front r.mask
  let selected := if sameTag l.full.edge u.1 then pick l.mask.edge v.1 else none
  let s := match selected with
    | none => Live.merge k l.mask r.mask
    | some z => spread k l r z
  ⟨s.tree,1+u.2+v.2+s.steps⟩

structure Built (τ : Domain) where
  out : Table τ
  steps : Nat

def fuse (k : Point τ) (l r : Table τ) : Built τ :=
  let a := Live.merge k l.full r.full
  let b := joinMask k l r
  ⟨⟨b.tree,a.tree⟩,1+a.steps+b.steps⟩

structure Marked (X : Times τ) (p : Pool) (f : Fresh) (A : List Nat)
    (a b : Nat) (l r : Table τ) (s : Made τ) : Prop where
  mask : ∃ M, Page X M a b s.tree ∧ Labels p f A a b M
  leaves : runs s.tree ≤ runs l.mask + runs r.mask + 2
  work : s.steps ≤ 72*(1+ht l+ht r)

variable {X : Times τ} {a b : Nat} {p : Pool} {f : Fresh} {A : List Nat}
  {l r : Table τ} {k : Point τ} {v : Value τ}

theorem spread_ok (key : k.Low X)
    (left : Sheet X p f A a (k.val X) l) (right : Sheet X p f A (k.val X) b r)
    (same : explicitMap p (k.val X-1) = explicitMap p (k.val X))
    (ok : Safe X (some v)) (eq : explicitMap p (k.val X) = some (v.val X))
    (mem : (v.val X).last ∈ imageOf p A) :
    Marked X p f A a b l r (spread k l r v) := by
  have dl := dyeEnd_ok left ok (same.trans eq) mem
  have dr := dyeStart_ok right ok eq mem
  obtain ⟨M,m,ml,me⟩ := dl.label
  obtain ⟨N,n,nl,ne⟩ := dr.label
  have j := merge_blend key m n
  refine ⟨⟨_,j.page,ml.blend nl (fun _ => me.trans ne.symm)⟩,?_,?_⟩
  · have := dl.size
    have := dr.size
    have := j.leaves
    simp only [spread]; omega
  · have := dl.ht
    have := dl.work
    have := dr.ht
    have := dr.work
    have := j.work
    simp only [spread,ht]; omega

theorem choose_ok (key : k.Low X)
    (left : Sheet X p f A a (k.val X) l) (right : Sheet X p f A (k.val X) b r) :
    Marked X p f A a b l r
      (match (if sameTag l.full.edge (front r.full).1
        then pick l.mask.edge (front r.mask).1 else none) with
       | none => Live.merge k l.mask r.mask
       | some z => spread k l r z) := by
  obtain ⟨M,m,ml⟩ := left.mask
  obtain ⟨N,n,nl⟩ := right.mask
  have simple (seam : explicitMap p (k.val X-1) = explicitMap p (k.val X) →
      M (k.val X-1) = N (k.val X)) :
      Marked X p f A a b l r (Live.merge k l.mask r.mask) := by
    have s := merge_blend key m n
    have := s.leaves
    have := s.work
    exact ⟨⟨_,s.page,ml.blend nl seam⟩,by omega,by unfold ht; omega⟩
  obtain ⟨safe,eq⟩ := left.full.valid.edge_ok
  obtain ⟨ok,e,_⟩ := front_ok right.full.valid
  simp only [sameTag_ok safe ok,eq,e]
  by_cases same : explicitMap p (k.val X-1) = explicitMap p (k.val X)
  · rw [ite_eq_left same]
    obtain ⟨sl,el⟩ := m.valid.edge_ok
    obtain ⟨sr,er,_⟩ := front_ok n.valid
    cases hl : l.mask.edge with
    | some z =>
      rw [hl] at sl el
      have := left.full.valid.lt
      have h := ml.ok (k.val X-1) (by omega) (by omega)
      rw [← el] at h
      have g := marked_iff.mp h
      exact spread_ok key left right same sl (same.symm.trans g.1) g.2
    | none =>
      rw [hl] at sl el
      cases hr : (front r.mask).1 with
      | some z =>
        rw [hr] at sr er
        have h := nl.ok _ (Nat.le_refl _) right.full.valid.lt
        rw [← er] at h
        have g := marked_iff.mp h
        exact spread_ok key left right same sr g.1 g.2
      | none =>
        rw [hr] at sr er
        exact simple (fun _ => el.symm.trans er)
  · rw [ite_eq_right same]
    exact simple (fun e => False.elim (same e))

theorem fuse_ok (key : k.Low X)
    (left : Sheet X p f A a (k.val X) l) (right : Sheet X p f A (k.val X) b r) :
    Sheet X p f A a b (fuse k l r).out ∧
    cells (fuse k l r).out ≤ cells l + cells r + 2 ∧
    (fuse k l r).steps ≤ 90*(1+ht l+ht r) := by
  have h := choose_ok key left right
  have g := merge_ok key left.full right.full
  refine ⟨⟨g.page,h.mask⟩,?_,?_⟩
  · have := h.leaves
    have := g.leaves
    simp only [fuse,cells,joinMask]; omega
  · have := h.work
    have := g.work
    have := (front_ok right.full.valid).2.2
    obtain ⟨_,m,_⟩ := right.mask
    have := (front_ok m.valid).2.2
    simp only [ht,fuse,joinMask] at *
    omega

end Interval.Live
