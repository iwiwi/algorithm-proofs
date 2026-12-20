module

public import Interval.CompactCost

@[expose] public section

/-! Transport a real Direct layer to the three-view packing tree.
A balanced tree counts separators. Extra accounting volume allows
all its leaves a unit of capacity without changing any separator. -/
namespace Interval.Compact
open Direct Retention
open OrderedKeys (Tree Token)
variable {τ : Domain}

def volume (n : Nat) := max 1 (4*n)

theorem distribute {m n i j : Nat} (enough : volume n ≤ m)
    (eq : n = i+1+j) (bl : 4*i ≤ 3*n) (br : 4*j ≤ 3*n) :
    ∃ l r, l+r = m ∧ volume i ≤ l ∧ volume j ≤ r ∧ 4*l ≤ 3*m ∧ 4*r ≤ 3*m := by
  let q := max (volume i) ((m+3)/4)
  refine ⟨q,m-q,?_⟩
  unfold q volume at *
  omega

def treePrice (X : Times τ) (z : Fence τ) : Tree τ → Book τ → IndexTree τ → Nat
  | .empty,_,_ => 0
  | .node _ x l r,u,s =>
    let b := (bound z).val X
    treePrice X z l u.left s.left + treePrice X (some x) r u.right s.right +
      charge X b s.top (exportPage X u.top b)

variable {X : Times τ} {z : Fence τ} {t : Tree τ} {u : Book τ} {s : IndexTree τ}
  {x : Token τ} {f : Fresh} {A : List Nat} {a m c : Nat} {p : Pool τ.T}

theorem gap (reg : Direct.Region X z .empty p) :
    ¬Retention.high (image X p) ∧ (image X p).length ≤ 1 := by
  cases p with
  | nil => simp [image,Retention.high,scan]
  | cons i is =>
    have e := reg.single (List.mem_cons_self ..)
    rw [e]
    simp only [image,List.map_cons,List.map_nil,Retention.high,scan,Out.add]
    split <;> simp

theorem leaf_blank (reg : Direct.Region X z .empty p)
    (l : Direct.Layer X z .empty p f u A c) :
    exportPage X u.top ((bound z).val X) = [] := by
  exact Classical.byContradiction fun ne =>
    (gap reg).1 (informative l.here.data reg.regular ne).1

def trio (X : Times τ) (f : Fresh) (p : Pool τ.T) :=
  views (image X p) (image X (older X f p))

theorem expand (X : Times τ) (f : Fresh) (x : Token τ) (o : InOrder p) :
    trio X f p = mergePools (trio X f (lower x p)) (trio X f (upper x p)) := by
  funext v
  cases v <;> simp only [mergePools,trio,views,List.nil_append]
  · rw [← older_lower,← older_upper,mapped_parts (p := older X f p) X x (o.filter _)]
  · rw [mapped_parts X x o]

theorem sides {n l r} (reg : Direct.Region X z (.node n x l r) p) :
    ∀ v, Sorted (trio X f (lower x p) v ++ trio X f (upper x p) v) ∧
      Starts ((bound z).val X) (trio X f (lower x p) v ++ trio X f (upper x p) v) ∧
      Ends (coord X x.time) (trio X f (lower x p) v) := by
  intro v
  cases v
  · exact ⟨.nil,by simp [trio,views,Starts],by simp [trio,views,Ends]⟩
  · simp only [trio,views,← older_lower,← older_upper,mapped_parts X x (reg.older f).order]
    exact ⟨(reg.older f).sorted,(reg.older f).starts,(reg.older f).ends x⟩
  · simp only [trio,views,mapped_parts X x reg.order]
    exact ⟨reg.sorted,reg.starts,reg.ends x⟩

theorem geometry (reg : Direct.Region X z t p) (bal : t.balanced)
    (lay : Direct.Layer X z t p f u A c) (idx : Direct.Index X z t (older X f p) s)
    (size : volume t.size ≤ m) (load : A.length ≤ a) :
    ∃ weights, PatchTree m a ((bound z).val X) (trio X f p) weights
      (treePrice X z t u s) := by
  induction t generalizing z p u s A c m a with
  | empty =>
    refine ⟨_,PatchTree.tip ?_⟩
    have q : 1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) size
    intro v
    cases v
    · exact ⟨by simp [trio,views,Retention.high,scan],Nat.zero_le _⟩
    · exact ⟨(gap (reg.older f)).1,Nat.le_trans (gap (reg.older f)).2 q⟩
    · exact ⟨(gap reg).1,Nat.le_trans (gap reg).2 q⟩
  | node n x l r il ir =>
    obtain ⟨e,bl,br,al,ar⟩ := bal
    obtain ⟨ml,mr,sum,sl,sr,cl,cr⟩ := distribute size e bl br
    obtain ⟨here,L,R,lc,rc,left,right,fits,_⟩ := lay
    have h := fits.size
    rw [List.length_append] at h
    have ls := idx.left
    have rs := idx.right
    rw [older_lower] at ls
    rw [older_upper] at rs
    obtain ⟨wl,pl⟩ := il reg.left al left ls sl (Nat.le_refl _)
    obtain ⟨wr,pr⟩ := ir reg.right ar right rs sr (a := a-L.length) (by omega)
    have pre := idx.root
    have low := (reg.older f).regular
    rw [image_base] at pre low
    have amount := charged here.data reg.regular pre low load
    rw [← image_base X p f] at amount
    change Apply a (fun v => outputs ((bound z).val X) (trio X f p v)) _ at amount
    have cat := expand X f x reg.order
    rw [cat] at amount
    rw [← sum] at cl cr
    have add : L.length+(a-L.length)=a := by omega
    have made := PatchTree.node pl pr (sides reg) reg.axis.le cl cr
      (w := charge X ((bound z).val X) s.top (exportPage X u.top ((bound z).val X)))
      (by rw [add]; exact amount)
    rw [sum,add] at made
    rw [cat,treePrice]
    exact ⟨_,made⟩

end Interval.Compact
