module

public import Interval.LiveGeometry

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token)
variable {τ : Domain}


variable {X : Times τ} {z : Fence τ} {t : Tree τ} {u : Book τ} {p : Pool τ.T}
  {f : Fresh} {A : List Nat} {c m : Nat}

theorem phi_le (zone : Region X z t p) (A : List Nat) : phi X z p A ≤ 4*A.length :=
  Nat.le_trans (Retention.potential_bound zone.regular A)
    (Nat.mul_le_mul_left _ (Nat.min_le_left ..))

theorem Layer.proportional (e : Layer X z t p f u A c) (zone : Region X z t p) :
    c ≤ 4*(t.height+1)*A.length := by
  have h := phi_le zone A
  induction t generalizing z p u A c with
  | empty =>
    rw [e.2, Tree.height]; exact h
  | node m x l r il ir =>
    obtain ⟨_, L, R, cl, cr, a, b, cap, eq⟩ := e
    have lh := il a zone.left (phi_le zone.left L)
    have rh := ir b zone.right (phi_le zone.right R)
    let v := (Tree.node m x l r).height
    have Lcap := Nat.le_trans lh (Nat.mul_le_mul_right L.length
      (Nat.mul_le_mul_left 4 (show l.height+1 ≤ v by unfold v; rw [Tree.height]; omega)))
    have Rcap := Nat.le_trans rh (Nat.mul_le_mul_right R.length
      (Nat.mul_le_mul_left 4 (show r.height+1 ≤ v by unfold v; rw [Tree.height]; omega)))
    have both := Nat.mul_le_mul_left (4*v) cap.size
    rw [List.length_append, Nat.mul_add] at both
    change c ≤ 4*(v+1)*A.length
    rw [Nat.mul_succ, Nat.add_mul]
    omega


/-- A second cap independent of the number of historical anchors.
It pays for losing old potential when an entire region is rebuilt. -/
theorem Layer.partition (e : Layer X z t p f u A c) (zone : Region X z t p)
    (bal : t.balanced) (size : Compact.volume t.size ≤ m) :
    ∃ x k, Retention.Partition m m ((bound z).val X) (image X p) x k ∧
      c ≤ 4*k ∧ (¬Retention.high (image X p) → c = 0) := by
  induction t generalizing z p u A c m with
  | empty =>
    obtain ⟨low,len⟩ := Compact.gap zone
    have zero := Retention.potential_low zone.regular low (imageOf (image X p) A)
    have eq := e.2.trans zero
    exact ⟨_,_,.stop low (Nat.le_trans len (Nat.le_trans (Nat.le_max_left ..) size)),
      Nat.le_of_eq eq,fun _ => eq⟩
  | node n x l r il ir =>
    obtain ⟨eq,bl,br,al,ar⟩ := bal
    obtain ⟨ml,mr,sum,sl,sr,cl,cr⟩ := Compact.distribute size eq bl br
    obtain ⟨_,L,R,lc,rc,left,right,_,bal⟩ := e
    obtain ⟨xl,kl,pl,ul,zl⟩ := il left zone.left al sl
    obtain ⟨xr,kr,pr,ur,zr⟩ := ir right zone.right ar sr
    have length : (image X p).length ≤ m := by
      rw [← mapped_parts X x zone.order,List.length_append,← sum]
      exact Nat.add_le_add pl.size pr.size
    by_cases hi : Retention.high (image X p)
    · have limit := Nat.le_trans (Retention.terminal_bound zone.sorted zone.starts hi) length
      have h : phi X z p A ≤ 4*min m (Retention.terminals (image X p) ((bound z).val X)).length :=
        Nat.le_trans (Retention.potential_bound zone.regular A)
          (Nat.mul_le_mul_left _ (by omega))
      have ord := zone.sorted
      have start := zone.starts
      have top := hi
      rw [← mapped_parts X x zone.order] at ord start top
      rw [← sum] at cl cr
      have part := Retention.Partition.branch pl pr ord start (zone.ends x) zone.axis.le top cl cr
      rw [mapped_parts X x zone.order,sum] at part
      exact ⟨_,_,part,by omega,fun no => False.elim (no hi)⟩
    · have ord := zone.sorted
      have low := hi
      rw [← mapped_parts X x zone.order] at ord low
      obtain ⟨ll,lr⟩ := Retention.low_children ord low
      have zero : phi X z p A = 0 := Retention.potential_low zone.regular hi _
      rw [zl ll,zr lr,zero] at bal
      exact ⟨_,_,.stop hi length,Nat.le_of_eq bal,fun _ => bal⟩

theorem Layer.linear (e : Layer X z t p f u A c) (zone : Region X z t p)
    (bal : t.balanced) : c ≤ 2048*(t.size+1) := by
  obtain ⟨x,k,tree,h,_⟩ := e.partition zone bal (Nat.le_refl _)
  have := tree.bound
  have square (m : Nat) : Retention.mass (m*(4*m)) ≤ 512*m :=
    Retention.mass_le (Nat.le_of_eq (by grind))
  have := square (Compact.volume t.size)
  unfold Compact.volume at *
  omega

end Interval.Live
