module

public import Two.Listing.Traversal

@[expose] public section
namespace Two.Output

open Label Label.Shelf Machine Cell

def Task.initial (s : Shelf) (good : s.Good) : Task :=
  ⟨Acc.start,[s.packed],by
    intro t m
    obtain rfl := List.mem_singleton.mp m
    exact Output.safe good⟩

theorem Task.bound (s : Shelf) (good : s.Good) (n : Nat) (p : s.count=3*n) :
    (initial s good).cost ≤ 12 * listingSize n (selected s).length := by
  change visits Acc.start s.packed + 1 ≤ _
  have t := visits_bound s.packed (Output.safe good) (n:=n) (by rw [packed_items]; exact p)
  rw [packed_items] at t
  exact t

/-- With constant context size the cost is linear in the number of
visited records, including a final test. No bound or output is supplied. -/
def report {I : Type} {D : Context I} {s : I → Shelf}
    (v : Fast 0 D (fun i => (s i).bytes)) (good : ∀ i, (s i).Good)
    (p : ∀ i, (s i).count=3*(s i).pool.length) :
    Work 0 D (fun i => 12 * listingSize (s i).pool.length (selected (s i)).length)
      (fun i => rawList (selected (s i))) := by
  let initial := fun i => Task.initial (s i) (good i)
  have e := Fast.nil (d:=0) D
  have input : Fast 0 D (fun i => Task.ctx.input (initial i)) :=
    (e.both (e.both e)).both ((readPacked v).both e)
  have t := Task.algo.fromContext initial input (.const D 2)
  refine (t.weaken (n:=fun i => 12 * listingSize (s i).pool.length (selected (s i)).length)
    (fun i => Task.bound _ (good i) _ (p i))).eq ?_
  intro i
  simp only [Task.result,initial,Task.initial,finish,packed_items,selected]

theorem length_eq {s : List Job} {j k : Nat} (p : Maximum s j) (q : Maximum s k) : j=k := by
  obtain ⟨⟨x,a,u,rfl⟩,r⟩ := p
  obtain ⟨⟨y,b,v,rfl⟩,t⟩ := q
  exact Nat.le_antisymm (t x a u) (r y b v)

end Two.Output
