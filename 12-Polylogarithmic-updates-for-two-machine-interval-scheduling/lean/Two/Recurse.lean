module

public import Two.Stream

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell

variable {I : Type} {D : Context I} {p : I → Prop} {m : I → Nat} {o : I → Cell}

abbrev Context.keep (D : Context I) (p : I → Prop) := D.pull (@Subtype.val I p)
abbrev Context.reject (D : Context I) (p : I → Prop) :=
  D.pull (@Subtype.val I (fun i => ¬p i))

def Access.keep (D : Context I) (p : I → Prop) :
    Access (D.keep p) D Subtype.val := Access.pull ..

def Access.reject (D : Context I) (p : I → Prop) :
    Access (D.reject p) D Subtype.val := Access.pull ..


/-- A uniform recursive program. The local charge covers both constructing
the subproblem and using the answer. -/
def Work.path (h : Test δ D p) (l : Subtype p → I)
    (sl : ∀ j, D.size (l j) = D.size j.val)
    (price : Subtype p → Nat)
    (bound : ∀ j, price j + m (l j) ≤ m j.val)
    (base : Work δ (D.reject p) (fun j => m j.val) (fun j => o j.val))
    (down : Work δ (D.keep p) price (fun j => D.input (l j)))
    (up : Work δ ((D.keep p).plus (fun j => o (l j)))
      price (fun j => o j.val)) : Work δ D m o := by
  have due := down.pos
  have pos := base.pos
  obtain ⟨_,tw,yes,no⟩ := h
  refine ⟨.path tw.code base.code down.code up.code,?_⟩
  obtain ⟨u,ht⟩ := tw.bound
  obtain ⟨v,hf⟩ := base.bound
  obtain ⟨z,hc⟩ := down.bound
  obtain ⟨d,hg⟩ := up.bound
  let k := (u+v+1) + (u+z+1+d+1)
  refine ⟨k,?_⟩
  intro i
  induction i using (measure m).wf.induction with
  | h i ih =>
    obtain ⟨a,runT,ba⟩ := ht i
    by_cases e : p i
    · rw [yes i e] at runT
      let q : Subtype p := ⟨i,e⟩
      have po := due q
      have bq := bound q
      obtain ⟨j,runC,bj⟩ := hc q
      obtain ⟨s,runG,bs⟩ := hg q
      have localCost := glue (u+z+1) d (price q) (scale_size D i δ) po
        (glue u z (price q) (scale_size D i δ) po (Nat.le_trans ba (Nat.mul_le_mul_left _ po)) bj) bs
      have b : a+j+s+D.size i ≤ k*scale D i δ * price q :=
        Nat.le_trans (by omega) (Nat.le_trans localCost (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (show u+z+1+d+1 ≤ k by unfold k; omega))))
      obtain ⟨n,runL,bl⟩ := ih (l q) (by change m (l q) < m q.val; omega)
      unfold scale at bl
      rw [sl] at bl runL
      refine ⟨_,.pathStep runT runC runL runG,?_⟩
      have w' := Nat.mul_le_mul_left (k*scale D i δ) bq
      rw [Nat.mul_add] at w'
      change n ≤ k*scale D i δ * _ at bl
      change _ ≤ k*scale D i δ * m i at w'
      omega
    · rw [no i e] at runT
      let q : {i // ¬p i} := ⟨i,e⟩
      obtain ⟨_,runF,bf⟩ := hf q
      refine ⟨_,.pathDone runT runF,?_⟩
      exact Nat.le_trans (glue u v (m i) (scale_size D i δ) (pos q)
        (Nat.le_trans ba (Nat.mul_le_mul_left _ (pos q))) bf)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show u+v+1 ≤ k by unfold k; omega)))

/-- A uniform recursive program. The local charge covers both constructing
the subproblems and using their answers. -/
def Work.fork (h : Test δ D p) (l r : Subtype p → I)
    (sl : ∀ j, D.size (l j) = D.size j.val) (sr : ∀ j, D.size (r j) = D.size j.val)
    (price : Subtype p → Nat)
    (bound : ∀ j, price j + m (l j) + m (r j) ≤ m j.val)
    (base : Work δ (D.reject p) (fun j => m j.val) (fun j => o j.val))
    (down : Work δ (D.keep p) price (fun j => pair (D.input (l j)) (D.input (r j))))
    (up : Work δ ((D.keep p).plus (fun j => pair (o (l j)) (o (r j))))
      price (fun j => o j.val)) : Work δ D m o := by
  have due := down.pos
  have pos := base.pos
  obtain ⟨_,tw,yes,no⟩ := h
  refine ⟨.fork tw.code base.code down.code up.code,?_⟩
  obtain ⟨u,ht⟩ := tw.bound
  obtain ⟨v,hf⟩ := base.bound
  obtain ⟨z,hc⟩ := down.bound
  obtain ⟨d,hg⟩ := up.bound
  let k := (u+v+1) + (u+z+1+d+1)
  refine ⟨k,?_⟩
  intro i
  induction i using (measure m).wf.induction with
  | h i ih =>
    obtain ⟨a,runT,ba⟩ := ht i
    by_cases e : p i
    · rw [yes i e] at runT
      let q : Subtype p := ⟨i,e⟩
      have po := due q
      have bq := bound q
      obtain ⟨j,runC,bj⟩ := hc q
      obtain ⟨s,runG,bs⟩ := hg q
      have localCost := glue (u+z+1) d (price q) (scale_size D i δ) po
        (glue u z (price q) (scale_size D i δ) po (Nat.le_trans ba (Nat.mul_le_mul_left _ po)) bj) bs
      have b : a+j+s+D.size i ≤ k*scale D i δ * price q :=
        Nat.le_trans (by omega) (Nat.le_trans localCost (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (show u+z+1+d+1 ≤ k by unfold k; omega))))
      obtain ⟨n,runL,bl⟩ := ih (l q) (by change m (l q) < m q.val; omega)
      unfold scale at bl
      rw [sl] at bl runL
      obtain ⟨w,runR,br⟩ := ih (r q) (by change m (r q) < m q.val; omega)
      unfold scale at br
      rw [sr] at br runR
      refine ⟨_,.forkStep runT runC runL runR runG,?_⟩
      have w' := Nat.mul_le_mul_left (k*scale D i δ) bq
      rw [Nat.mul_add,Nat.mul_add] at w'
      change n ≤ k*scale D i δ * _ at bl
      change w ≤ k*scale D i δ * _ at br
      change _ ≤ k*scale D i δ * m i at w'
      omega
    · rw [no i e] at runT
      let q : {i // ¬p i} := ⟨i,e⟩
      obtain ⟨_,runF,bf⟩ := hf q
      refine ⟨_,.forkDone runT runF,?_⟩
      exact Nat.le_trans (glue u v (m i) (scale_size D i δ) (pos q)
        (Nat.le_trans ba (Nat.mul_le_mul_left _ (pos q))) bf)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show u+v+1 ≤ k by unfold k; omega)))

end Two.Machine
