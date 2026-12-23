module

public import Fast.CLetters

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F R W A X : Type} [Field F] [Fintype R] [Fintype W]
  [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  {T : Mat F R W} {Z : Mat F A A} {c d : ℕ}

def pick (Z : Mat F A A) (b : Bool) := if b then Z else idm F A

/-- Keep both a plain copy and a copy transformed on the new axes.
Deeper coordinates remain in their own representation. -/
def double (T : Mat F R W) (Z : Mat F A A) : Mat F (R × A) (Bool × W × A) :=
  fun w r => (T ⊠ pick Z w.1) w.2 r

def Readable (T : Mat F R W) := ∀ r, ∃ w, ∀ x, act T x w = x r

omit [Fintype W] in
theorem double_read (h : Readable T) (Z : Mat F A A) : Readable (double T Z) := by
  intro i
  obtain ⟨w,hw⟩ := h i.1
  refine ⟨(false,w,i.2),fun x => ?_⟩
  change act (T ⊠ idm F A) x (w,i.2) = _
  rw [act_kron,hw,act_id]

theorem double_cost (hc : Mat.Costs T (Fintype.card W*c)) (hz : Rate Z d)
    (hr : Fintype.card R ≤ Fintype.card W) :
    Mat.Costs (double T Z) (Fintype.card (Bool × W × A)*(c+d)) := by
  have hp (b : Bool) : Rate (pick Z b) d := by
    cases b
    · exact (Rate.idm F A).more (Nat.zero_le _)
    exact hz
  have h (b : Bool) : Mat.Costs (T ⊠ pick Z b) (Fintype.card (W × A)*(c+d)) := by
    apply (hc.kron (hp b)).more
    calc
      _ ≤ Fintype.card W*(Fintype.card A*d)+Fintype.card A*(Fintype.card W*c) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _
      _ = _ := by rw [Fintype.card_prod]; ring
  rw [Mat.Costs,Fintype.card_prod,Nat.mul_assoc]
  exact (Cost.vary (f:=fun b => act (T ⊠ pick Z b)) h).pre (fun t => t.2)

def reorder (x : (R × A) × X → F) : R × A × X → F :=
  fun i => x ((i.1,i.2.1),i.2.2)

def side (b : Bool) (x : (Bool × W × A) × X → F) : W × A × X → F :=
  fun i => x ((b,i.1,i.2.1),i.2.2)

omit [Fintype W] in
theorem side_exp (b : Bool) (x : (R × A) × X → F) :
    side b (expand (double T Z) x) =
      expand T (rows (pick Z b ⊠ idm F X) (reorder x)) := by
  funext i
  change act (T ⊠ pick Z b) (fun j => x (j,i.2.2)) (i.1,i.2.1) = _
  rw [act_kron]
  simp only [expand,cols,rows,act_kron,act_id]
  rfl

omit [Fintype R] [Fintype W] [DecidableEq X] in
theorem reorder_rows (x : (R × A) × X → F) (M : Mat F X X) :
    reorder (rows M x) = rows (idm F A ⊠ M) (reorder x) := by
  funext i
  simp only [reorder,rows,act_kron,act_id]

theorem double_swap (hz : Z ⊚ Z = idm F A) (b : Bool) :
    pick Z (!b) = Z ⊚ pick Z b := by
  cases b <;> simp [pick,hz]

variable {L G : Mat F (A × X) (A × X)} {M : Mat F X X}

theorem pair_equality (hz : Z ⊚ Z = idm F A)
    (h : L ⊚ (Z ⊠ idm F X) + G = idm F A ⊠ M)
    (b : Bool) :
    L ⊚ (pick Z (!b) ⊠ idm F X) + G ⊚ (pick Z b ⊠ idm F X) =
      (pick Z b ⊠ idm F X) ⊚ (idm F A ⊠ M) := by
  have e := congrArg (fun Q => Q ⊚ (pick Z b ⊠ idm F X)) h
  have ha (C D K : Mat F (A × X) (A × X)) :
      (C + D) ⊚ K = C ⊚ K + D ⊚ K := by
    funext i j
    simp only [mul,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  rw [ha,mul_assoc',mul_kron,id_mul,mul_kron,id_mul,mul_id] at e
  rw [double_swap hz,mul_kron,mul_id,id_mul]
  exact e


omit [Fintype W] [DecidableEq X] [DecidableEq A] [Fintype R] in
theorem rows_add (x : R × A × X → F) :
    rows (L + G) x = fun i => rows L x i + rows G x i := by
  funext i
  simp only [rows,act,Pi.add_apply,add_mul,Finset.sum_add_distrib]

/-- The low-rank part needs the opposite stored copy, and the correction
uses the same copy. Only their sum must preserve the encoding. -/
theorem paired (hz : Z ⊚ Z = idm F A)
    (h : L ⊚ (Z ⊠ idm F X) + G = idm F A ⊠ M)
    (hl : Encoded T L c) (hg : Encoded T G d) :
    Encoded (double T Z) M (c+d+1) := by
  obtain ⟨p,hp,ep⟩ := hl
  obtain ⟨q,hq,eq⟩ := hg
  let f (b : Bool) (x : (Bool × W × A) × X → F) (t : W × A × X) :=
    p (side (!b) x) t + q (side b x) t
  have hc (b : Bool) : Cost (f b) (Fintype.card (W × A × X)*(c+d+1)) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    exact (hp.pre (fun t => ((!b,t.1,t.2.1),t.2.2))).add
      (hq.pre (fun t => ((b,t.1,t.2.1),t.2.2)))
  let g (x : (Bool × W × A) × X → F) (t : (Bool × W × A) × X) :=
    f t.1.1 x (t.1.2.1,t.1.2.2,t.2)
  refine ⟨g,?_,fun x => ?_⟩
  · apply (((Cost.vary hc).pre (fun t => t.2)).post
      (fun t : (Bool × W × A) × X => (t.1.1,t.1.2.1,t.1.2.2,t.2))).more
    simp only [Fintype.card_prod]; exact le_of_eq (by ring)
  have he (b : Bool) :
      f b (expand (double T Z) x) = side b (expand (double T Z) (rows M x)) := by
    unfold f
    rw [side_exp,side_exp,side_exp,ep,eq,reorder_rows]
    simp only [← rows_expand,rows_mul,← rows_add]
    rw [pair_equality hz h b]
  funext t
  exact congrFun (he t.1.1) (t.1.2.1,t.1.2.2,t.2)

end Fast.Cascade
