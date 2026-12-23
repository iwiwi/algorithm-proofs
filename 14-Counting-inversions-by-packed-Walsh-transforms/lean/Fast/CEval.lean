module

public import Fast.CSupply

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F R W X : Type} [Field F] [Fintype R] [Fintype W] [Fintype X]
  [DecidableEq X] {T : Mat F R W} {M N E : Mat F X X} {c d n : ℕ}

def combine (M N : Mat F X X) (a b : F) : Mat F X X :=
  fun i j => a*M i j + b*N i j

omit [DecidableEq X] in
theorem act_combine (M N : Mat F X X) (a b : F) (x : X → F) (i : X) :
    act (combine M N a b) x i = a*act M x i + b*act N x i := by
  simp only [act,combine,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

def advance (M N : Mat F X X) (a b : F) :=
  combine (combine (M ⊚ N) N 1 (-a)) (idm F X) 1 b

theorem advance_act (M N : Mat F X X) (a b : F) (x : X → F) (i : X) :
    act (advance M N a b) x i =
      (act M (act N x) i + (-a)*act N x i) + b*x i := by
  simp only [advance,act_combine,act_mul,one_mul,act_id]

theorem advance_enc (hm : Encoded T M c) (hn : Encoded T N d) (a b : F) :
    Encoded T (advance M N a b) (d+c+2) := by
  obtain ⟨p,hp,ep⟩ := hm
  obtain ⟨q,hq,eq⟩ := hn
  refine ⟨_,(hq.update hp a b).more (le_of_eq (by ring)),fun x => ?_⟩
  rw [eq,ep,← rows_expand,← rows_expand,← rows_expand]
  funext i
  simp only [rows,advance_act]

theorem advance_spectral {u v : X → F}
    (hm : E ⊚ M = diag u ⊚ E) (hn : E ⊚ N = diag v ⊚ E) (a b : F) :
    E ⊚ advance M N a b = diag (fun i => (u i-a)*v i+b) ⊚ E := by
  apply mat_ext
  intro x
  funext i
  rw [act_mul,act_mul,act_diag]
  have h := act_mix E (fun j => 1*act M (act N x) j + (-a)*act N x j) x 1 b i
  rw [act_mix E _ _ 1 (-a),← act_mul E M,hm,act_mul,act_diag,← act_mul E N,hn,
    act_mul,act_diag] at h
  simp only [one_mul] at h
  rw [show act (advance M N a b) x = _ from funext (advance_act M N a b x),h]
  ring

theorem nested {u : X → F} (hm : E ⊚ M = diag u ⊚ E) (hc : Encoded T M c)
    {f : F → F} (hf : Horner f n) :
    ∃ N, Encoded T N (n*(c+2)+1) ∧ E ⊚ N = diag (fun i => f (u i)) ⊚ E := by
  induction hf with
  | nil =>
    refine ⟨0,?_,?_⟩
    · have he : Encoded T (idm F X) 0 := Encoded.plain (Rate.idm _ _)
      simpa only [zero_mul,add_zero,zero_add,Pi.zero_def] using he.mix he 0 0
    funext i j
    simp [mul,diag]
  | @step f n a b hf ih =>
    obtain ⟨N,hn,he⟩ := ih
    exact ⟨_,(advance_enc hc hn a b).more (le_of_eq (by ring)),advance_spectral hm he a b⟩

omit [DecidableEq X] in
theorem decode_cost (hm : Encoded T M c) (h : Readable T)
    (ht : Mat.Costs T (Fintype.card W*d)) :
    Cost (rows (R:=R) M) (Fintype.card (W × X)*(d+c)) := by
  choose k hk using h
  obtain ⟨p,hp,ep⟩ := hm
  have he : Cost (expand (X:=X) T) (Fintype.card (W × X)*d) := by
    rw [Fintype.card_prod,mul_comm (Fintype.card W),mul_assoc]
    exact Cost.slices ht (fun (i : X) j => (j,i)) (fun i : W × X => i.2) (fun i : W × X => i.1)
  rw [Nat.mul_add]
  apply ((he.comp hp).post (fun t => (k t.1,t.2))).eq
  intro x t
  rw [ep]
  exact hk t.1 (fun i => rows M x (i,t.2))

end Fast.Cascade
