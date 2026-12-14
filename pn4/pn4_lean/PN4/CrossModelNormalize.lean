import PN4.CrossModelClasses
import PN4.CrossLeafSigned

namespace PN4.CrossLeaf.Full

def normCell (k : Nat) (v : Nat × Nat) : Nat × Nat :=
  if v.1 < 2^(19-k) then (v.1*2^k,v.2+k) else v

def normalizedCell (i : Nat) := [16,8,4,2,1].foldl (fun v k => normCell k v) (i,0)

private theorem normalize_one {n} (m e : Fin n → Nat) (hm : ∀ i, m i < 2^19)
    (k : Nat) (hk : k ≤ 16) :
    normalizationStep (ops n) k (pack m,pack e) =
      (pack (fun i => (normCell k (m i,e i)).1), pack (fun i => (normCell k (m i,e i)).2)) := by
  let take := fun i => if m i≤2^(19-k)-1 then 1 else 0
  let delta := fun i => 2^k*m i-m i
  have hD (i) : delta i < modulus := by
    have hk' : 2^k ≤ 2^16 := Nat.pow_le_pow_right (by decide) hk
    have H := Nat.mul_le_mul hk' (hm i).le
    dsimp [delta];norm_num [modulus] at H ⊢;omega
  have ht (i) : take i ≤ 1 := by dsimp [take];split <;> decide
  have hc : 2^(19-k)-1 < modulus := by
    have h : 2^(19-k) ≤ 2^19 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num [modulus] at h ⊢;omega
  have hp : ge (ops n) ((2^(19-k)-1)*(ops n).one) (pack m) = pack take := by
    rw [ops_one,←copies_eq,copies,ge_pack _ _ (fun _ => hc) (fun i => (hm i).trans (by decide))]
  have hd : (pack m <<< k)-pack m = pack delta := by
    rw [Nat.shiftLeft_eq,Nat.mul_comm,←pack_scale,←pack_sub]
    intro i; have := Nat.two_pow_pos k; nlinarith
  unfold normalizationStep
  rw [hp,hd]
  dsimp only
  rw [flags_choice delta take hD ht,←pack_add,←pack_scale,←pack_add]
  apply Prod.ext <;> dsimp only <;> apply congrArg pack <;> funext i
  all_goals
    dsimp [normCell,delta,take]
    have hpos := Nat.two_pow_pos (19-k)
    have hkpos := Nat.two_pow_pos k
    by_cases h : m i < 2^(19-k)
    · have hmul : m i ≤ 2^k*m i := by simpa using Nat.mul_le_mul_right (m i) (show 1≤2^k from Nat.two_pow_pos k)
      simp [h,show m i ≤ 2^(19-k)-1 by omega] <;> nlinarith [Nat.sub_add_cancel hmul]
    · simp [h,show ¬m i ≤ 2^(19-k)-1 by omega]

private theorem norm_bound (k : Nat) (hk : k≤19) (v : Nat × Nat) (h : v.1<2^19) :
    (normCell k v).1 < 2^19 ∧ (normCell k v).2 ≤ v.2+k := by
  unfold normCell;split
  · rename_i hp
    have e : 2^(19-k)*2^k = 2^19 := by rw [←pow_add, Nat.sub_add_cancel hk]
    exact ⟨e ▸ Nat.mul_lt_mul_of_pos_right hp (Nat.two_pow_pos _),by simp⟩
  · exact ⟨h, by omega⟩

private theorem norm_fold_bounds (ks : List Nat) (hks : ∀ k∈ks,k≤16) (v : Nat × Nat) (h : v.1<2^19) :
    (ks.foldl (fun t k => normCell k t) v).1 < 2^19 ∧
    (ks.foldl (fun t k => normCell k t) v).2 ≤ v.2+ks.sum := by
  induction ks generalizing v with
  | nil => simpa using h
  | cons k ks ih =>
    have h₁ := norm_bound k ((hks k (by simp)).trans (by decide)) v h
    have h₂ := ih (by intro j hj;exact hks j (by simp [hj])) (normCell k v) h₁.1
    exact ⟨h₂.1,by simp only [List.foldl_cons,List.sum_cons];omega⟩

private theorem norm_fold {n} (ks : List Nat) (hks : ∀ k∈ks,k≤16) (v : Fin n → Nat × Nat) (h : ∀ i,(v i).1<2^19) :
    ks.foldl (fun v k => normalizationStep (ops n) k v) (pack (fun i=>(v i).1),pack (fun i=>(v i).2)) =
    (pack (fun i=>(ks.foldl (fun t k => normCell k t) (v i)).1),
     pack (fun i=>(ks.foldl (fun t k => normCell k t) (v i)).2)) := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih =>
    have hk := hks k (by simp)
    have ht (j) (hj : j∈ks) := hks j (by simp [hj])
    simp only [List.foldl_cons,normalize_one _ _ h k hk,Prod.mk.eta]
    exact ih ht (fun i => normCell k (v i)) (fun i => (norm_bound k (hk.trans (by decide)) _ (h i)).1)

theorem normalize_pack {n} (ix : Fin n → Nat) (hi : ∀i, ix i < 2^19) :
    [16,8,4,2,1].foldl (fun v k => normalizationStep (ops n) k v) (pack ix,0) =
    (pack (fun i => (normalizedCell (ix i)).1),pack (fun i => (normalizedCell (ix i)).2)) := by
  have h := norm_fold [16,8,4,2,1] (by decide) (fun i => (ix i,0)) hi
  have hzero : pack (fun _ : Fin n => (0:Nat)) = 0 := pack_zero n
  rw [hzero] at h
  exact h

theorem normalizedCell_bounds (x : Nat) (hx : x < 2^19) :
    (normalizedCell x).1 < 2^19 ∧ (normalizedCell x).2 ≤ 31 := by
  exact norm_fold_bounds [16,8,4,2,1] (by decide) (x,0) hx

end PN4.CrossLeaf.Full






