import PN4.KeyCore
import Mathlib.Tactic

namespace PN4.Key

theorem digit_lt (k j : Nat) : digit k j < 2^16 := Nat.mod_lt _ (by decide)

private theorem shifted_extract (v a b : Nat) (hv : v < 2^16) :
    digit (v <<< (16*a)) b = if b=a then v else 0 := by
  apply Nat.eq_of_testBit_eq;intro k
  by_cases eq : b=a
  · subst b;rw [if_pos rfl]
    by_cases hk : k<16
    · simp only [digit,show base = 2^16 by decide,Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight,Nat.testBit_shiftLeft,decide_eq_true hk,Bool.true_and,
        Nat.le_add_right,decide_true,Nat.add_sub_cancel_left]
    · rw [Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 16≤k)))]
      exact Nat.testBit_lt_two_pow ((digit_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 16≤k)))
  · rw [if_neg eq,Nat.zero_testBit]
    by_cases hk : k<16
    · simp only [digit,show base = 2^16 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft,decide_eq_true hk,Bool.true_and]
      by_cases hc : 16*a ≤ 16*b+k
      · have hge : 16 ≤ 16*b+k-16*a := by omega
        simp [hc,Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hge))]
      · simp [hc]
    · exact Nat.testBit_lt_two_pow ((digit_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 16≤k)))

theorem digit_put (k w j v : Nat) (hv : v<2^16) :
    digit (put k w (digit k w) v) j = if j=w then v else digit k j := by
  have hxor (a b : Nat) : digit (a ^^^ b) j = digit a j ^^^ digit b j := by
    simp only [digit,show base=2^16 by decide,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]
  rw [put,hxor,shifted_extract _ _ _ (Nat.xor_lt_two_pow (digit_lt k w) hv)]
  by_cases h : j=w <;> simp [h,←Nat.xor_assoc]

theorem middle_lt (k j : Nat) : (digit k (2*j)+digit k (2*j+1)) >>> 1 < 2^16 := by
  have a := digit_lt k (2*j);have b := digit_lt k (2*j+1)
  rw [Nat.shiftRight_eq_div_pow];omega

theorem endpoint_child (k a j : Nat) (r : Bool) :
    endpoint (child k a r) j =
      if a=j then
        let p := endpoint k j
        let m := (p.1+p.2)/2
        if r then (m,p.2) else (p.1,m)
      else endpoint k j := by
  have mid : (((digit k (2*a)+digit k (2*a+1)) >>> 1 : Nat):Int)-16384 =
      (((digit k (2*a):Int)-16384)+((digit k (2*a+1):Int)-16384))/2 := by
    rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Int.natCast_add]
    omega
  cases r <;> by_cases ha : a=j
  all_goals try subst j
  all_goals simp only [child,children,endpoint,Bool.false_eq_true,if_false,if_true,digit_put _ _ _ _ (middle_lt _ _)]
  all_goals split_ifs <;> first | rfl | exact Prod.ext (by omega) (by omega) | omega

theorem good_child {k} (h : Good k) (a : Fin 8) (r : Bool) : Good (child k a.val r) := by
  intro i
  have hlo := h ⟨2*a.val,by omega⟩
  have hhi := h ⟨2*a.val+1,by omega⟩
  dsimp only at hlo hhi
  cases r <;> simp only [child,children,Bool.false_eq_true,if_false,if_true,digit_put _ _ _ _ (middle_lt _ _)]
  all_goals split <;> first | exact h i | rw [Nat.shiftRight_eq_div_pow];omega

theorem unpack_eq (k : Nat) : PN4.StrictFast.unpackBox k = List.ofFn (fun j : Fin 8 => endpoint k j.val) := by
  apply List.ext_getElem
  · simp [PN4.StrictFast.unpackBox]
  · intro j hj hk
    simp only [PN4.StrictFast.unpackBox,List.getElem_map,List.getElem_range,List.getElem_ofFn,endpoint,digit]
    rw [show 16*(2*j)=32*j by omega,show 16*(2*j+1)=32*j+16 by omega]
    rfl

theorem half_key (k : Nat) (a : Fin 8) (r : Bool) :
    PN4.StrictFast.unpackBox (child k a.val r) = PN4.Certificate.half (PN4.StrictFast.unpackBox k) a r := by
  rw [unpack_eq,unpack_eq]
  apply List.ext_getElem
  · simp [PN4.Certificate.half]
  · intro j hj hk
    simp only [PN4.Certificate.half,List.getElem_modify,List.getElem_ofFn,endpoint_child]

end PN4.Key
