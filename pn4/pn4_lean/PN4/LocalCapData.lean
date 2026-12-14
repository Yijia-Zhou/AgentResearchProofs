import PN4.LocalCapDataCalibrated
import PN4.LocalCapData000
import PN4.LocalCapData001
import PN4.LocalCapData002
import PN4.LocalCapData003
import PN4.LocalCapData004
import PN4.LocalCapData005
import PN4.LocalCapData006
import PN4.LocalCapData007
import PN4.LocalCapData008
import PN4.LocalCapData009
import PN4.LocalCapData010
import PN4.LocalCapData011
import PN4.LocalCapData012
import PN4.LocalCapData013
import PN4.LocalCapData014
import PN4.LocalCapData015
import PN4.LocalCapData016
import PN4.LocalCapData017
import PN4.LocalCapData018
import PN4.LocalCapData019
import PN4.LocalCapData020
import PN4.LocalCapData021
import PN4.LocalCapData022
import PN4.LocalCapData023
import PN4.LocalCapData024
import PN4.LocalCapData025
import PN4.LocalCapData026
import PN4.LocalCapData027
import PN4.LocalCapData028
import PN4.LocalCapData029
import PN4.LocalCapData030
import PN4.LocalCapData031
import PN4.LocalCapData032
import PN4.LocalCapData033
import PN4.LocalCapData034
import PN4.LocalCapData035
import PN4.LocalCapData036
import PN4.LocalCapData037
import PN4.LocalCapData038
import PN4.LocalCapData039
import PN4.LocalCapData040
import PN4.LocalCapData041
import PN4.LocalCapData042
import PN4.LocalCapData043
import PN4.LocalCapData044
import PN4.LocalCapData045
import PN4.LocalCapData046
import PN4.LocalCapData047
import PN4.LocalCapData048
import PN4.LocalCapData049
import PN4.LocalCapData050
import PN4.LocalCapData051
import PN4.LocalCapData052
import PN4.LocalCapData053
import PN4.LocalCapData054
import PN4.LocalCapData055
import PN4.LocalCapData056
import PN4.LocalCapData057
import PN4.LocalCapData058
import PN4.LocalCapData059
import PN4.LocalCapData060
import PN4.LocalCapData061
import PN4.LocalCapData062
import PN4.LocalCapData063
import PN4.LocalCapData064
namespace PN4.Local.CapBoxData
open PN4.Certificate PN4.Local.CapBoxes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Checked blocks in the original DFS cap order. -/
def certified : Nat → {L : List Nat // L.all (PN4.Local.PackedCap.check rows) = true}
  | 0 => ⟨block0,ok0⟩
  | 1 => ⟨block1,ok1⟩
  | 2 => ⟨block2,ok2⟩
  | 3 => ⟨block3,ok3⟩
  | 4 => ⟨block4,ok4⟩
  | 5 => ⟨block5,ok5⟩
  | 6 => ⟨block6,ok6⟩
  | 7 => ⟨block7,ok7⟩
  | 8 => ⟨block8,ok8⟩
  | 9 => ⟨block9,ok9⟩
  | 10 => ⟨block10,ok10⟩
  | 11 => ⟨block11,ok11⟩
  | 12 => ⟨block12,ok12⟩
  | 13 => ⟨block13,ok13⟩
  | 14 => ⟨block14,ok14⟩
  | 15 => ⟨block15,ok15⟩
  | 16 => ⟨block16,ok16⟩
  | 17 => ⟨block17,ok17⟩
  | 18 => ⟨block18,ok18⟩
  | 19 => ⟨block19,ok19⟩
  | 20 => ⟨block20,ok20⟩
  | 21 => ⟨block21,ok21⟩
  | 22 => ⟨block22,ok22⟩
  | 23 => ⟨block23,ok23⟩
  | 24 => ⟨block24,ok24⟩
  | 25 => ⟨block25,ok25⟩
  | 26 => ⟨block26,ok26⟩
  | 27 => ⟨block27,ok27⟩
  | 28 => ⟨block28,ok28⟩
  | 29 => ⟨block29,ok29⟩
  | 30 => ⟨block30,ok30⟩
  | 31 => ⟨block31,ok31⟩
  | 32 => ⟨block32,ok32⟩
  | 33 => ⟨block33,ok33⟩
  | 34 => ⟨block34,ok34⟩
  | 35 => ⟨block35,ok35⟩
  | 36 => ⟨block36,ok36⟩
  | 37 => ⟨block37,ok37⟩
  | 38 => ⟨block38,ok38⟩
  | 39 => ⟨block39,ok39⟩
  | 40 => ⟨block40,ok40⟩
  | 41 => ⟨block41,ok41⟩
  | 42 => ⟨block42,ok42⟩
  | 43 => ⟨block43,ok43⟩
  | 44 => ⟨block44,ok44⟩
  | 45 => ⟨block45,ok45⟩
  | 46 => ⟨block46,ok46⟩
  | 47 => ⟨block47,ok47⟩
  | 48 => ⟨block48,ok48⟩
  | 49 => ⟨block49,ok49⟩
  | 50 => ⟨block50,ok50⟩
  | 51 => ⟨block51,ok51⟩
  | 52 => ⟨block52,ok52⟩
  | 53 => ⟨block53,ok53⟩
  | 54 => ⟨block54,ok54⟩
  | 55 => ⟨block55,ok55⟩
  | 56 => ⟨block56,ok56⟩
  | 57 => ⟨block57,ok57⟩
  | 58 => ⟨block58,ok58⟩
  | 59 => ⟨block59,ok59⟩
  | 60 => ⟨block60,ok60⟩
  | 61 => ⟨block61,ok61⟩
  | 62 => ⟨block62,ok62⟩
  | 63 => ⟨block63,ok63⟩
  | 64 => ⟨block64,ok64⟩
  | _ => ⟨[],rfl⟩
def blocks (i : Fin 65) := (certified i.val).val
theorem all_ok (b : Fin 65) : (blocks b).all (PN4.Local.PackedCap.check rows) = true :=
  (certified b.val).property
theorem count : (List.range 65).foldl (fun n i => n+(certified i).val.length) 0 = 66268 := by decide +kernel
theorem every_cap {b} {p : Nat} (hp : p ∈ blocks b) {x : Fin 8 → ℝ}
    (hx : contains (List.ofFn (packedBox p)) x) :
    0 ≤ 1-overlap (ray (labels (packedRow p))) x ∧ 1-overlap (ray (labels (packedRow p))) x ≤ 1/90 :=
  verified_sound bound_rows (packed_eq rows p ▸ List.all_eq_true.mp (all_ok b) p hp) hx
#print axioms count
#print axioms every_cap
end PN4.Local.CapBoxData
