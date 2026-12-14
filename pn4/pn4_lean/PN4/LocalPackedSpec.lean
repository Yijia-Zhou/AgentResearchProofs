import PN4.LocalCapFast
import PN4.LocalPackedCore

namespace PN4.Local.CapBoxes

theorem packed_eq (rows : PackedCap.Table) (p : Nat) : PackedCap.check rows p = verify rows p := by
  unfold PackedCap.check verify fast
  change decide _ = decide _
  congr 1
  simp only [packedU,packedH,packedRow,packedBox,PackedCap.atBox,field,PackedCap.field,
    mainSq,widthSq,minSq,lowerI,R,Im,err,sums,diffs,mins,xx,yy,Fin.sum_univ_succ]
  norm_num [Int.natCast_natAbs]
  <;> ring_nf

end PN4.Local.CapBoxes

