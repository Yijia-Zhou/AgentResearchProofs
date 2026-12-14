import PN4.Global
import Merge6602799
import Merge6723858
namespace PN4.Archive.Merge6602798
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,16384),(-4736,4736),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.Archive.Merge6602799.safe PN4.Archive.Merge6723858.safe)
#print axioms safe
end PN4.Archive.Merge6602798
