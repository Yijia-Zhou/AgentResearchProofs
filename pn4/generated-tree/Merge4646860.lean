import PN4.Global
import Merge4646861
import Merge4725244
namespace PN4.Archive.Merge4646860
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(8192,16384),(0,10240),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,10240),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.Archive.Merge4646861.safe PN4.Archive.Merge4725244.safe)
#print axioms safe
end PN4.Archive.Merge4646860
