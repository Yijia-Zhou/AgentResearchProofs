import PN4.Global
import Merge4150188
import Merge4248093
namespace PN4.Archive.Merge4150187
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-16384,-8192),(0,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-16384,-8192),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.Archive.Merge4150188.safe PN4.Archive.Merge4248093.safe)
#print axioms safe
end PN4.Archive.Merge4150187
