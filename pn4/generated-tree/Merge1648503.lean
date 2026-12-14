import PN4.Global
import Merge1648504
import Merge1733515
namespace PN4.Archive.Merge1648503
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.Archive.Merge1648504.safe PN4.Archive.Merge1733515.safe)
#print axioms safe
end PN4.Archive.Merge1648503
