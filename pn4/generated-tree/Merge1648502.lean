import PN4.Global
import Merge1648503
import Merge1819128
namespace PN4.Archive.Merge1648502
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.Archive.Merge1648503.safe PN4.Archive.Merge1819128.safe)
#print axioms safe
end PN4.Archive.Merge1648502
