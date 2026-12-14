import PN4.Global
import Merge2098070
import Merge2197149
namespace PN4.Archive.Merge2098069
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.Archive.Merge2098070.safe PN4.Archive.Merge2197149.safe)
#print axioms safe
end PN4.Archive.Merge2098069
