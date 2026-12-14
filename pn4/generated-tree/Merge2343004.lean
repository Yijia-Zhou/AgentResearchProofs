import PN4.Global
import Merge2343005
import Merge2492736
namespace PN4.Archive.Merge2343004
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-16384,-8192),(-4736,0),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-16384,-8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.Archive.Merge2343005.safe PN4.Archive.Merge2492736.safe)
#print axioms safe
end PN4.Archive.Merge2343004
