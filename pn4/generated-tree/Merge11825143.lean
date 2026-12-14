import PN4.Global
import Merge11825144
import Merge11928897
namespace PN4.Archive.Merge11825143
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(0,8192),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(0,8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.Archive.Merge11825144.safe PN4.Archive.Merge11928897.safe)
#print axioms safe
end PN4.Archive.Merge11825143
