import PN4.Global
import Merge11159349
import Merge11272396
namespace PN4.Archive.Merge11159348
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(-5120,0),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.Archive.Merge11159349.safe PN4.Archive.Merge11272396.safe)
#print axioms safe
end PN4.Archive.Merge11159348
