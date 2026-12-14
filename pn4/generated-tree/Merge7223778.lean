import PN4.Global
import Merge7223779
import Merge7343452
namespace PN4.Archive.Merge7223778
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(8192,16384),(5120,10240),(-8192,0),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(8192,16384),(5120,10240),(-8192,0),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.Archive.Merge7223779.safe PN4.Archive.Merge7343452.safe)
#print axioms safe
end PN4.Archive.Merge7223778
