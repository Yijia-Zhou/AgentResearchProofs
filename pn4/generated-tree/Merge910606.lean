import PN4.Global
import Merge910607
import Merge997934
namespace PN4.Archive.Merge910606
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(8192,16384),(-10240,0),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-10240,0),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.Archive.Merge910607.safe PN4.Archive.Merge997934.safe)
#print axioms safe
end PN4.Archive.Merge910606
