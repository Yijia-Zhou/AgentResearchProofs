import PN4.Global
import Merge3234869
import Merge3373946
namespace PN4.Archive.Merge3234868
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.Archive.Merge3234869.safe PN4.Archive.Merge3373946.safe)
#print axioms safe
end PN4.Archive.Merge3234868
