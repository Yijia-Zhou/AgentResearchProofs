import PN4.Global
import Merge3562968
import Merge3659841
namespace PN4.Archive.Merge3562967
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(8192,16384),(-5120,0),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-5120,0),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.Archive.Merge3562968.safe PN4.Archive.Merge3659841.safe)
#print axioms safe
end PN4.Archive.Merge3562967
