import PN4.Global
import Merge5668417
import Merge5743520
namespace PN4.Archive.Merge5668416
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.Archive.Merge5668417.safe PN4.Archive.Merge5743520.safe)
#print axioms safe
end PN4.Archive.Merge5668416
