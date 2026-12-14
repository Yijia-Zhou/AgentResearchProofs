import PN4.Global
import Merge11395680
import Merge11513433
namespace PN4.Archive.Merge11395679
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(0,8192),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(0,8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.Archive.Merge11395680.safe PN4.Archive.Merge11513433.safe)
#print axioms safe
end PN4.Archive.Merge11395679
