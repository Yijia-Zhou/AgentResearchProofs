import PN4.Global
import Merge9306300
import Merge9421375
namespace PN4.Archive.Merge9306299
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.Archive.Merge9306300.safe PN4.Archive.Merge9421375.safe)
#print axioms safe
end PN4.Archive.Merge9306299
