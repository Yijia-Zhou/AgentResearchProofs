import PN4.Global
import Merge7831796
import Merge7955605
namespace PN4.Archive.Merge7831795
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.Archive.Merge7831796.safe PN4.Archive.Merge7955605.safe)
#print axioms safe
end PN4.Archive.Merge7831795
