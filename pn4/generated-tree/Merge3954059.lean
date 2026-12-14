import PN4.Global
import Merge3954060
import BankGroup000113
namespace PN4.Archive.Merge3954059
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.Archive.Merge3954060.safe (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,8192),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(0,5120),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk3634.safe PN4.BankArchive.Chunk3635.safe) PN4.BankArchive.Chunk3636.safe) (split_safe (b := [(0,4096),(0,5120),(4096,8192),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk3637.safe PN4.BankArchive.Chunk3638.safe)) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk3639.safe (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk3640.safe PN4.BankArchive.Chunk3641.safe))))
#print axioms safe
end PN4.Archive.Merge3954059
