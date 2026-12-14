import PN4.Global
import Merge2951133
import BankGroup000086
namespace PN4.Archive.Merge2951132
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.Archive.Merge2951133.safe (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk2774.safe (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,-4096),(-12288,-8192),(-4736,0),(-2368,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk2775.safe PN4.BankArchive.Chunk2776.safe)) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-4096,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk2777.safe (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-4096,0),(-12288,-8192),(-4736,0),(-2368,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk2778.safe PN4.BankArchive.Chunk2779.safe))))
#print axioms safe
end PN4.Archive.Merge2951132
