import PN4.Global
import Merge3091250
import BankGroup000090
namespace PN4.Archive.Merge3091249
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.Archive.Merge3091250.safe (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,0),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,-4096),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,-2560),(-8192,-4096),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk2899.safe PN4.BankArchive.Chunk2900.safe) PN4.BankArchive.Chunk2901.safe) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-4096,0),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,-2560),(-4096,0),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk2902.safe PN4.BankArchive.Chunk2903.safe) PN4.BankArchive.Chunk2904.safe)))
#print axioms safe
end PN4.Archive.Merge3091249
