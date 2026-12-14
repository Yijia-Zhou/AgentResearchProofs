import PN4.Global
import Merge175867
import BankGroup000009
import BankGroup000010
namespace PN4.Archive.Merge175866
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.Archive.Merge175867.safe (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,4096),(-5120,0),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(-5120,0),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk311.safe PN4.BankArchive.Chunk312.safe) PN4.BankArchive.Chunk313.safe) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk314.safe (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk315.safe (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-12288,-8192),(-4736,0),(-2368,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk316.safe PN4.BankArchive.Chunk317.safe)))) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-4096,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,8192),(-5120,0),(-4096,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk318.safe PN4.BankArchive.Chunk319.safe) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(-5120,0),(-4096,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk320.safe (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(-5120,0),(-4096,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk321.safe PN4.BankArchive.Chunk322.safe)))))
#print axioms safe
end PN4.Archive.Merge175866
