import PN4.Global
import BankGroup000190
import Merge6736974
namespace PN4.Archive.Merge6723858
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,16384),(0,4736),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,4096),(0,5120),(-8192,0),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,4096),(0,5120),(-8192,-4096),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(0,5120),(-8192,-4096),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk6090.safe PN4.BankArchive.Chunk6091.safe) PN4.BankArchive.Chunk6092.safe) (split_safe (b := [(0,8192),(0,5120),(0,4096),(0,5120),(-4096,0),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk6093.safe PN4.BankArchive.Chunk6094.safe)) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(-8192,0),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(0,4096),(0,5120),(4096,8192),(0,5120),(-8192,0),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk6095.safe PN4.BankArchive.Chunk6096.safe) (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-8192,0),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-8192,-4096),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-8192,-4096),(8192,12288),(0,2368),(-4736,0)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk6097.safe PN4.BankArchive.Chunk6098.safe) PN4.BankArchive.Chunk6099.safe) PN4.BankArchive.Chunk6100.safe))) PN4.Archive.Merge6736974.safe)
#print axioms safe
end PN4.Archive.Merge6723858
