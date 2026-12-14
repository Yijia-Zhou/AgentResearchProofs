import PN4.Global
import BankGroup000186
import BankGroup000187
import Merge6618851
namespace PN4.Archive.Merge6602799
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(0,5120),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(0,5120),(-8192,-4096),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk5981.safe PN4.BankArchive.Chunk5982.safe) PN4.BankArchive.Chunk5983.safe) (split_safe (b := [(0,4096),(0,5120),(4096,8192),(0,5120),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk5984.safe PN4.BankArchive.Chunk5985.safe)) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(4096,8192),(0,5120),(0,4096),(0,5120),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk5986.safe PN4.BankArchive.Chunk5987.safe) (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-8192,-4096),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (1:Fin 8) (split_safe (b := [(4096,8192),(0,2560),(4096,8192),(0,5120),(-8192,-4096),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk5988.safe PN4.BankArchive.Chunk5989.safe) PN4.BankArchive.Chunk5990.safe) (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-4096,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk5991.safe PN4.BankArchive.Chunk5992.safe)))) PN4.Archive.Merge6618851.safe)
#print axioms safe
end PN4.Archive.Merge6602799
