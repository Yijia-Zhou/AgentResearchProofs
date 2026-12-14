import PN4.Global
import BankGroup000193
import BankGroup000194
import Merge6852246
namespace PN4.Archive.Merge6838154
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,16384),(-4736,0),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,16384),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,4096),(0,5120),(-8192,0),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(0,5120),(-8192,0),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(0,5120),(-8192,-4096),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk6199.safe PN4.BankArchive.Chunk6200.safe) PN4.BankArchive.Chunk6201.safe) (split_safe (b := [(4096,8192),(0,5120),(0,4096),(0,5120),(-8192,0),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk6202.safe PN4.BankArchive.Chunk6203.safe)) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(-8192,0),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(-8192,-4096),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk6204.safe (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-8192,-4096),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk6205.safe PN4.BankArchive.Chunk6206.safe)) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(-4096,0),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk6207.safe PN4.BankArchive.Chunk6208.safe))) PN4.Archive.Merge6852246.safe)
#print axioms safe
end PN4.Archive.Merge6838154
