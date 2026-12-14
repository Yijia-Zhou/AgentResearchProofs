import PN4.Global
import Merge4150189
import BankGroup000119
namespace PN4.Archive.Merge4150188
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.Archive.Merge4150189.safe (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,8192),(0,5120),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,8192),(0,5120),(-8192,-4096),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(0,5120),(-8192,-4096),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk3815.safe PN4.BankArchive.Chunk3816.safe) PN4.BankArchive.Chunk3817.safe) (split_safe (b := [(0,4096),(0,5120),(0,8192),(0,5120),(-4096,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk3818.safe PN4.BankArchive.Chunk3819.safe)) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(-8192,-4096),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk3820.safe (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-8192,-4096),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk3821.safe PN4.BankArchive.Chunk3822.safe)) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(-4096,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk3823.safe PN4.BankArchive.Chunk3824.safe))))
#print axioms safe
end PN4.Archive.Merge4150188
