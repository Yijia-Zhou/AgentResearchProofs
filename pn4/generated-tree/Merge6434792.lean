import PN4.Global
import BankGroup000182
namespace PN4.Archive.Merge6434792
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-10240,0),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,0),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk5829.safe PN4.BankArchive.Chunk5830.safe) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk5831.safe (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-4096,0),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk5832.safe PN4.BankArchive.Chunk5833.safe)) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk5834.safe PN4.BankArchive.Chunk5835.safe)) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(8192,16384),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(8192,16384),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk5836.safe PN4.BankArchive.Chunk5837.safe) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(8192,16384),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk5838.safe PN4.BankArchive.Chunk5839.safe))))
#print axioms safe
end PN4.Archive.Merge6434792
