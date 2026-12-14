import PN4.Global
import BankGroup000349
import BankGroup000350
namespace PN4.Archive.Merge12177785
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(8192,16384),(-10240,0),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-10240,0),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-10240,-5120),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-10240,-5120),(0,8192),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-10240,-5120),(0,8192),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk11199.safe PN4.BankArchive.Chunk11200.safe) PN4.BankArchive.Chunk11201.safe) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-10240,-5120),(0,8192),(8192,16384),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk11202.safe PN4.BankArchive.Chunk11203.safe)) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-5120,0),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-5120,0),(0,8192),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk11204.safe PN4.BankArchive.Chunk11205.safe) PN4.BankArchive.Chunk11206.safe))
#print axioms safe
end PN4.Archive.Merge12177785
