import PN4.Global
import BankGroup000310
namespace PN4.Archive.Merge10773250
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(0,10240),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,10240),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,4096),(0,5120),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,4096),(0,5120),(8192,16384),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk9938.safe PN4.BankArchive.Chunk9939.safe) (split_safe (b := [(8192,16384),(0,5120),(0,4096),(0,5120),(8192,16384),(-8192,0),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk9940.safe PN4.BankArchive.Chunk9941.safe)) (split_safe (b := [(8192,16384),(0,5120),(4096,8192),(0,5120),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk9942.safe PN4.BankArchive.Chunk9943.safe)) PN4.BankArchive.Chunk9944.safe)
#print axioms safe
end PN4.Archive.Merge10773250
