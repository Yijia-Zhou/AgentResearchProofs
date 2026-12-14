import PN4.Global
import BankGroup000379
namespace PN4.Archive.Merge13146963
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(8192,16384),(0,10240),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(0,10240),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(0,5120),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(0,5120),(0,8192),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk12133.safe PN4.BankArchive.Chunk12134.safe) PN4.BankArchive.Chunk12135.safe) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(5120,10240),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(5120,10240),(0,8192),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(5120,10240),(0,8192),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk12136.safe PN4.BankArchive.Chunk12137.safe) PN4.BankArchive.Chunk12138.safe) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(5120,10240),(0,8192),(8192,16384),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk12139.safe PN4.BankArchive.Chunk12140.safe)))
#print axioms safe
end PN4.Archive.Merge13146963
