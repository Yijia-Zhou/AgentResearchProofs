import PN4.Global
import BankGroup000376
import BankGroup000377
namespace PN4.Archive.Merge13067108
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(0,10240),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,10240),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk12061.safe PN4.BankArchive.Chunk12062.safe) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk12063.safe PN4.BankArchive.Chunk12064.safe)) PN4.BankArchive.Chunk12065.safe)
#print axioms safe
end PN4.Archive.Merge13067108
