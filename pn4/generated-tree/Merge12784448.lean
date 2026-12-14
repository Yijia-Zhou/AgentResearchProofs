import PN4.Global
import BankGroup000368
namespace PN4.Archive.Merge12784448
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(8192,16384),(0,10240),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,10240),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,5120),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,5120),(8192,16384),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(0,4096),(0,5120),(8192,16384),(0,5120),(8192,16384),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk11797.safe PN4.BankArchive.Chunk11798.safe) PN4.BankArchive.Chunk11799.safe) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,5120),(8192,16384),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,5120),(8192,16384),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk11800.safe PN4.BankArchive.Chunk11801.safe) PN4.BankArchive.Chunk11802.safe)) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(5120,10240),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(5120,10240),(8192,16384),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk11803.safe PN4.BankArchive.Chunk11804.safe) PN4.BankArchive.Chunk11805.safe))
#print axioms safe
end PN4.Archive.Merge12784448
