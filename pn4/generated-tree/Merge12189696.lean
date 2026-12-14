import PN4.Global
import BankGroup000350
namespace PN4.Archive.Merge12189696
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-10240,0),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,0),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(8192,16384),(0,8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk11207.safe PN4.BankArchive.Chunk11208.safe) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(8192,16384),(0,8192),(0,4736),(-4736,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk11209.safe PN4.BankArchive.Chunk11210.safe)) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk11211.safe PN4.BankArchive.Chunk11212.safe))
#print axioms safe
end PN4.Archive.Merge12189696
