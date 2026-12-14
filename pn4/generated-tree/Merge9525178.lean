import PN4.Global
import BankGroup000273
import BankGroup000274
namespace PN4.Archive.Merge9525178
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(8192,16384),(-10240,0),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-10240,0),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(8192,16384),(-16384,-8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk8765.safe PN4.BankArchive.Chunk8766.safe) PN4.BankArchive.Chunk8767.safe) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-5120,0),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-5120,0),(8192,16384),(-16384,-8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk8768.safe PN4.BankArchive.Chunk8769.safe) PN4.BankArchive.Chunk8770.safe))
#print axioms safe
end PN4.Archive.Merge9525178
