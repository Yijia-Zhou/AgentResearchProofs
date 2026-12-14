import PN4.Global
import BankGroup000266
import BankGroup000267
namespace PN4.Archive.Merge9300947
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(8192,16384),(-10240,0),(0,8192),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(-10240,0),(0,8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(-10240,-5120),(0,8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk8541.safe PN4.BankArchive.Chunk8542.safe) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(-5120,0),(0,8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk8543.safe PN4.BankArchive.Chunk8544.safe))
#print axioms safe
end PN4.Archive.Merge9300947
