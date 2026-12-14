import PN4.Global
import BankGroup000301
namespace PN4.Archive.Merge10465433
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(8192,16384),(0,10240),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(0,10240),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(0,5120),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk9657.safe PN4.BankArchive.Chunk9658.safe) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(5120,10240),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk9659.safe PN4.BankArchive.Chunk9660.safe))
#print axioms safe
end PN4.Archive.Merge10465433
