import PN4.Global
import BankGroup000066
namespace PN4.Archive.Merge2334571
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(8192,16384),(-10240,0),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-10240,0),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-10240,-5120),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-10240,-5120),(-16384,-8192),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk2134.safe PN4.BankArchive.Chunk2135.safe) PN4.BankArchive.Chunk2136.safe) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-5120,0),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(-5120,0),(-16384,-8192),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk2137.safe PN4.BankArchive.Chunk2138.safe) PN4.BankArchive.Chunk2139.safe))
#print axioms safe
end PN4.Archive.Merge2334571
