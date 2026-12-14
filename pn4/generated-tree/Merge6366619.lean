import PN4.Global
import BankGroup000180
namespace PN4.Archive.Merge6366619
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk5775.safe (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-8192,0),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk5776.safe PN4.BankArchive.Chunk5777.safe) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-8192,0),(8192,16384),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk5778.safe PN4.BankArchive.Chunk5779.safe)) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-8192,0),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-8192,0),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk5780.safe PN4.BankArchive.Chunk5781.safe) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-8192,0),(8192,16384),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk5782.safe PN4.BankArchive.Chunk5783.safe))))
#print axioms safe
end PN4.Archive.Merge6366619
