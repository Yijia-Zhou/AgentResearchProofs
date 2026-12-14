import PN4.Global
import BankGroup000282
namespace PN4.Archive.Merge9810552
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(-10240,0),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-10240,0),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk9031.safe (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(8192,16384),(-8192,0),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(8192,16384),(-8192,0),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk9032.safe PN4.BankArchive.Chunk9033.safe) PN4.BankArchive.Chunk9034.safe) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(8192,16384),(-8192,0),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(8192,16384),(-8192,0),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk9035.safe PN4.BankArchive.Chunk9036.safe) PN4.BankArchive.Chunk9037.safe)))
#print axioms safe
end PN4.Archive.Merge9810552
