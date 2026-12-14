import PN4.Global
import Merge1648505
import BankGroup000049
import BankGroup000050
namespace PN4.Archive.Merge1648504
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.Archive.Merge1648505.safe (split_safe (b := [(12288,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk1597.safe (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-16384,-12288),(-4736,0),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk1598.safe (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-16384,-12288),(-2368,0),(-4736,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk1599.safe PN4.BankArchive.Chunk1600.safe)) PN4.BankArchive.Chunk1601.safe) (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-4096,0),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk1602.safe PN4.BankArchive.Chunk1603.safe))))
#print axioms safe
end PN4.Archive.Merge1648504
