import PN4.Global
import Merge1819130
import BankGroup000054
namespace PN4.Archive.Merge1819129
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.Archive.Merge1819130.safe (split_safe (b := [(12288,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk1749.safe (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk1750.safe PN4.BankArchive.Chunk1751.safe) PN4.BankArchive.Chunk1752.safe) (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-4096,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-4096,0),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk1753.safe PN4.BankArchive.Chunk1754.safe) PN4.BankArchive.Chunk1755.safe))))
#print axioms safe
end PN4.Archive.Merge1819129
