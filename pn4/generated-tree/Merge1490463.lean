import PN4.Global
import BankGroup000042
namespace PN4.Archive.Merge1490463
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk1351.safe (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk1352.safe PN4.BankArchive.Chunk1353.safe) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk1354.safe PN4.BankArchive.Chunk1355.safe)) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk1356.safe PN4.BankArchive.Chunk1357.safe) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk1358.safe PN4.BankArchive.Chunk1359.safe))))
#print axioms safe
end PN4.Archive.Merge1490463
