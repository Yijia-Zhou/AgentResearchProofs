import PN4.Global
import BankGroup000041
import BankGroup000042
namespace PN4.Archive.Merge1477874
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(-10240,0),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-10240,0),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk1342.safe (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk1343.safe PN4.BankArchive.Chunk1344.safe) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk1345.safe PN4.BankArchive.Chunk1346.safe)) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk1347.safe PN4.BankArchive.Chunk1348.safe) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(-8192,0),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk1349.safe PN4.BankArchive.Chunk1350.safe))))
#print axioms safe
end PN4.Archive.Merge1477874
