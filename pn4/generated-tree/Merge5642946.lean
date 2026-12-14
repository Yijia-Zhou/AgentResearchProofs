import PN4.Global
import BankGroup000158
namespace PN4.Archive.Merge5642946
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(-10240,0),(-8192,0),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,0),(-8192,0),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(-8192,0),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk5076.safe PN4.BankArchive.Chunk5077.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(0,8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(0,8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk5078.safe PN4.BankArchive.Chunk5079.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(0,8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk5080.safe PN4.BankArchive.Chunk5081.safe)) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(0,8192),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(0,8192),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk5082.safe PN4.BankArchive.Chunk5083.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(-8192,0),(0,8192),(0,4736),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk5084.safe PN4.BankArchive.Chunk5085.safe))))
#print axioms safe
end PN4.Archive.Merge5642946
