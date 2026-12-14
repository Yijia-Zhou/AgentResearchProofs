import PN4.Global
import BankGroup000259
import BankGroup000260
namespace PN4.Archive.Merge9108554
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(-10240,0),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,0),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(0,8192),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk8313.safe PN4.BankArchive.Chunk8314.safe) PN4.BankArchive.Chunk8315.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(0,8192),(-8192,0),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(0,8192),(-8192,0),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk8316.safe PN4.BankArchive.Chunk8317.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(0,8192),(-8192,0),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk8318.safe PN4.BankArchive.Chunk8319.safe)) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(0,8192),(-8192,0),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(0,8192),(-8192,0),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk8320.safe PN4.BankArchive.Chunk8321.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(0,8192),(-8192,0),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk8322.safe PN4.BankArchive.Chunk8323.safe))))
#print axioms safe
end PN4.Archive.Merge9108554
