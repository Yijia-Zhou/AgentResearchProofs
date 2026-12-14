import PN4.Global
import BankGroup000351
namespace PN4.Archive.Merge12238822
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,10240),(0,8192),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,10240),(0,8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(0,8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(0,8192),(0,8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(0,8192),(0,8192),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk11246.safe (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(0,8192),(4096,8192),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk11247.safe PN4.BankArchive.Chunk11248.safe)) (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(0,8192),(0,8192),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk11249.safe PN4.BankArchive.Chunk11250.safe)) (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(0,8192),(0,8192),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(0,8192),(0,8192),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk11251.safe PN4.BankArchive.Chunk11252.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(0,8192),(0,8192),(0,4736),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk11253.safe PN4.BankArchive.Chunk11254.safe))) (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(0,8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(0,8192),(0,8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk11255.safe PN4.BankArchive.Chunk11256.safe) PN4.BankArchive.Chunk11257.safe))
#print axioms safe
end PN4.Archive.Merge12238822
