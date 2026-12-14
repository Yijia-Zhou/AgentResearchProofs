import PN4.Global
import Merge4051703
import BankGroup000116
namespace PN4.Archive.Merge4051702
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.Archive.Merge4051703.safe (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,8192),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(0,4096),(0,5120),(0,4096),(0,5120),(-8192,-4096),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk3725.safe PN4.BankArchive.Chunk3726.safe) PN4.BankArchive.Chunk3727.safe) (split_safe (b := [(0,4096),(0,5120),(4096,8192),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk3728.safe PN4.BankArchive.Chunk3729.safe)) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk3730.safe (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-8192,0),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(4096,8192),(0,5120),(4096,8192),(0,5120),(-8192,-4096),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk3731.safe PN4.BankArchive.Chunk3732.safe) PN4.BankArchive.Chunk3733.safe))))
#print axioms safe
end PN4.Archive.Merge4051702
