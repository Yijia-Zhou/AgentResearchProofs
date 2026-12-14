import PN4.Global
import BankGroup000216
namespace PN4.Archive.Merge7559900
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(0,10240),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,10240),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(-16384,-8192),(0,8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(-16384,-8192),(0,8192),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk6917.safe PN4.BankArchive.Chunk6918.safe) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(-16384,-8192),(0,8192),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk6919.safe PN4.BankArchive.Chunk6920.safe)) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(-16384,-8192),(0,8192),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk6921.safe (split_safe (b := [(8192,16384),(0,5120),(0,8192),(0,5120),(-16384,-8192),(0,8192),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk6922.safe PN4.BankArchive.Chunk6923.safe))) PN4.BankArchive.Chunk6924.safe)
#print axioms safe
end PN4.Archive.Merge7559900
