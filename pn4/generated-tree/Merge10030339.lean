import PN4.Global
import Merge10030340
import BankGroup000290
import BankGroup000291
namespace PN4.Archive.Merge10030339
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (2:Fin 8) PN4.Archive.Merge10030340.safe (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(8192,16384),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk9308.safe PN4.BankArchive.Chunk9309.safe) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(8192,16384),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk9310.safe PN4.BankArchive.Chunk9311.safe)) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(8192,16384),(-16384,-8192),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(8192,16384),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk9312.safe PN4.BankArchive.Chunk9313.safe) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(0,5120),(8192,16384),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk9314.safe PN4.BankArchive.Chunk9315.safe))))
#print axioms safe
end PN4.Archive.Merge10030339
