import PN4.Global
import BankGroup000164
namespace PN4.Archive.Merge5841350
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(8192,16384),(-10240,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-10240,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk5269.safe (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(-16384,-8192),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk5270.safe PN4.BankArchive.Chunk5271.safe)) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-5120,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-5120,0),(-16384,-8192),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk5272.safe PN4.BankArchive.Chunk5273.safe) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(-5120,0),(-16384,-8192),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk5274.safe PN4.BankArchive.Chunk5275.safe)))
#print axioms safe
end PN4.Archive.Merge5841350
