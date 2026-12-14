import PN4.Global
import BankGroup000146
import BankGroup000147
namespace PN4.Archive.Merge5204794
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(0,10240),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(0,10240),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk4701.safe (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(0,5120),(-12288,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(0,5120),(-12288,-8192),(-16384,-8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk4702.safe PN4.BankArchive.Chunk4703.safe) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(0,5120),(-12288,-8192),(-16384,-8192),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk4704.safe PN4.BankArchive.Chunk4705.safe))) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(5120,10240),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk4706.safe PN4.BankArchive.Chunk4707.safe))
#print axioms safe
end PN4.Archive.Merge5204794
