import PN4.Global
import BankGroup000315
import BankGroup000316
import Merge10999590
namespace PN4.Archive.Merge10989168
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(-10240,0),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,0),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(0,8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(0,8192),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10104.safe PN4.BankArchive.Chunk10105.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(0,8192),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10106.safe (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(4096,8192),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk10107.safe (split_safe (b := [(0,8192),(0,5120),(4096,8192),(-10240,-5120),(8192,16384),(4096,8192),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk10108.safe PN4.BankArchive.Chunk10109.safe)))) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(0,8192),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk10110.safe (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(0,8192),(0,4736),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10111.safe PN4.BankArchive.Chunk10112.safe))) PN4.Archive.Merge10999590.safe)
#print axioms safe
end PN4.Archive.Merge10989168
