import PN4.Global
import Merge12395826
import BankGroup000359
namespace PN4.Archive.Merge12395825
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (0:Fin 8) PN4.Archive.Merge12395826.safe (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk11507.safe PN4.BankArchive.Chunk11508.safe) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk11509.safe PN4.BankArchive.Chunk11510.safe)) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk11511.safe PN4.BankArchive.Chunk11512.safe) (split_safe (b := [(4096,8192),(0,5120),(0,8192),(0,5120),(8192,16384),(8192,16384),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk11513.safe PN4.BankArchive.Chunk11514.safe))))
#print axioms safe
end PN4.Archive.Merge12395825
