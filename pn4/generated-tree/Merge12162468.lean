import PN4.Global
import BankGroup000349
namespace PN4.Archive.Merge12162468
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-10240,0),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,0),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(0,8192),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,16384),(-10240,-5120),(0,8192),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk11188.safe PN4.BankArchive.Chunk11189.safe) PN4.BankArchive.Chunk11190.safe) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(0,8192),(8192,16384),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk11191.safe PN4.BankArchive.Chunk11192.safe)) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(0,8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(0,8192),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(0,8192),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk11193.safe PN4.BankArchive.Chunk11194.safe) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(0,8192),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk11195.safe PN4.BankArchive.Chunk11196.safe)) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(0,8192),(8192,16384),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk11197.safe PN4.BankArchive.Chunk11198.safe)))
#print axioms safe
end PN4.Archive.Merge12162468
