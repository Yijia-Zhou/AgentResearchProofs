import PN4.EqualityTable

namespace PN4.Equality
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem block0 : ∀ p l d n, Agreement (0,p,l) d n := by decide +kernel
private theorem block1 : ∀ p l d n, Agreement (1,p,l) d n := by decide +kernel
private theorem block2 : ∀ p l d n, Agreement (2,p,l) d n := by decide +kernel
private theorem block3 : ∀ p l d n, Agreement (3,p,l) d n := by decide +kernel
private theorem block4 : ∀ p l d n, Agreement (4,p,l) d n := by decide +kernel
private theorem block5 : ∀ p l d n, Agreement (5,p,l) d n := by decide +kernel

theorem all_agree (i : Label) : ∀ d n, Agreement i d n := by
  rcases i with ⟨b,p,l⟩
  fin_cases b
  · exact block0 p l
  · exact block1 p l
  · exact block2 p l
  · exact block3 p l
  · exact block4 p l
  · exact block5 p l

end PN4.Equality
