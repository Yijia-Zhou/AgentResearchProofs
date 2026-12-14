import PN4.LogGridSpec
import PN4.LogGridLookup
namespace PN4.LogGrid
set_option maxHeartbeats 0
set_option maxRecDepth 100000
attribute [local irreducible] blockCheck
private theorem G0 (j : Fin 16) : blockCheck (1+2048*(0+j.val)) (group0 j.val) = true := by
  fin_cases j
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
private theorem G1 (j : Fin 16) : blockCheck (1+2048*(16+j.val)) (group1 j.val) = true := by
  fin_cases j
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
private theorem G2 (j : Fin 16) : blockCheck (1+2048*(32+j.val)) (group2 j.val) = true := by
  fin_cases j
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
private theorem G3 (j : Fin 16) : blockCheck (1+2048*(48+j.val)) (group3 j.val) = true := by
  fin_cases j
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
private theorem G4 (j : Fin 16) : blockCheck (1+2048*(64+j.val)) (group4 j.val) = true := by
  fin_cases j
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
private theorem G5 (j : Fin 16) : blockCheck (1+2048*(80+j.val)) (group5 j.val) = true := by
  fin_cases j
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87
  · exact check88
  · exact check89
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
  · exact check95
private theorem G6 (j : Fin 16) : blockCheck (1+2048*(96+j.val)) (group6 j.val) = true := by
  fin_cases j
  · exact check96
  · exact check97
  · exact check98
  · exact check99
  · exact check100
  · exact check101
  · exact check102
  · exact check103
  · exact check104
  · exact check105
  · exact check106
  · exact check107
  · exact check108
  · exact check109
  · exact check110
  · exact check111
private theorem G7 (j : Fin 16) : blockCheck (1+2048*(112+j.val)) (group7 j.val) = true := by
  fin_cases j
  · exact check112
  · exact check113
  · exact check114
  · exact check115
  · exact check116
  · exact check117
  · exact check118
  · exact check119
  · exact check120
  · exact check121
  · exact check122
  · exact check123
  · exact check124
  · exact check125
  · exact check126
  · exact check127
private theorem group_ok (g : Fin 8) (j : Fin 16) : blockCheck (1+2048*(16*g.val+j.val)) (group g.val j.val) = true := by
  fin_cases g
  · exact G0 j
  · exact G1 j
  · exact G2 j
  · exact G3 j
  · exact G4 j
  · exact G5 j
  · exact G6 j
  · exact G7 j
attribute [local irreducible] group PN4.Certificate.logCalibrated
/-- One-based lookup of the exact full independent log table. -/
theorem lookup_calibrated (ix : Nat) (lo : 1 ≤ ix) (hi : ix ≤ 262144) :
    PN4.Certificate.logCalibrated ⟨ix,lookup ix⟩ = true := by
  exact calibrated_of_blocks group group_ok ix lo hi
#print axioms lookup_calibrated
end PN4.LogGrid

