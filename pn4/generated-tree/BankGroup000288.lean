import CrossFrames4165632
import CrossFrames4167680
import CrossFrames4169728
import CrossFrames4171776
import CrossFrames4173824
import DomainBlock00391
import DomainBlock00392
import DomainBlock00393
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData053
import PN4.LocalCapData054
namespace PN4.BankArchive.Chunk9216
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10048464; DFS class starts [4167648, 801470, 55193]; lengths [40, 58, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(2560,5120),(12288,16384),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391970252803677216650992188578281036970875568512843776
private noncomputable def shape : Shape := (BankGlue.unpackShape 195 0x672940951697988169798892940513692989389136929893895169298698169298698972940513792989389137929893895179298298179298298929405132967887818893298913296788788932989512973896838929389129638978389296889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4167424.mids PN4.CrossLeaf.Archive.CrossStrict4167424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4167424.numeric) 224 32) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4167680.mids PN4.CrossLeaf.Archive.CrossStrict4167680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4167680.numeric) 0 8))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 702 58)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9216
namespace PN4.BankArchive.Chunk9217
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10048659; DFS class starts [4167688, 801528, 55193]; lengths [45, 70, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,5120),(12288,16384),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391970252803677216650789364482244520987223031495540736
private noncomputable def shape : Shape := (BankGlue.unpackShape 229 0x3267909451692709839989169278399899709451792680988912796809879899094512670980938970938909389678878098912673993098970980938967887809899670945889094518918997094518918990945126888912688899629740958894095889297409588945091298909129899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4167680.mids PN4.CrossLeaf.Archive.CrossStrict4167680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4167680.numeric) 8 45)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 760 70)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9217
namespace PN4.BankArchive.Chunk9218
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10048889; DFS class starts [4167733, 801598, 55193]; lengths [273, 113, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(0,5120),(8192,16384),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067125480428228301986079956981941636949445535355392000
private noncomputable def shape : Shape := (BankGlue.unpackShape 771 0x417630295947981882959488029594188188295948830259479138838879130880883885947918817988259479388793884598598290594781881782988594788788630259469718813888691308878838788594169388698169388825946938869381885941881880295941688816829882959468188168883205947136886808836886886138838813088088308829813706888068288688760880298860298802982987320888298326888629829859437868876886818837188188718816886880594137828878288278388813208882786888238884593188178885913888290594172982982981297868829859417389688788172982982987632904598598488290459859848832059479188791288845985980459859845988290459859845985986320594169788698169288859469818804598598459859829405985980598598320594172688862882882788812678878389786882688845917868868859138788288045912888591288845918859829405918859188059188591889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4167680.mids PN4.CrossLeaf.Archive.CrossStrict4167680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4167680.numeric) 53 203) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4167936.mids PN4.CrossLeaf.Archive.CrossStrict4167936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4167936.numeric) 0 70))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 830 113)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9218
namespace PN4.BankArchive.Chunk9219
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10049661; DFS class starts [4168006, 801711, 55193]; lengths [512, 119, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(0,5120),(8192,12288),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391970161458431086894448812805596493827482785557794816
private noncomputable def shape : Shape := (BankGlue.unpackShape 1261 0x1736029548188488294588588204579138688388791386883885791302988068882399879130298829823998547938879381884387983879188054791881792888418817988458858862905481884818845885882904517888179885178298817829884578188798517888178883620456971883188188691783887885691307988780883088298691307988782982788854693883698691884693886938188054169881269888416988169288845188851888204513706888608802888768298608829873288298326888298137680886088208887682986298298732882983268882985130726988268588688782887062982986886029829829058882370880688893078887868813072698826848868878288729068882960880488823078688788930788878688543786887188168868837188108881708868298782984378188718816888327818818817298298298054137887828823888132088827808882388841328827888238881230887868838823888453818838188538128883818862905416888168298841698816829884568188698516888188290541729829829812978688298416298298298129687882984517298298298129829851297882981293892986723993048848804588588488230451697888169885169288816928884569869851881889304588588458884058858805885887230547918817928884791881792888547987984879893045885884588804588588458858823045127389688788278881276886887882688851273896389389388268788812678878389688268884513878828813888513829828821389818893045128881885128881884588588405188188518880518818851888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4167936.mids PN4.CrossLeaf.Archive.CrossStrict4167936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4167936.numeric) 70 186) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4168192.mids PN4.CrossLeaf.Archive.CrossStrict4168192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4168192.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4168448.mids PN4.CrossLeaf.Archive.CrossStrict4168448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4168448.numeric) 0 70)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 943 119)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9219
namespace PN4.BankArchive.Chunk9220
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10050922; DFS class starts [4168518, 801830, 55193]; lengths [281, 128, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(0,5120),(12288,16384),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391970252803677216650789364482244520987212036647702528
private noncomputable def shape : Shape := (BankGlue.unpackShape 817 0x1732690547913029880298820399889417930298829088792399894579381883798791889064518818894517928881279888964588945889629045188188945889290451782988129889451788812988962304516930298802987886923993886913029882982399894531881698813869869899304512698881269888945188890451682988168298894516888188932045130276986598598786882786887887290688829068598688230769868598788930788878688130276986848878688278688788290768868488786882307698688788930788878688945310788828817029882982983201888188129788298904512307888078883882388812308807888388238889451388813888929045129786882981297868829894512978829812982989267399304512698881692888945188188997304517928881279088889452882889930451267838973893896878826878881267887389389687882688894512389828821389818899673048948904894893045889489045889489730458894890458894588930451881889458894051881885889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4168448.mids PN4.CrossLeaf.Archive.CrossStrict4168448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4168448.numeric) 70 186) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4168704.mids PN4.CrossLeaf.Archive.CrossStrict4168704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4168704.numeric) 0 95))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 1062 128)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9220
namespace PN4.BankArchive.Chunk9221
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10051741; DFS class starts [4168799, 801958, 55193]; lengths [448, 369, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,5120),(8192,16384),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870712009266748597389364687867302492985407293112320
private noncomputable def shape : Shape := (BankGlue.unpackShape 1633 0x4137625904179329609896298979329829817932965909896295989792399368968847912399038882399879120659839939906883882039980880594179238887928817926388968979238885941792887981792088879829590941798817928886259041376250884808850884808829580986250488840880138888508848088250884808850880887629584882958862954884808829584883726584889658886254884809858098258488588762982986295882981376259047918894895904894892959098659204135978859832888941597882889041288894188925904618899489590489489762959048948929590986592904188948959290489489327659094899659094895909489765909859865909859098729659886295918929598417623088903888239938862305888903883883208808829872368996882630889389638838817206593489939935968990635985983883688688625903489938905934894893882590348993890359859838827603598938939960359489935989305988976038880886038838803888590417263088838868826305888588308886388388276886388878688127635908859835985986359014898859088359088598763883886308859838827368868863598838878688412763888638838878688278688788127063888388603883880388870883088688270886388878825904163792958879298963297987829891637929590987959298963297987298298946173983298298239978896172399088239903888273993997889590416279388798926898162793598879892638898412678898288126788968926898762959401793897981792988017932989798179298798295940917988091798862959401372986298893298917298629829829801329786889329891297688688297882959401637989963899167889689016379899368991629892983276590941792889179239989965909412738963898786889127309896309893897688688959409126399989091263999689976459098590984590985909864590912889590912788894590918959091897629459098590982945909859098629459091298959091298929459098590989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4168704.mids PN4.CrossLeaf.Archive.CrossStrict4168704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4168704.numeric) 95 161) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4168960.mids PN4.CrossLeaf.Archive.CrossStrict4168960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4168960.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4169216.mids PN4.CrossLeaf.Archive.CrossStrict4169216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4169216.numeric) 0 31)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 1190 369)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9221
namespace PN4.BankArchive.Chunk9222
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10053377; DFS class starts [4169247, 802327, 55193]; lengths [132, 136, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,5120),(8192,12288),(-12288,-8192),(0,4736),(-4736,-2368)]
private def inputKey : Nat := 24764442498080980641567270233633808424054023890419045829326686962056192606208
private noncomputable def shape : Shape := (BankGlue.unpackShape 535 0x3260451793296488929689793298298179329486892948689793298298579132960958896294858892399360989688791329640980989296485889329648892968845791203993993088823998791239930888239985791206399399399063883983882039939906888791206399399399036896883882039939903888960451792368988792881792348888792885179236098968968979238881792360989648893689827938884517923888798179238882885179203888827988127938879827988095412888127988288491279882886294501793898179298801793897981798805179329897929817932989389517929879817929829829540917988091796898409188091792988)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4169216.mids PN4.CrossLeaf.Archive.CrossStrict4169216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4169216.numeric) 31 132)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 1559 136)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9222
namespace PN4.BankArchive.Chunk9223
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10053917; DFS class starts [4169379, 802463, 55193]; lengths [188, 44, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(8192,10240),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398509883351849765106435874534275949213745446826033152
private noncomputable def shape : Shape := (BankGlue.unpackShape 463 0x5173264058880579879188588964088058884809862948088294858836240588588051483788838814878388483885188148884058880518812888581882405888056896188958840880588864290882905885884298290588873264098098964888296883264098095884098098648098488296488817342658896088826057918885889605888098462982986295882958843625088858825880886295885298836250148783884838848188048188488051488885882056488985880588588629508808829508883274689650988946588865098098098748688648098488729486882964888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4169216.mids PN4.CrossLeaf.Archive.CrossStrict4169216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4169216.numeric) 163 93) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4169472.mids PN4.CrossLeaf.Archive.CrossStrict4169472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4169472.numeric) 0 95))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 1695 44)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9223
namespace PN4.BankArchive.Chunk9224
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10054381; DFS class starts [4169567, 802507, 55193]; lengths [653, 205, 13]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(10240,12288),(-12288,-10240),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848605239080698190698960116186675133024459595002432869908480
private noncomputable def shape : Shape := (BankGlue.unpackShape 1741 0x1732604579132988388791348298488239985791329689629892399879132964809896294889239936898457918879128885791028882887912064888688068882068888960451798817988517926898817923689887984581885188178288809548848188629450880188850188188017938981788829548098409809863240513764828829864828848288768864829883278688788782981473688836288868873260889688629886320588808829832088829823478876896889738836888517068886048880882786887881407888072688862888278882748848688788051376528824808848829588652088824088018884808852882480884887658298582986529829488582983276584889658480985848876886588829786881732640587985880579aa579879a964058880518817988588409809862945885188108882948588632405188a584818850a1a288a4058188588051a8a51881a82945808851088810389298088324058689588506a96890a6a9405888051881689858829458851881088823764098509809896409588509189091288940985098098973648098488648883640981098948109896148891895170265888688258880625838958825888268868827068886058880887868812706438935889483996389399064358893580128888943893588963488938907648388488643883588588483887688638838827063488939968860348588948389034889807688638887868804512768868878827888127486884863888788278885127638838863588838878688278688812763048884883098863048588488481588830488848588763888638838827388638838878845120888812078888851207888828812076886488878688078882078888294501389812988013298981298850132989389129880132978893298912938929832405613798838896143883798798239989561889610888905613795829879588329829896137929480987929488239937988956107888278889612078488788078882078888904516898162889851627988981627938889268984581885128881268988295408801881884018880136899816888237609458851891798996409512889127888909512786888912709860988788940958189509189091268989937609588098609148588909148897615889588615488488915889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4169472.mids PN4.CrossLeaf.Archive.CrossStrict4169472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4169472.numeric) 95 161) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4169728.mids PN4.CrossLeaf.Archive.CrossStrict4169728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4169728.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4169984.mids PN4.CrossLeaf.Archive.CrossStrict4169984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4169984.numeric) 0 236)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 1739 205)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 921 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9224
namespace PN4.BankArchive.Chunk9225
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10056124; DFS class starts [4170220, 802712, 55206]; lengths [104, 44, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(0,2560),(10240,12288),(-10240,-8192),(0,2368),(-2368,-1184)]
private def inputKey : Nat := 26856453262958156802574777262204762203779420153396177156494075835121567547392
private noncomputable def shape : Shape := (BankGlue.unpackShape 295 0x3264057914388329882399879148388488579148288879148880579132964809892964889239936898791342982968942982968932948829857912048688488048882048888791024868848824888204888896405179288817988518880517923689887928817923488887985178288817828880945885188188629450188808850179389817888017938981882945098809588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4169984.mids PN4.CrossLeaf.Archive.CrossStrict4169984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4169984.numeric) 236 20) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4170240.mids PN4.CrossLeaf.Archive.CrossStrict4170240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4170240.numeric) 0 84))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 1944 44)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9225
namespace PN4.BankArchive.Chunk9226
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10056419; DFS class starts [4170324, 802756, 55206]; lengths [679, 192, 31]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(0,2560),(10240,12288),(-10240,-8192),(0,2368),(-1184,0)]
private def inputKey : Nat := 28948432108232617755158918388830240757761878673675906290947875204126564433920
private noncomputable def shape : Shape := (BankGlue.unpackShape 1803 0x632405147328883628886887326088968862988632058880882983208882984237889788237689609889738836888143786887883762888625888288768865888432888327868878829851407868828807268886288288278688788247887806888480881408807288688278884820788880517324605798798588960a795aa964058880179a79288178588840980918862941881079389788088294810988632405aa548a48aa4051881885880a15aa2588842901588858829103a95298298035889298324056896895880a56a96a9405888015aa258881588842908829103588958808823764098091798996409158890915aa9409809158899376480984886409810989480987648886481298948814376250888588298625048a8088508882508885887629829862958852988376250a7918807988501798880882950988625a0a48a50a12a8801888250a648a906898501689880887629518882958862951038980881088829510888832476588965098858876509809896509128890985098098746886588864851098984858829748688648189851027463898635798798939964358893501a818801a818894389356896899764838848388643883258881588848388276483893996438930588893488973886388388207648389483996438931588894838976488864838948807688648887868810472688688625888288267538985304818889389758853898765888653888388246788389673893893893678887868820476886887638986538985887486886488807488648887868804512478873886388878488278881248786884882488851276348088481883480984886340880125888818848108883048188488481887638886308883882736888368868878812734688608884868864388305888588348088488736888638838823786887883884512048888288124808888512076886483888786880788820788881207488648883880788820888294501329898129880138981298851032978892938903298929810329892938903298929832405614388329884823998961483884838895614808828896148889056132979480987942982982399379889613429829790984798792982399348889561024879878823998207888088961024878848823998204888890451628898168985162793888926898162348888926898451881885126088988162888829450188801888501368998168880136899816888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4170240.mids PN4.CrossLeaf.Archive.CrossStrict4170240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4170240.numeric) 84 172) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4170496.mids PN4.CrossLeaf.Archive.CrossStrict4170496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4170496.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4170752.mids PN4.CrossLeaf.Archive.CrossStrict4170752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4170752.numeric) 0 251)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00391.records PN4.Certificate.Domain.DomainBlock00391.all_ok 1988 60) (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 0 132))
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 934 31)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9226
namespace PN4.BankArchive.Chunk9227
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10058222; DFS class starts [4171003, 802948, 55237]; lengths [41, 35, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(0,2560),(10240,12288),(-10240,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801401503084377726519161087296910002910417870919777140736
private noncomputable def shape : Shape := (BankGlue.unpackShape 151 0x2376409588095179891798996409512488891288909512709809809891209788098940951898095126898916899937609488098609458815889094887648158891488961458858891485889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4170752.mids PN4.CrossLeaf.Archive.CrossStrict4170752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4170752.numeric) 251 5) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4171008.mids PN4.CrossLeaf.Archive.CrossStrict4171008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4171008.numeric) 0 36))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 132 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9227
namespace PN4.BankArchive.Chunk9228
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10058373; DFS class starts [4171044, 802983, 55237]; lengths [393, 88, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,2048),(0,2560),(8192,12288),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398509929023775931697152068399426971597589811208144896
private noncomputable def shape : Shape := (BankGlue.unpackShape 961 0x4517260348893890399399306888608886240389803588938930485888048882048389389308808827603893893996034889389038938973088863088838817320486896890486888294808863240880588804858884298290883024888288429829088273048689896438930889308897308868836088868851720634587985790887910888939936584889906348588584883588588368865888260345108881028882885017828828813888012378893878827868881382982889345885088038889034586895618896018889934858896034581885188120888845885188129883485884858803458858848588384882706348588939936899603458188518812088889348588903458858893488970638838838860314888188388038881270634579885790128888790188893993648588996304501248882881880148883885012378688938788237889813829828801326888296882389832881298845885038880388893045608898560138888960188894858893076458858848588645188851208888210888845885887688648588488706485884886488860458851298812988458858804588588488270634858893993648899603451888512088881208888934858890345885889348897063883883886034884883883088088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4171008.mids PN4.CrossLeaf.Archive.CrossStrict4171008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4171008.numeric) 36 220) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4171264.mids PN4.CrossLeaf.Archive.CrossStrict4171264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4171264.numeric) 0 173))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 167 88)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9228
namespace PN4.BankArchive.Chunk9229
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10059334; DFS class starts [4171437, 803071, 55237]; lengths [332, 7, 0]. -/
def input : Box := [(0,4096),(0,2560),(2048,4096),(0,2560),(8192,12288),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398509929023775931697152070875344829100213318168100864
private noncomputable def shape : Shape := (BankGlue.unpackShape 677 0x04512763088488309886304818848848088308848876388863088838827388638838878812734688608884868863480588848588438830888763888630888388273883688688788512763045885885880588588309858098630451881885128881278888458858188015488488588518814888305488488485885088018887630888388630158888108883088827368868863098838876886881273604588158884818809488645881088848098630451881881527888278885884588158884508808810588588088304588158884858801488848876308883886301488881088830880882376886098876886887868845127308868863088088388738838827388688788123078688788708860888308878823788788388512706388388388306488868860588808873883088688273886388878812307688648887868870688860488808830788878688273883088688788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4171264.mids PN4.CrossLeaf.Archive.CrossStrict4171264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4171264.numeric) 173 83) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4171520.mids PN4.CrossLeaf.Archive.CrossStrict4171520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4171520.numeric) 0 249))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 255 7)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9229
namespace PN4.BankArchive.Chunk9230
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10060011; DFS class starts [4171769, 803078, 55237]; lengths [117, 123, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(8192,12288),(-12288,-8192),(2368,4736),(-2368,0)]
private def inputKey : Nat := 28948400188629917410912461882544814295155002806774728269882940120297109471232
private noncomputable def shape : Shape := (BankGlue.unpackShape 479 0x20451637929480987948298963297987298298916347929829790987948298963297987298298951637929094897929509848896329790982978891632979094897929458809896329790982978894516203993993088788962739908838896130298298408829823993889516270399399039939907398388388962739903993997808896130297948829829078878820739939939930887889045126793889679892678898162793887989267889851627930985887938892638896891627930980987938892638898541263889689288126308878896388926898413268982689823888126308808896388926898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4171520.mids PN4.CrossLeaf.Archive.CrossStrict4171520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4171520.numeric) 249 7) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4171776.mids PN4.CrossLeaf.Archive.CrossStrict4171776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4171776.numeric) 0 110))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 262 123)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9230
namespace PN4.BankArchive.Chunk9231
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10060490; DFS class starts [4171886, 803201, 55237]; lengths [49, 63, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(2560,5120),(8192,12288),(-12288,-8192),(0,4736),(-2368,0)]
private def inputKey : Nat := 28948400188629902546735552486884765532018941133802600134750989939538699239424
private noncomputable def shape : Shape := (BankGlue.unpackShape 223 0x6295041372982989329891329768868893298941729829688298129768863898297884013729829893298912978688298013297868893298912973896389829829405163798993298916379899389516298929816298929850163298993298916298929801632989932989162989298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4171776.mids PN4.CrossLeaf.Archive.CrossStrict4171776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4171776.numeric) 110 49)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 385 63)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9231
namespace PN4.BankArchive.Chunk9232
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10060713; DFS class starts [4171935, 803264, 55237]; lengths [72, 88, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,5120),(8192,12288),(-12288,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020518715393039469533505758220511522159371033652611792896
private noncomputable def shape : Shape := (BankGlue.unpackShape 319 0x3276095417928891792399894179288912793998996094512730989638938978688912730989638938978688951273098963098930989768868891270938963098909870986889094512639998912639998951263999689912639996899760945885884509809850980986094512889128895127888912889094518985189189297640958809588409588509809864509189091890951298918940958809588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4171776.mids PN4.CrossLeaf.Archive.CrossStrict4171776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4171776.numeric) 159 72)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 448 88)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9232
namespace PN4.BankArchive.Chunk9233
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10061035; DFS class starts [4172007, 803352, 55237]; lengths [70, 106, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,5120),(12288,16384),(-12288,-8192),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841943633116256769411914109828732020942844898767412204905971712
private noncomputable def shape : Shape := (BankGlue.unpackShape 351 0x320541793296095948996295909897923993659098965988947913296095489489962909589923993609896889457912063993993990635985983983689688206399399399068887912063993993990635885889368968920639939939906883889054179263098598963889279368887989417923609896098963889279368887989451792068838808827988127906883887908827988929450179329892981792982980137929893891297982989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4171776.mids PN4.CrossLeaf.Archive.CrossStrict4171776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4171776.numeric) 231 25) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4172032.mids PN4.CrossLeaf.Archive.CrossStrict4172032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4172032.numeric) 0 45))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 536 106)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9233
namespace PN4.BankArchive.Chunk9234
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10061391; DFS class starts [4172077, 803458, 55237]; lengths [318, 264, 22]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(12288,14336),(-12288,-10240),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848605239080743863322024994356950971348473174867058414862336
private noncomputable def shape : Shape := (BankGlue.unpackShape 1207 0x17632590479132960958896295879198923993689688947910265839958868826888206888890594179263098896892798895941782088889295904179389894178298893290959418892959409188963259041732650a794a9a9605179a798a517888178a27888509809178886295107988088104798948904898295109881098098632a0a514a924898a295103a942989038929810a4298903a92983250a46a99a5016a926898148980a14288924898295103898088103489948903892982376509179890917948999650914a991a951094899109468999937610989158098961095828891509809897615889861582989158899412706537908893794088995399399635889399065340188899340a13888995364899934601888999635804898935889076538832788818858388653218881883241889188148985388324898188763883886358858838827063581889399638980635188148989358148989635889389076388861388838878688905914276305812888588581088830985886305124898812a88581248988510888102489888305812489885885810888763883886308883889427368883610989868878895941207638886358883887838807888207888892959140329788929389940329892989325904613792950980997929586892399379189788994610273993997858927887882708803998088990594162793098879892638898959412608898892959410362989962988088923765909417928899965909142709809688788995909412678898999376095918959098609591489909591897659148995918961594098995914899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4172032.mids PN4.CrossLeaf.Archive.CrossStrict4172032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4172032.numeric) 45 211) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4172288.mids PN4.CrossLeaf.Archive.CrossStrict4172288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4172288.numeric) 0 107))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 642 264)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 965 22)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9234
namespace PN4.BankArchive.Chunk9235
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10062601; DFS class starts [4172395, 803722, 55259]; lengths [127, 136, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(0,2560),(12288,14336),(-10240,-8192),(0,1184),(-2368,-1184)]
private def inputKey : Nat := 26856453262471087453607700273772563948807322574197125664280116060195924230144
private noncomputable def shape : Shape := (BankGlue.unpackShape 525 0x320457913296097948896297948199923993609896887913296095889296548889239936189968857916239930979499794198992399360989688791362909598929657919889239936098968845791206399399639990638883882063993996880887910263993996388826399838820639986880885791026399399638839826399399688206399399688068987910263993996388826399868820639986880880145792630988968979236098968938857926309819896897926309889689452793888279388852793888279388845178208888127808888157920689882790888528882910543792989379298943798937989457829878298578298298054884884588588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4172288.mids PN4.CrossLeaf.Archive.CrossStrict4172288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4172288.numeric) 107 127)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 906 136)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9235
namespace PN4.BankArchive.Chunk9236
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10063129; DFS class starts [4172522, 803858, 55259]; lengths [251, 215, 131]. -/
def input : Box := [(0,1024),(0,1280),(0,1024),(0,1280),(12288,14336),(-10240,-8192),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406191841400398042502783134954496692279330111013624553160704
private noncomputable def shape : Shape := (BankGlue.unpackShape 1193 0x5417326a9604aa417288a278881a2a809417828881582888629140793a97829803a975885aa4038929803a929829140978809588409809862a3a140a295389389a403a9298290a832a01a4aa412a6a8268881a2a82914036a996298803a962985884038929803a92982376091479aa9961a909146a9a99376109248889109896109248a89109248889761298912989612948891298916723a930a41a2a8941059a5978a03a929892a3a41a290a5989723993094591688894109598598932a0a41a2a892941059a659a59803a9298923670914a99a794091a99936710948991094a997109891094899671429899142989971489914298994136725a40a79a0a79a054aa4179881a854178a81a8481882a0a5a41a8a2795a04aa46a96a9709548188488054aa4168981a85416a881a848188729654103898088103a97829808841088810888541098810988481886295410a2980a2981a0a29841038929808810a298088295140389803a962988408808841088810888236751094798a94109891098951a940912889091a97950914689a90948189937610958891098961095488891095889761588915889615488488915889167230a5a4a79a9305a4a1a854a1a8418818851403a978298038979840880881048848808823a930a5a4aa514a0a29840a2980a298104a3a94298298048848823790a5a4a6a997309541888488541098809809488305a4a1a854a1a8418868854106a968808810689808801488814888236709514aa9148890951a914aa97909514aa9148899367091588910952a88970981095889671588915488298971588915889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4172288.mids PN4.CrossLeaf.Archive.CrossStrict4172288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4172288.numeric) 234 22) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4172544.mids PN4.CrossLeaf.Archive.CrossStrict4172544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4172544.numeric) 0 229))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1042 215)
private noncomputable def capPart : Key.Checked := (Key.append (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 987 37) (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 0 94))
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9236
namespace PN4.BankArchive.Chunk9237
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10064322; DFS class starts [4172773, 804073, 55390]; lengths [395, 161, 34]. -/
def input : Box := [(1024,2048),(0,1280),(0,1024),(0,1280),(12288,14336),(-10240,-8192),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406191841400398042502783134954496692279330111013624620270592
private noncomputable def shape : Shape := (BankGlue.unpackShape 1179 0x5410276347905aa588790a58893996340a51a2881a288a934560a8960a8960a58899763421888201888814878848832488814888634201a818818820a1881088814298298298342018888201888814829829827630488893996304588538838848893048889736886886302488881488838820763147987928848893996314205888820a80884828893142882689889763893996310488889389076138888613288881388876886388810267345979a9934a9974399943659a99967342059888941598893420a15988108889412959829897342889489342061888889416888927634059889939963405938889934059889967384893489418897388384892067341598899341259a5982889973993416598989967348993418899739934899067138881348948987188138887688638884102675347901888790a893487908895340a23898a9430158888930a188975399399534601888960a89934868996735488488548883542088820a88482885418812988488735885883548848854888267354888935480884889379548889673883588588378878820673548889351428820888488481889739935488896738935889739938907638886315888188388768868810267354079a798790a84790887989534aa9340a18801a889739935460a8960a8946898967354884885488835420a88208884288854129881884887348858835488488548882673458889354088848897399354888967388358858873883882067354888935142a82884881488897399354888967389358897399389067388312888188783886788788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4172544.mids PN4.CrossLeaf.Archive.CrossStrict4172544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4172544.numeric) 229 27) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4172800.mids PN4.CrossLeaf.Archive.CrossStrict4172800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4172800.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4173056.mids PN4.CrossLeaf.Archive.CrossStrict4173056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4173056.numeric) 0 112)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1257 161)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 94 34)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9237
namespace PN4.BankArchive.Chunk9238
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10065501; DFS class starts [4173168, 804234, 55424]; lengths [0, 1, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,1024),(1280,2560),(12288,14336),(-10240,-8192),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406191841400398042502789781195887664876952982168662278422528
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1418 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9238
namespace PN4.BankArchive.Chunk9239
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10065502; DFS class starts [4173168, 804235, 55424]; lengths [387, 70, 17]. -/
def input : Box := [(0,2048),(0,1280),(1024,2048),(0,2560),(12288,14336),(-10240,-8192),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406191841400398042502789781094476854817623381360679501971456
private noncomputable def shape : Shape := (BankGlue.unpackShape 947 0x30154276301427988279a8248881248888104882882883091881098863012a48a248a8124588a828810243883a8488248588820888301246896a9828812488881024888288288763088838863018881883088826730142a8924898148981408894893014a92a8142a89248981402598825988942088897309489140989830142a8948941889140889489673088830188810888738830888427360514888188588098651488818851888630514aa2a814888514888188154088088480885288830514888188588510888188763088838863018881883088826730154888588158881058858808830154aa24888528881524888828815048828808852888730981098830154888588158881058858808867308883018881887388388542376886109898786887882367189109897818976886883688842376886109898786883882367810989788678886881542076388863218881883887388388078688820673883248981489873883886783883880678883884206738835885887838836887880786888206738832588818878388678388788068885420788882067888884207888820688881054329788932978894329788932968895429378892937889429378892936889054329893298943298932989542982984298298)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4173056.mids PN4.CrossLeaf.Archive.CrossStrict4173056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4173056.numeric) 112 144) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4173312.mids PN4.CrossLeaf.Archive.CrossStrict4173312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4173312.numeric) 0 243))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1419 70)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 128 17)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9239
namespace PN4.BankArchive.Chunk9240
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10066449; DFS class starts [4173555, 804305, 55441]; lengths [148, 138, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(0,2560),(12288,14336),(-10240,-8192),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771280889856200960074731158716335449784992112483687494437584896
private noncomputable def shape : Shape := (BankGlue.unpackShape 571 0x3279045613792909619897929619892399379189788961239937909588795619898239937909878895613297909489792946999239937909878896123993790965889796548889239937909878895461027399399783882783993882079399788088961027489439997398489278399788207399399788078889461027399539987838823993882078399808896102739939978388278399788207839978808897094512988128885168981688804516279309887989263889816237909879879892638898156279309848979896279309887989526388982638898451260888881620888885162078888828816208888872909415888518818829014536298993689956329899638994588538984516298881629888156298962988588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4173312.mids PN4.CrossLeaf.Archive.CrossStrict4173312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4173312.numeric) 243 13) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4173568.mids PN4.CrossLeaf.Archive.CrossStrict4173568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4173568.numeric) 0 135))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1489 138)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9240
namespace PN4.BankArchive.Chunk9241
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10067020; DFS class starts [4173703, 804443, 55441]; lengths [55, 49, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(0,2560),(12288,14336),(-10240,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801401503130050349584039257572748326923997735545322094592
private noncomputable def shape : Shape := (BankGlue.unpackShape 207 0x236709145792098827988579209882790988909154209786880982097868809842097868809820967888098979094512609898916288991562098896288999376091248889091488960912458858848890914889761094889148896145098098092989145880989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4173568.mids PN4.CrossLeaf.Archive.CrossStrict4173568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4173568.numeric) 135 55)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1627 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9241
namespace PN4.BankArchive.Chunk9242
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10067227; DFS class starts [4173758, 804492, 55441]; lengths [0, 1, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(14336,16384),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398510020369718959740946702049247989953339323460894720
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1676 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9242
namespace PN4.BankArchive.Chunk9243
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10067228; DFS class starts [4173758, 804493, 55441]; lengths [359, 136, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,2048),(0,2560),(12288,16384),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398510020369022061453492620076074998757319062298052608
private noncomputable def shape : Shape := (BankGlue.unpackShape 989 0x45172603594790128888993594899039939906359418895948935948959489365988659859826035940123786889378878827389389788138298238989935940381888990359460128882889993459899063594120388888959412988934592889594188936459894896594894892760359489935989039939960359412088889935948990345918899348997063598598388368868860359188598388034895983881267034579012888188790128882885790138298288288790123998828893458858890354012378688937887868823788938823188913888012376896889378878688237889388231889138884013267888688296788823688938823188913888012367888936886788827389638983882318891388893450382988038298850382988038298897039939903456012888288960138888956012399828828896012888288993458858890673452882885288288415888158883451203888882103888885210388881882103888881452982985298298458858873458858845885883452882885288288451888518883764888645885884887648848864588158884882706341588851881889399364889960314520788882078888520788882078888458858893458858890345188851881889348897063188838836886886031248888148883880348883889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4173568.mids PN4.CrossLeaf.Archive.CrossStrict4173568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4173568.numeric) 190 66) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4173824.mids PN4.CrossLeaf.Archive.CrossStrict4173824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4173824.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4174080.mids PN4.CrossLeaf.Archive.CrossStrict4174080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4174080.numeric) 0 37)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1677 136)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9243
namespace PN4.BankArchive.Chunk9244
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10068217; DFS class starts [4174117, 804629, 55441]; lengths [242, 50, 0]. -/
def input : Box := [(0,4096),(0,2560),(2048,4096),(0,2560),(12288,16384),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398510020369022061453492622551992856259942569258008576
private noncomputable def shape : Shape := (BankGlue.unpackShape 583 0x0451276305914898591489859014898188309598590986305914278688894895914898591048948908830591489859489591048988763059881088830988630159881881059888301888108882736098868836098098615989873886388812763014588588248881485888104884880883094880918863015427868882678888427868882678888254884888145882588824888105482884884588588048848830145885884881458858880148881488876308818830988630148888108883088088237609886098098768861898738863888945127063598598388386880635948959188348948936886489807688638883878827068880688388788120763488838863148881488834884883786887688688076886388838788270688806883880889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4174080.mids PN4.CrossLeaf.Archive.CrossStrict4174080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4174080.numeric) 37 219) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4174336.mids PN4.CrossLeaf.Archive.CrossStrict4174336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4174336.numeric) 0 23))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1813 50)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9244
namespace PN4.BankArchive.Chunk9245
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10068800; DFS class starts [4174359, 804679, 55441]; lengths [22, 18, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(2560,5120),(12288,16384),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398510020369022074745975404497150323070389687412604928
private noncomputable def shape : Shape := (BankGlue.unpackShape 79 0x2945013297688618889329891297688638938929788013297688688932989129738963898297889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4174336.mids PN4.CrossLeaf.Archive.CrossStrict4174336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4174336.numeric) 23 22)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1863 18)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9245
namespace PN4.BankArchive.Chunk9246
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10068879; DFS class starts [4174381, 804697, 55441]; lengths [83, 131, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,5120),(12288,16384),(-12288,-8192),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209598197428111144433478812616254526261500563502666801932681216
private noncomputable def shape : Shape := (BankGlue.unpackShape 427 0x3729094517926999288126998288920456137929094997929594099932979459992978598961329790945886897929409809823993790987818999456127039939903993997039839803489499388270399399039939970880388896120739939939907398349848837987882073993997399399078838899045162793098594897938892637888968916279309809879388926378889689945162079388388088926788981620388388088926088989729450917968980912988929450163298993298916297889298016329899329891629892989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4174336.mids PN4.CrossLeaf.Archive.CrossStrict4174336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4174336.numeric) 45 83)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 1881 131)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9246
namespace PN4.BankArchive.Chunk9247
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10069306; DFS class starts [4174464, 804828, 55441]; lengths [38, 78, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,5120),(12288,16384),(-12288,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020518715484384715663262098772188170186530762903701700608
private noncomputable def shape : Shape := (BankGlue.unpackShape 231 0x327654091279399798990941279098798999640951273098960938930989709860988912709688609389309897098609889940951267399399968991263999689997609458189945098098960945127888912788899409518918992976450980989450980989645091298909129899450980989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4174336.mids PN4.CrossLeaf.Archive.CrossStrict4174336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4174336.numeric) 128 38)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00392.records PN4.Certificate.Domain.DomainBlock00392.all_ok 2012 36) (Key.domain PN4.Certificate.Domain.DomainBlock00393.records PN4.Certificate.Domain.DomainBlock00393.all_ok 0 42))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9247
