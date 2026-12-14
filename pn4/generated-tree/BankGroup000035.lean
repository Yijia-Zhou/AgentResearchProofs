import CrossFrames0512000
import CrossFrames0514048
import CrossFrames0516096
import CrossFrames0518144
import CrossFrames0520192
import CrossFrames0522240
import DomainBlock00050
import DomainBlock00051
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData002
namespace PN4.BankArchive.Chunk1120
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1237937; DFS class starts [513193, 103369, 2412]; lengths [797, 64, 0]. -/
def input : Box := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(-4096,0),(-8192,-4096),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734412843559891377786209156606696110185583720335709363519488
private noncomputable def shape : Shape := (BankGlue.unpackShape 1721 0x20671354288208808840288288027987982885428828088402888028798288352488488428809288509488428828098135420688806886880268867888286884027861888768861888278688786188802671881588878867188158388588788267818886781888540287882868802868828688204786886781888478868840786188878688067858188788678188835094288288092486884788678885094288286882409809840978688096788871352884098098528840980983528848098528848098315208808804288288428828852848809488152488088042882884288854288288092848867314058828850880288852848840880881405885880588288502884884288288310524884884287882868845288288528828854028828802882880248848824884881025488488548848854288288284882450880880588588054884868845885887315288488584881528808852884883152088488048848852880488810528828845888054882882880671354288208884208808820796887980796887985428820880884208808802798796882798798352488488420988209809852098488420980982098098135240688688067888688406888067888688420768865818887865818880768865818887865888026758188518813883887858867581885188139839878588267588581887886758858188788524078868806788868840788688067888688402768865818887688658188827863888786588802675885813888788675818858138887858826785888678588835209488409809842097868809786882096788809678189852094788688094868824097868809678884097868809678887315288428809852884288288152884098098528824884883152088088024884882488488520988209488409809815208808802488488248848852488098209488409809867315248848842880288852488488428828088152488488428088028828852088488428088208808831524088088408808804278878826788867888428828852408808840880880426887882688688428828815204884880488488024688688467888678882488488520488488048848804268878826886884288288731584885848815288208808852882488488315288208808852880288288152488088028488288524884882088088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0513024.mids PN4.CrossLeaf.Archive.CrossStrict0513024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0513024.numeric) 169 87) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0513280.mids PN4.CrossLeaf.Archive.CrossStrict0513280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0513280.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0513536.mids PN4.CrossLeaf.Archive.CrossStrict0513536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0513536.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0513792.mids PN4.CrossLeaf.Archive.CrossStrict0513792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0513792.numeric) 0 198))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 969 64)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1120
namespace PN4.BankArchive.Chunk1121
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1239661; DFS class starts [513990, 103433, 2412]; lengths [130, 112, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,12288),(-10240,-5120),(-4096,0),(-4096,0),(0,4736),(-4736,-2368)]
private def inputKey : Nat := 24764442498080980642351919922904520795847764540133246689496261055927273144320
private noncomputable def shape : Shape := (BankGlue.unpackShape 483 0x163450279688796882880279481398398794816388968827948879486885027961583985885819879651881483884885819827961888796581888027913946899396489589794165388996589589927964398901489887964018889548994502879828802794818879481388828794885027916898796158488858198279879658880279314894891489879143589589943589892793688879643889508895340929809298943092979899634509288092798798509279879688092796148991897916489589945209809820980979852098097968820979688097961489918935409809288409288954098092984092989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0513792.mids PN4.CrossLeaf.Archive.CrossStrict0513792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0513792.numeric) 198 58) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0514048.mids PN4.CrossLeaf.Archive.CrossStrict0514048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0514048.numeric) 0 72))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1033 112)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1121
namespace PN4.BankArchive.Chunk1122
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1240148; DFS class starts [514120, 103545, 2412]; lengths [194, 34, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-10240,-7680),(-4096,0),(-4096,-2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849389888769968902373855569382309836591715823260652206571520
private noncomputable def shape : Shape := (BankGlue.unpackShape 455 0x40276139881886139588398158398876481588858188615483884388302988088548848309885188148388488276886398188764888614805888058881880267139582985839813958290885398392987158398588158398583986751348883881430888302988028883480984828815304884884088088304297868829658781888429829658882048688488407888065878886885309828830948298248840980987518813488488388513888130488488028883098288267139881390883987188139886751881038880881503888034882883885088038887581885188103888088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0514048.mids PN4.CrossLeaf.Archive.CrossStrict0514048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0514048.numeric) 72 184) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0514304.mids PN4.CrossLeaf.Archive.CrossStrict0514304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0514304.numeric) 0 10))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1145 34)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1122
namespace PN4.BankArchive.Chunk1123
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1240604; DFS class starts [514314, 103579, 2412]; lengths [162, 35, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-10240,-7680),(-4096,-2048),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192309417475248023566737748419144262279277307772928
private noncomputable def shape : Shape := (BankGlue.unpackShape 393 0x027439188391688688639140882905888482958839148295884829874163885886881635808858088538830980986358858858388641305829858805885883580985881350297848688298029784816886882978488502878828802788784831888287883509809298528098209809814538830880885302988088302978689298028786892884538838853098098309828098276483984808863904818880391883987468860138888018886401388880135882883588588138880418815838858848188)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0514304.mids PN4.CrossLeaf.Archive.CrossStrict0514304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0514304.numeric) 10 162)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1179 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1123
namespace PN4.BankArchive.Chunk1124
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1240999; DFS class starts [514476, 103614, 2412]; lengths [36, 25, 0]. -/
def input : Box := [(0,2048),(0,2560),(8192,10240),(-10240,-7680),(-2048,0),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192355090098312901737011110863079271383352920260608
private noncomputable def shape : Shape := (BankGlue.unpackShape 121 0x7139629458850880885488294896392948580983958294896391295048398488407888039839829548098409809813929508804884883952982948098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0514304.mids PN4.CrossLeaf.Archive.CrossStrict0514304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0514304.numeric) 172 36)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1214 25)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1124
namespace PN4.BankArchive.Chunk1125
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1241121; DFS class starts [514512, 103639, 2412]; lengths [83, 62, 0]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(-10240,-7680),(-2048,0),(-2048,0),(0,2368),(-2368,-1184)]
private def inputKey : Nat := 26856453262958156803359426951475474575573160803112853934520792264529418403840
private noncomputable def shape : Shape := (BankGlue.unpackShape 289 0x6143502979829802979481588829788502888028794818828853029795688648188829785868802798795864888287858830297945618889929790468894892079312948982887938807943158958918897904388948943509809298528820980985309298209809830929791098920980979168891543098098309298098430929809288954388309828843098280989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0514304.mids PN4.CrossLeaf.Archive.CrossStrict0514304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0514304.numeric) 208 48) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0514560.mids PN4.CrossLeaf.Archive.CrossStrict0514560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0514560.numeric) 0 35))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1239 62)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1125
namespace PN4.BankArchive.Chunk1126
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1241410; DFS class starts [514595, 103701, 2412]; lengths [657, 270, 23]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(-10240,-7680),(-2048,0),(-2048,0),(0,2368),(-1184,0)]
private def inputKey : Nat := 28948432108232617755943568078100953129555619323392583068974591633534415290368
private noncomputable def shape : Shape := (BankGlue.unpackShape 1899 0x6135402976485818886548188418813929839858481882976886580488880296751488814398290398848293985129398293981294039839803958688398294398098578188714888129039882909829675801888501888012948829818858780188840297416886881653983985839865839858841639295885808863958858398615290398398290397848839852939829390981529088290398398529829398297480618888046188861295885881588848618880297614539290882903979a39852903979a39829039a3979a453929829390985293909829390979851439829098439829098142909398942939896129540397aa39785880a395688a40a397aaa529439098093918929439091788909391a91529039486a9394882904396a939a43967888396a9529093982909439839829706145829852982939845885829851488814894896148588488581880615294398398294398390788852948829439839815293982943983985298294886152984829858298158298588520478638886758388358298858788478867888407584868865488483188858481887860588880675188314888188513288838831208804888284881280888578871883128881886758038885803188885878842074838832948188284887830888074318883165888688168884316288868816888316258858088582808862858858816285882886887480388840388803618886886882032971648886886158488588158882788716888618818837029688862908808828786880731642588580882580885088079a79854828842889645828852882809854884891624884588580885828489628485885828836125480884088028a85407838880a5838840a78388a2548848098540980984098091891520880488820488804678896a9486895280982488409809861258488548088408803888258854884809812588508804888285848870361485884885818862848858863488838806312588584882858828158883518812888582886312888288358883509429788291678889409291780989092916709809809895240980984097880916788894209788097814868892091368889091760988609809891530429678892965878188942982965888024884689658788924884883042967485819854818841881290982989296571981290982989942967805848887882965780188899204786388963589288948638890476485889645885831888965719831888994678088860578895899530948298209809488309429688296158999240980984096880961899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0514560.mids PN4.CrossLeaf.Archive.CrossStrict0514560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0514560.numeric) 35 221) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0514816.mids PN4.CrossLeaf.Archive.CrossStrict0514816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0514816.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0515072.mids PN4.CrossLeaf.Archive.CrossStrict0515072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0515072.numeric) 0 180)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1301 270)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block2 PN4.Local.CapBoxData.ok2 364 23)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1126
namespace PN4.BankArchive.Chunk1127
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1243309; DFS class starts [515252, 103971, 2435]; lengths [139, 28, 0]. -/
def input : Box := [(2048,4096),(0,2560),(8192,12288),(-10240,-7680),(-2048,0),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192355090098312901737013586743157842143902852728832
private noncomputable def shape : Shape := (BankGlue.unpackShape 333 0x267390148858818839102958829802958887013983983983910588808876014358858853298832979828845838853883298288143883588848588051483884881438894891584895886013542982960888429780882907688618887885248848688428788208807688688835482984298291088852848842882808813458858298528848835848858488015348828834298296892488488538834829828488153883488858388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0515072.mids PN4.CrossLeaf.Archive.CrossStrict0515072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0515072.numeric) 180 76) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0515328.mids PN4.CrossLeaf.Archive.CrossStrict0515328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0515328.numeric) 0 63))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1571 28)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1127
namespace PN4.BankArchive.Chunk1128
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1243642; DFS class starts [515391, 103999, 2435]; lengths [558, 34, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-7680,-5120),(-4096,0),(-4096,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586048199199736147738730284567021362464764178367023955968
private noncomputable def shape : Shape := (BankGlue.unpackShape 1183 0x2054768863188818876318881886312858828818831888473148688818831648288288648881688688371628485882858489628488285886125885088480882858488128580882858871286882868821688816588868845786887368883648886885673883188878836701888218801888708801888762888628188288405761488858861348582884883485888581388874138838813658858868836886883146028885886205888058788588528828088462888625885885828814688628088285884688628828857688634808808808874688638808864308883018880188803481884884885067153883482882885834888315288208804884885288248848098158280885828875813888518831288288188675830888301588818805818887588580388807316452882808852088079882079880793489879388548288428098964582885280982098098548842889164285882588580885288284896428828588584893612504838848840388803287888328885047836888367858288588688478863788884073488834812888878348880371286488828688261888615848858815888728188281883706888062888878825480984098098450980985098091378889152088048848820483884880478638896358989486388952098098248098409809816250884808850488488408803788885280882088048848862485884588580982588584887630148588485884858804828188488035188148985818835888630125848854884808825885848812858858801285882858828188301582848858288188058188588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0515328.mids PN4.CrossLeaf.Archive.CrossStrict0515328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0515328.numeric) 63 193) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0515584.mids PN4.CrossLeaf.Archive.CrossStrict0515584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0515584.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0515840.mids PN4.CrossLeaf.Archive.CrossStrict0515840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0515840.numeric) 0 109)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1599 34)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1128
namespace PN4.BankArchive.Chunk1129
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1244825; DFS class starts [515949, 104033, 2435]; lengths [80, 49, 0]. -/
def input : Box := [(0,4096),(2560,5120),(8192,12288),(-10240,-5120),(-4096,0),(-4096,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586048199199736147738730081742925325948780525830006652928
private noncomputable def shape : Shape := (BankGlue.unpackShape 257 0x35094278688768861588982678189189617588580989178894092768861098918971486889164809809890926173983909891758809891670958809583887580980958895240978809678884097688618980967189158897884209786880974868861483889148892096738831898718918909167309848830980987580980989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0515840.mids PN4.CrossLeaf.Archive.CrossStrict0515840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0515840.numeric) 109 80)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1633 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1129
namespace PN4.BankArchive.Chunk1130
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1245082; DFS class starts [516029, 104082, 2435]; lengths [155, 99, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,12288),(-10240,-5120),(-4096,0),(-4096,0),(2368,4736),(-2368,0)]
private def inputKey : Nat := 28948400188629917411697111571815526666962035736446778288781552284770993455104
private noncomputable def shape : Shape := (BankGlue.unpackShape 507 0x135042678896785818892658781889658719818894268967889267889658788904276198961395883989764588581989651483884881438830980984388309889261579398957839899657194891309809830980989942768960188897648088960148858848892671058985891398058989675188951088899504278867858892678896587818892488468965889042719863188897648198961538834809884858388926371981589589719828188965719389310988188994278689764889604838889263788896057889785899350942882868909426788967818992617889961758958999509248846896894092689768968909261899617809899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0515840.mids PN4.CrossLeaf.Archive.CrossStrict0515840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0515840.numeric) 189 67) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0516096.mids PN4.CrossLeaf.Archive.CrossStrict0516096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0516096.numeric) 0 88))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1682 99)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1130
namespace PN4.BankArchive.Chunk1131
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1245590; DFS class starts [516184, 104181, 2435]; lengths [189, 157, 0]. -/
def input : Box := [(0,4096),(0,5120),(12288,16384),(-10240,-5120),(-4096,0),(-4096,0),(0,4736),(-4736,-2368)]
private def inputKey : Nat := 24764442498080980642351919922904520795847764540138198525211266302941193060352
private noncomputable def shape : Shape := (BankGlue.unpackShape 691 0x1634502796488879648882798796880279418815868968879418815839839827948688794816888502796518814838848858198796518814839848858198279658481885887965848188588027941563889956889979145639899945639889927964105898088954899794613983985899450279688796488827987968802794188158689588794188158388388279486887948638838850279658148885819879651881488488581982796584888796583888027941563889956889979156438899964589954899279641088895489979641589388951889534092880926896894092880926896893409279689796899409279689796899634520980982097948809791895209796189809791688920979164895899097914398994520980978809279488791895209796880979618982097916489589909791648958993542098098209809840927987989542098098209809840927987989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0516096.mids PN4.CrossLeaf.Archive.CrossStrict0516096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0516096.numeric) 88 168) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0516352.mids PN4.CrossLeaf.Archive.CrossStrict0516352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0516352.numeric) 0 21))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1781 157)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1131
namespace PN4.BankArchive.Chunk1132
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1246285; DFS class starts [516373, 104338, 2435]; lengths [294, 64, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-10240,-7680),(-4096,0),(-4096,-2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849389888769968902373855569382314788427430828507666126487552
private noncomputable def shape : Shape := (BankGlue.unpackShape 715 0x4027641885818858481886154838843883078288807888548388438830980985188148388483887641881583985885818861548398439839208895398439839289518814839839827648588864188158088580885818876485818858864139885188139839858481880267514838838814308808830792887880792888438830980985134088068884088088348098488134027868878658882788788062587818858781882886258788587882884072882688688288062587818858781882886258858883409288096288840980928857188138887148388388130488488048883488488675139488398143928939208894398392895139248893928913942078889206587888688939240980989751881394883985139881390289839289267518810483888048885103888388103486884883880348848838875818851881038880886751881439803988394885103988398103928939839028987581885188103988398)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0516352.mids PN4.CrossLeaf.Archive.CrossStrict0516352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0516352.numeric) 21 235) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0516608.mids PN4.CrossLeaf.Archive.CrossStrict0516608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0516608.numeric) 0 59))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 1938 64)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1132
namespace PN4.BankArchive.Chunk1133
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1247001; DFS class starts [516667, 104402, 2435]; lengths [269, 66, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-10240,-7680),(-4096,-2048),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192309417475248023566742700254859267526291227688960
private noncomputable def shape : Shape := (BankGlue.unpackShape 669 0x027416388588688165308883088088538830980986538830988583884163508807888508807888538830880886350980985885388309881653072882486884868878288078248688486887828830728488248168868848165888688728824808848018880728824813883884816888278480887848853078288807888037288264889648588972882648896893782882788865309288097883092878809782885309809830928809288741396883968816395088088539839098639588583981463950880885398390886395207848889207848168887848895390289839027868992894639258893958863925098098953928939209892746188861058880881088088461038880388801588818860153883788288358858813883880158388583881588874139839816390885839863983984163908803988396881603958289398058398588639028983905888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0516608.mids PN4.CrossLeaf.Archive.CrossStrict0516608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0516608.numeric) 59 197) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0516864.mids PN4.CrossLeaf.Archive.CrossStrict0516864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0516864.numeric) 0 72))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00050.records PN4.Certificate.Domain.DomainBlock00050.all_ok 2002 46) (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 0 20))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1133
namespace PN4.BankArchive.Chunk1134
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1247673; DFS class starts [516936, 104468, 2435]; lengths [140, 75, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(-10240,-7680),(-2048,0),(-2048,0),(0,2368),(-2368,-1184)]
private def inputKey : Nat := 26856453262958156803359426951475474575573160803115329852378294888036378361856
private noncomputable def shape : Shape := (BankGlue.unpackShape 429 0x614530792848878288079288782883079248158884815885887824884808807924815888481588878248848853079256886481798819856886481798819872882586885864888079256886481888568864818887288258688586883079245617988198994156790989956889979204589948940568895899027941568995688997945618889927904589948979405898945309809830978288097828853092788788097828830927914899791489909279148997914899514309809830962888096884309883098098140937828878288943097880989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0516864.mids PN4.CrossLeaf.Archive.CrossStrict0516864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0516864.numeric) 72 140)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 20 75)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1134
namespace PN4.BankArchive.Chunk1135
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1248105; DFS class starts [517076, 104543, 2435]; lengths [429, 66, 13]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-10240,-7680),(-2048,0),(-2048,-1024),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406878411375007665364583709364182549382852595025700246798336
private noncomputable def shape : Shape := (BankGlue.unpackShape 1015 0x43072568848618885688486188826548188418810387883880985848108886548188413988103983983985848139887268864888265848018885848865488480188858488027584861888654818841881308883885848188758486188865481884188130888388584818827688658480188858876886584808858830267514888140793888037958879582883884780980938851403888038838840980981403578878a25878858a3582882878803562888a562888a356882aa25868858a40938809358288288578188714809848810463889638894868809488675148398488140793988039795883984398390985143980398398439839814039258a9392890392a939258a9439098390928957818871480984881043986398948688394882675088014888850188801438838848388188578870880188867508801488488188501888014398398483981885788708801888026751388813480798848088438830988513480880883488813402858788288025868858a285880482884883409809288428809857818871388388130488808830988675148881438830798808848309885134808808834888134025888288056882aa5828804858288488340980928848098578188713888130648898088348882675801388885038880314888188388587088038886758018885018880134888388388587801888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0516864.mids PN4.CrossLeaf.Archive.CrossStrict0516864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0516864.numeric) 212 44) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0517120.mids PN4.CrossLeaf.Archive.CrossStrict0517120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0517120.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0517376.mids PN4.CrossLeaf.Archive.CrossStrict0517376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0517376.numeric) 0 129)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 95 66)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block2 PN4.Local.CapBoxData.ok2 387 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1135
namespace PN4.BankArchive.Chunk1136
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1249121; DFS class starts [517505, 104609, 2448]; lengths [402, 65, 17]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-10240,-7680),(-2048,-1024),(-1024,0),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406976492586177922915279936456396505296566814535012797399040
private noncomputable def shape : Shape := (BankGlue.unpackShape 967 0x3027415868858816578088780388858098658780985878098416507888078388388508803888650980985809816503782488a72882488a3782887828803748aa7288a374882488a27848878a50378878838803748288248a48a278486897848a3782882878865093878809378189782885098093788288741586885881567808878867098039839809865788398583984165039880398398508803983986539839858398165039782a939782890397289a3972892a9503978839803927848a939278896539098390928953909839092892740880618858868840618818868806153883828858388158388588618818874018880165888688188401658886881880165398398583986539839858398165888688027413888136580885886588588365888688413658088580886588588365885886881365028788288027848878a2878850880278878488288650288802888580288836509809288580986528828858288741588816538837888583886358885884163580885885838863588858816350782887828807482882a48a782885088078288853088830782488878288078886350980928858098538830980982740880638858868840638818868806315888188358188588638838874806188588840168868880613588838851881886188588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0517376.mids PN4.CrossLeaf.Archive.CrossStrict0517376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0517376.numeric) 129 127) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0517632.mids PN4.CrossLeaf.Archive.CrossStrict0517632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0517632.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0517888.mids PN4.CrossLeaf.Archive.CrossStrict0517888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0517888.numeric) 0 19)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 161 65)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block2 PN4.Local.CapBoxData.ok2 400 17)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1136
namespace PN4.BankArchive.Chunk1137
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1250089; DFS class starts [517907, 104674, 2465]; lengths [265, 175, 103]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-10240,-8960),(-1024,0),(-1024,0),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406976492586200759226805729401555499879209085432024168153088
private noncomputable def shape : Shape := (BankGlue.unpackShape 1085 0x02761450793aa78328828803aa378a78a503aa37288a278aa0a3aa450978388093781897828850937828828788093792aa2791a979a51409388093688628884098093881409378288782889409388961540a32aa2aaaa540932178891a9278189781a909321a9a21a9a409321a9a21a9a093aa510436a96a93aa43628886288836a86a8409368828809362888628881403aa326a788a26a788a0a3aa409321688916a8921688916a8909321a9a261a996a97164503979a3978289039a3978a5039a397289aa5409398093968840939782899645397809839097828953909278893909279a95439839098439098961540a392a9aa54390921a9939092a9439092a939a5140396a93962898039a396a84390928939096289814039a392a9a43909216a899390926a992706145388388537882883279879a279879a4583885388328828851488488143889489614858388485885188148980615432878828788320a80a82058880a84320a80a82078880a832aa2aa543288288328828843288288321881a82018881a85143883884838814328088288326896a926896a943883288288615483884388388548848388158483885848870614539839853978839279a9458398539839289514839848814398948961458858398485885188148980615439278893920a8943920a89392a95439289392894392893921a895143983983948814392893926a9943983928961548398439839843985839851881488398)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0517888.mids PN4.CrossLeaf.Archive.CrossStrict0517888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0517888.numeric) 19 237) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0518144.mids PN4.CrossLeaf.Archive.CrossStrict0518144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0518144.numeric) 0 28))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 226 175)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block2 PN4.Local.CapBoxData.ok2 417 103)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1137
namespace PN4.BankArchive.Chunk1138
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1251174; DFS class starts [518172, 104849, 2568]; lengths [427, 142, 81]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-8960,-7680),(-1024,0),(-1024,0),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406976492586200759226812375642946472476831956587061826306048
private noncomputable def shape : Shape := (BankGlue.unpackShape 1299 0x02716345079288788079a2878850279aa278878a0a279aa45088028885028798288027938879a2879853409809848098340928894098963457809809788509288092798791a945828852809820980985348098488340989428896315402aa27858a7588a0a2aaa540928788092158891a94092178891a90921a9a1540278878388288023a8a28358a84023a8a28378880a23a8a5420980980928842098098209809138895130426896a96a942882868804288288488340980928809288310426a9aa42678886a926a9a409281688909268961a9910428368982368986a94288286388942098098092887614530792887880883079a78288079288853079a72882a807928878830a2aa0792aa27987984357809809788580985309782880983092791a97918909288514309883098098438830988143097828809894309889613540a27588a7858aaa5402783887838828802a5688a23688858388402a7388a237888378880a2a3a8354092178891890921a9158a940921a917889092a1a95409288092884092880921891895130462a896a94628886288804689628894883409809688409809813042aaa426a8678a82aa042638896788926a96a94288268968934092189809261a99618994098092882076341588815828798582884188158858851388831489489188631542882808842807888203a880a854828842882808815488428828854884885314888188314288288482881488876348588485885831888631584885881588853883188870614583883587928858845885388328885138881348984896134888485885838806135428820888420788808820a80a8548848288354828842882188854884885314888188314288288488148886315848858815888538831888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0518144.mids PN4.CrossLeaf.Archive.CrossStrict0518144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0518144.numeric) 28 228) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0518400.mids PN4.CrossLeaf.Archive.CrossStrict0518400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0518400.numeric) 0 199))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 401 142)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block2 PN4.Local.CapBoxData.ok2 520 81)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1138
namespace PN4.BankArchive.Chunk1139
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1252473; DFS class starts [518599, 104991, 2649]; lengths [61, 43, 0]. -/
def input : Box := [(0,2048),(1280,2560),(12288,14336),(-10240,-7680),(-2048,0),(-2048,0),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406976491089623082251518643573920169170604554622987745116160
private noncomputable def shape : Shape := (BankGlue.unpackShape 207 0x543092781688978168890927818978189309216785885889167858098588909216785888916785888943092174884809891748848098909271891480989178480989309217096880965888917096880963988909217609809860938809891760985809860980989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0518400.mids PN4.CrossLeaf.Archive.CrossStrict0518400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0518400.numeric) 199 57) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0518656.mids PN4.CrossLeaf.Archive.CrossStrict0518656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0518656.numeric) 0 4))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 543 43)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1139
namespace PN4.BankArchive.Chunk1140
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1252680; DFS class starts [518660, 105034, 2649]; lengths [180, 82, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(-10240,-7680),(-2048,0),(-2048,0),(1184,2368),(-1184,0)]
private def inputKey : Nat := 28948432108232625188032022775930977511130296401272095652020940502458238517248
private noncomputable def shape : Shape := (BankGlue.unpackShape 523 0x5130462785887858896258781885878188946288862587885878880462788788962587818858781889462888628883409288096288840980962888143027648581989654818841098810938809897648581989654810988410988109398398926748805848188878588764858886548848018885880276485819896548188418813098838896748581985481884188130988388926748805848887896785804888788306257194891096489960989957194891609398939689996257088018889570880188899026571938813098838899657198130988388992650783888996578088994309261788981786899092678881688930926158999165899909261589996158999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0518656.mids PN4.CrossLeaf.Archive.CrossStrict0518656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0518656.numeric) 4 180)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 586 82)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1140
namespace PN4.BankArchive.Chunk1141
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1253203; DFS class starts [518840, 105116, 2649]; lengths [232, 190, 0]. -/
def input : Box := [(0,2048),(0,2560),(14336,16384),(-10240,-7680),(-2048,0),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192355090098312901737018538616651779253873800134656
private noncomputable def shape : Shape := (BankGlue.unpackShape 843 0x716453920889392079481887889539207958618887858893920791564899945899796408895899543909839098439092899645392098939209895392098939209791899543983928943920989916543920758486886518848128985818878658488892390675188148398488513982891392088923989578871881398398675801888508801398885878088942390741588816582895828965888416239895828962898162395889523989239896239895823989748061888840168888601239898188015888892390716452398923989539208893920798895428939842398996452892398952398923909895482894239899613925408805839884078880397883989392548098409809891539208893920486894889539289392480989760154884839848582891588488501888014894891886013952892893925889139839805139881398398581889539024678896587889924868894392067485885188148289488967858488892390657198139889965788999653942097889209167888994392091784889923909176488588609858899539240980989394209189920961589999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0518656.mids PN4.CrossLeaf.Archive.CrossStrict0518656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0518656.numeric) 184 72) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0518912.mids PN4.CrossLeaf.Archive.CrossStrict0518912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0518912.numeric) 0 160))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 668 190)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1141
namespace PN4.BankArchive.Chunk1142
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1254046; DFS class starts [519072, 105306, 2649]; lengths [268, 65, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(-10240,-7680),(-2048,0),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192355090098312901737018538578872847390916772644864
private noncomputable def shape : Shape := (BankGlue.unpackShape 665 0x27601453883788288537828828832790887904898279088790884583885388328828814588583884388583885104838880488801438894388914894896015342788788260788886078888428826088860888432780488878048688827804888780488832076188861588818878807618858861881887882067388388788688067838878868853428828188428828843218818828832107888810788882106888810888153488488438832882883458858854884880153486884883426886882605898960589894288268968953488488342882884288288153883488488538838876140395828939805392893927989539839843905888390582895885104839883948810439894894398961053942892688943927808892390678188788893954884880394528928952892188939428958851039289398039488398014392893926899394289289139488398)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0518912.mids PN4.CrossLeaf.Archive.CrossStrict0518912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0518912.numeric) 160 96) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0519168.mids PN4.CrossLeaf.Archive.CrossStrict0519168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0519168.numeric) 0 172))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 858 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1142
namespace PN4.BankArchive.Chunk1143
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1254712; DFS class starts [519340, 105371, 2649]; lengths [242, 15, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-7680,-5120),(-4096,0),(-4096,-2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849389888769968902373868861865096733622676570817741442793472
private noncomputable def shape : Shape := (BankGlue.unpackShape 513 0x402764858188584886154838843883088854884838851881483884887641885818858188615483884388308808853884838851881483883882764858886418805818885808876485885886538841881885838802675138881348028884808843883098851304888088348881304288265888658884288288048288488340980984098098758138838851881304888088309886751388388143883088088438838815302898088302486588892488902488828853289832480989248887518813488838851388813028980883289826751880138883885038880314884881883188875808858038886751881038883885108880132898388318887580885801888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0519168.mids PN4.CrossLeaf.Archive.CrossStrict0519168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0519168.numeric) 172 84) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0519424.mids PN4.CrossLeaf.Archive.CrossStrict0519424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0519424.numeric) 0 158))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 923 15)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1143
namespace PN4.BankArchive.Chunk1144
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1255226; DFS class starts [519582, 105386, 2649]; lengths [213, 20, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-7680,-5120),(-4096,-2048),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192309417475261316049524645450105009836366543994880
private noncomputable def shape : Shape := (BankGlue.unpackShape 465 0x027416388588688163580885885830988635888583881463058858808853883088863502788788288027848878488288052882885883508802788788288508802888463588835888365098092885098098652880985809874163885883881653883088853883098863588858388146350880885885388308886350289289207848889508802888530880883028928908846328985838863528920989528828853883209892882746886018880188846013888801888603158858818831888013588838838874318868861038883885818864108808810358883880328988410883880158388588188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0519424.mids PN4.CrossLeaf.Archive.CrossStrict0519424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0519424.numeric) 158 98) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0519680.mids PN4.CrossLeaf.Archive.CrossStrict0519680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0519680.numeric) 0 115))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 938 20)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1144
namespace PN4.BankArchive.Chunk1145
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1255692; DFS class starts [519795, 105406, 2649]; lengths [724, 173, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(-7680,-5120),(-2048,0),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192355090098326194219800483774118589700991954731008
private noncomputable def shape : Shape := (BankGlue.unpackShape 1793 0x27163450792882880279488794882885027958688795868827987880279341889489793418891489827930489887930688884508802888502882880279879388288534098098480983409288940989634509809288509288092798798458288528820980985348098488340989428896315402758863584888588758863584888588278688786880263758188581288878588583781888675831888358108885885878318882675883588858865878388588402748316888834168881628858868848188748316888834168881658858868848168882748388348068888748388348068884880237164588528828088584896485885848961542882808842808820880885284884288288150882088048885828488716488868816582885886288837164588580885848964858858489615408803888403888032888388548098409809815088048848858488716488588688165848858865888237064818858868806158858858188618887068880688830761885886158858858188678188788076886886885409278878809216889168894092178891788909213786888913786888915402878828802368883688828840237888378882838802371881688878837188168887882378883788854098092884092880928813504288265889658894288288042674883584888967488358488892635788958996357889589942678886788826305898896589950428828848804286892368986388942882883540980984092880926896895098409809288716354028982079586887889420798892079135895893589879630888589954088028828840288802793888288534098098480983409289940989645328983209892885320989288320979892098853482894883428994896135240758865818887868806758188518831289885878188658783885889420748138883148628984868814888748388348068888920371645885828958489648588588165248892480889528920889652892488958289716488868816584885886588836701888015888870588805888678088078889504278882638886884288288402783887882880237188168881883982368883983524098091688994209178899209137868889952409809848098420980982098098153024868992488902488828830426781388899265783889992467888658999042882638898428828853248098920988342098920968994209882098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0519680.mids PN4.CrossLeaf.Archive.CrossStrict0519680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0519680.numeric) 115 141) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0519936.mids PN4.CrossLeaf.Archive.CrossStrict0519936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0519936.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0520192.mids PN4.CrossLeaf.Archive.CrossStrict0520192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0520192.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0520448.mids PN4.CrossLeaf.Archive.CrossStrict0520448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0520448.numeric) 0 71))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 958 173)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1145
namespace PN4.BankArchive.Chunk1146
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1257485; DFS class starts [520519, 105579, 2649]; lengths [181, 16, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(-7680,-5120),(-2048,0),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192355090098326194219800483774118589700992088950784
private noncomputable def shape : Shape := (BankGlue.unpackShape 393 0x267031458858288458858288148588485883418858188158848803154288288428788203688880688854828842882881548842882885488488315488488584881584885887051388388314894891489853883188803514888142882884885188148848835818858188671053488834828948853883880458835828958848388013524889428920688895288482883524889428928952884883158488584881588588750138881880134898348981388805132898388134289289488348848853883188188)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0520448.mids PN4.CrossLeaf.Archive.CrossStrict0520448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0520448.numeric) 71 181)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 1131 16)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1146
namespace PN4.BankArchive.Chunk1147
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1257878; DFS class starts [520700, 105595, 2649]; lengths [120, 73, 0]. -/
def input : Box := [(0,4096),(2560,5120),(12288,16384),(-10240,-5120),(-4096,0),(-4096,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586048199199736147738730081747877161663785772843926568960
private noncomputable def shape : Shape := (BankGlue.unpackShape 385 0x3542097618986138891890971891639889209617583885838891785889091675839858394887858894092714868891468863880989174839843983968890921763098480985388098609348858809388917396480985848963909488395098098954209768861488918909716889163888920967158891580989718918909671588915838897189189409271486889164838848891748688468863883889092176438830988580986309809809388917643880985388489630980985388309889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0520448.mids PN4.CrossLeaf.Archive.CrossStrict0520448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0520448.numeric) 252 4) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0520704.mids PN4.CrossLeaf.Archive.CrossStrict0520704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0520704.numeric) 0 116))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 1147 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1147
namespace PN4.BankArchive.Chunk1148
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1258263; DFS class starts [520820, 105668, 2649]; lengths [234, 140, 0]. -/
def input : Box := [(0,4096),(0,5120),(12288,16384),(-10240,-5120),(-4096,0),(-4096,0),(2368,4736),(-2368,0)]
private def inputKey : Nat := 28948400188629917411697111571815526666962035736451730124496557531784913371136
private noncomputable def shape : Shape := (BankGlue.unpackShape 747 0x153042678581889678581889265788719813888965788719813988942678896788926587889658788904267858188967588581889265878188965788719818894267889678892658896587889340276458198519819896514838848388143880938843883098098976419851981939896154839843983909854839843983928992764858896548188408801888976485818896548188418810888902657193881309809830980989965719398139098392899926751889501888996751889501888990427641985819896514838848814388309884838897651981948896154838843883098854884838892657193881309809830988996571938813098098328989942764858896058481884889675848850880188892657088038889965708801888993542096880978809265889658788940927689614889971891648899092617589589996175895899954209678880967888209658890965889409276896189971689916488990926175895899961758958999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0520704.mids PN4.CrossLeaf.Archive.CrossStrict0520704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0520704.numeric) 116 140) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0520960.mids PN4.CrossLeaf.Archive.CrossStrict0520960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0520960.numeric) 0 94))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 1220 140)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1148
namespace PN4.BankArchive.Chunk1149
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1259010; DFS class starts [521054, 105808, 2649]; lengths [795, 80, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,16384),(-10240,-5120),(-4096,0),(-4096,0),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734805168404663751841327246407939664142485366061688061710336
private noncomputable def shape : Shape := (BankGlue.unpackShape 1749 0x267314052882885880528798279688796088852882884058288588502888027987968828814052882885885028880279879688288405288288582885028828802688796882881304527887868827868876886048880885267888678018887882670398803988780188867014888801388388188701888013888842588588528826886788804258788578688786488852688678882678388788670388803188887088038884258858852882868830542868826886788842688786882678188188617808878817888425885885288268868804258856886788852867888267888617888188425885885288286887314058288850889405888508891405829885088940588588508891305428828842878826788960788894582885828805248848842868928608894588582883054288288428828618894588582880524884884288286894288582887631405288279879858288052796887968827960489804898796489048985288279879840528828858288502788788288027916888791398828814052882798798528828805279879688279604898879604898852882798688450288288028788288502788786882880279618887916888268879831540880288840288895408802888402888915042882884880428894895408802888402888963104527860888768863988274868806481884886887486884188061881888526705888018887886758398058188878826701488388801348858838818807188158858878807614883985818861398398158839867398188788452878827887885268868826788860888045278688781882718816888178398788526178881886178887882167088088788678881739688039883978845288288528688268818810542786887688608882678088788675880588878842748688604888088748688604888088267034888803188188188075883887886701588880318818880758858878854286882868842688788267888608880452786887868827488168887188148885267888678188788261078883881088816788788738868845288268878852882688688315042882689842882880427868978608892607858989675890589894288288054288288426887882618896178889548842882881054288288426788967889260788896078889548288428828805428828842688678882608896188954884288288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0520960.mids PN4.CrossLeaf.Archive.CrossStrict0520960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0520960.numeric) 94 162) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0521216.mids PN4.CrossLeaf.Archive.CrossStrict0521216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0521216.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0521472.mids PN4.CrossLeaf.Archive.CrossStrict0521472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0521472.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0521728.mids PN4.CrossLeaf.Archive.CrossStrict0521728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0521728.numeric) 0 121))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 1360 80)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1149
namespace PN4.BankArchive.Chunk1150
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1260764; DFS class starts [521849, 105888, 2649]; lengths [691, 304, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,12288),(-10240,-5120),(-8192,-4096),(-8192,-4096),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420527281321070365717562623037850692389549073021506190065664
private noncomputable def shape : Shape := (BankGlue.unpackShape 1989 0x173642057819878396985784887188483980578481987488469819698578481887488486980527139839819396987148848819438869827391883919874188138838819438836986985271881398398718814838834888273983918874818841088088103888088405278688786188827813988748814884882578688786885786887848850271881688688716888613883881882718861888768861881880271398398139688639887148688486881643883588588584838864838858388271881688688718816088088608886452078388738838807831981987488348880278388769836986982783887834888520738831981987388318880713883881934886987388314888488027388319819873481881883194881969827388318887348883481884884052788781882783887838852781887848827838878388205718818873883188857868873883880571886188188713888314868868814888573886188873883188088364095217488973989741881098892704839889746980199890925169739896939810973989039789398517093889076938893698698109748890799379979905426197891398398671989178938826193978913983986197388915388789358858842176939896789789714388693884388688921693929789639297892939816975388348098482889673548848099485889753883098488945261398818861783893881788388210789860880887108808810980698825163983986398816039880398860398808856173889308808813883881067388973889678978860738893880378888640952317898178983748188974889237488978937486989769890952317698969819799317480989748891748897488929317098907488978917488969088024517896883718897895169388638838831692886288812878928845716988973148881889561973889137898388317695828897648858891769897688945263881887388138982307898088370880987892561388818836188188618885631088818813888301678986881688801789868837642095189178890951788917889509217889178388920917889091783889542091890918920918909138894092189189092178891783889609425139891098951789916999251693989109895130980989109389909542168891388921688916388894216889138892163988913688688976420951788931898509178890917889095217889178388921788917838894250918909788095189788209518918950917889091788964209513889138895091388909136986989250913889091389909513098891396989094251891895189138892516889138895168891309889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0521728.mids PN4.CrossLeaf.Archive.CrossStrict0521728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0521728.numeric) 121 135) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0521984.mids PN4.CrossLeaf.Archive.CrossStrict0521984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0521984.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0522240.mids PN4.CrossLeaf.Archive.CrossStrict0522240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0522240.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0522496.mids PN4.CrossLeaf.Archive.CrossStrict0522496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0522496.numeric) 0 44))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 1440 304)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1150
namespace PN4.BankArchive.Chunk1151
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1262755; DFS class starts [522540, 106192, 2649]; lengths [404, 238, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-10240,-7680),(-8192,-4096),(-4096,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919606165842739772667420559136397187720960100941705527296
private noncomputable def shape : Shape := (BankGlue.unpackShape 1283 0x76450276986939876986948198276986939878694880269783986978481982697886878850276939869391987469188691388869419388193098098274839869039887469869088694088018880269748398391986974188138884198195388826978058886974884801888405273983948874818846881388388276398398639839088764884818864188138884188138838852780887848088270880398874886488088025739148883914829088294887396481884818839614884881294882985741388388136858868088368868814306988680883056986929868588069588688436886883096886098588746188138838861308808838813029880883098098641309809838813095880958835098858814308808830295882980285882884309809830980982573980391883980739839488748839857480188804188138838848188746886018880188806418813888418813888468868865094206979969869748992069969139980691979969178938909426905888690789588269509809869019598518880425739109809896739198973901998957143869830980984688368868896719438838897140983098098438830980989251392970989392976889139296909799396295882909851734096958809692958940969809269869588937409698096958897460980982098096989169309749299974092880929996357489947890985748994909930974829897409809994520739893980748188199748813999206789397893980674818897481889678978925013929789392981398398039129688688391885017348688482889734884889173889388016478935885883748897488963485885883789789164838834884886488388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0522496.mids PN4.CrossLeaf.Archive.CrossStrict0522496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0522496.numeric) 44 212) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0522752.mids PN4.CrossLeaf.Archive.CrossStrict0522752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0522752.numeric) 0 192))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00051.records PN4.Certificate.Domain.DomainBlock00051.all_ok 1744 238)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1151
