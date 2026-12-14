import CrossFrames2641920
import CrossFrames2643968
import CrossFrames2646016
import CrossFrames2648064
import CrossFrames2650112
import CrossFrames2652160
import DomainBlock00236
import DomainBlock00237
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData031
namespace PN4.BankArchive.Chunk5728
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6320234; DFS class starts [2643402, 484422, 32335]; lengths [428, 1, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(4096,8192),(-5120,0),(-4096,0),(4096,8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194735589818094208499951590010975980758850909436539554102272000
private noncomputable def shape : Shape := (BankGlue.unpackShape 857 0x03614752088828852882887520880882885208808820888547208882088872088088208688088427887887288288174088508808842882588088754288288482882548885488861475208388088208882508808850888752068863888068868820880882506886388808850868808875420838808820386883868806886388842088820880882540838806388863858884088088540880868848088174528828852098088288245885088854884887542882088088248848825480884885488488361745208808828852038838808820880882450880885068868808845088850880882745088850688388088540880688688480885740880884088088478878817428820888240880880882745885885488875488858861745203883880882088088520368868836886880688688208808825403883880638886388840880885408806886884088088527403883880368865888368868840388386880638588388623888388740880638886884088068882740880884088088748088480881274508885088088450888508808874588508880588588257408808840880887480884808875480884885088088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2643200.mids PN4.CrossLeaf.Archive.CrossStrict2643200.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2643200.numeric) 202 54) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2643456.mids PN4.CrossLeaf.Archive.CrossStrict2643456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2643456.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2643712.mids PN4.CrossLeaf.Archive.CrossStrict2643712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2643712.numeric) 0 118)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1094 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5728
namespace PN4.BankArchive.Chunk5729
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6321093; DFS class starts [2643830, 484423, 32335]; lengths [744, 88, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(0,4096),(-5120,0),(-8192,-4096),(0,8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545926376614308362414011735754249972099087220528609383964672
private noncomputable def shape : Shape := (BankGlue.unpackShape 1663 0x5036712945088850880882945088850398396880881294858829458850888129748588488297408850888048848817624503883880838805318818788381885367188818876481881882188836886788845088088507883878808388245088088503883868908388458850880882645088088057898573889388964588508884858876245038836882880388388503167888917688893674818848298184884768887618288188218880318971898367888764828882884508808850762888873688248882388807883878824503883880885038189368962989038838689450888508388088264508808850738897329829890789738899645885088088458850888367142908829503983980884290588829053968839853988291408805885884088058858829174808848088740880884808867142503883880388388508808825036487884884678886718882188836487884886487288848288036488864878848836488864878848850368867888368867888038688386884205384883885388388058858825036487188298482984678886721888288278978836487884884678886728828827898036487888428867882883648884688678828850367888768883678887688803828836882688821405885885073829897382989038789387894058858805732982989738895736882989378978914088058858840880578985789821740588588503862989386890388388974053888588053689648298938689538648893868997140880588588405888053888538881408805885884088058858803167294858829488297488488762954888295882965885881762450880885038838808845885088088245885088088485882645088850880889645880884808876254088038838288408808854808848088254088088480885488488265408808848088965488488548883617429588295088829485887294588508882948588129748088488297480880881672450880885038688386880884508885038838808824508808850388388088458850888274058858850838808897408850888408808827645088088503848838488088450888508388088654088038838848088976450888503883880884588508886458850888458850888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2643712.mids PN4.CrossLeaf.Archive.CrossStrict2643712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2643712.numeric) 118 138) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2643968.mids PN4.CrossLeaf.Archive.CrossStrict2643968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2643968.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2644224.mids PN4.CrossLeaf.Archive.CrossStrict2644224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2644224.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2644480.mids PN4.CrossLeaf.Archive.CrossStrict2644480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2644480.numeric) 0 94))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1095 88)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5729
namespace PN4.BankArchive.Chunk5730
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6322759; DFS class starts [2644574, 484511, 32335]; lengths [90, 56, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(-5120,-2560),(-4096,0),(0,4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545534057755938040112388462975893320437378944971978399834112
private noncomputable def shape : Shape := (BankGlue.unpackShape 291 0x671429506398863978880839688295063971888398639712982982983978806788863972988398295406397189839863972988398067391298939298397886397291882983972988403968863978880673988863972988398291450880885078976889087894508789088507688976398890878917294508885088088294588598729450880885068968908829540889488)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2644480.mids PN4.CrossLeaf.Archive.CrossStrict2644480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2644480.numeric) 94 90)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1183 56)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5730
namespace PN4.BankArchive.Chunk5731
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6323053; DFS class starts [2644664, 484567, 32335]; lengths [544, 50, 0]. -/
def input : Box := [(8192,12288),(5120,7680),(0,4096),(-2560,0),(-4096,0),(0,4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755146655297223067310848322091924020307336923942350036688896
private noncomputable def shape : Shape := (BankGlue.unpackShape 1187 0x20453167888674888788176882887608488288268983618788816886788288513608748880878806788867288288728883670848298082987082980886702882485884880824888708248882983617887088818788167880886708588288708884536174829848874298290884829814878848729881674288208882488824878978876420888205885488808588428820858882468960858896488836718485881848818488671482884852888218488812488824878978853617048298429829588290848870429829588429588295639888294088085881729488298729480882948816702485884882458851838884588588204884858808488720488458858808488290886702451838885180838688180884588518882451384883648884867888368818688513688086883670829808808788670824888082887082882981388365888678858845187688878851768887623888828871868882045885188845718898571823998971828890488458858872045885388845386898563818298938689048588458856898290848836175084888298750488482980885298815788857298298788671058852888520488483880848820888120888250848885088812578987882570848897897508888405761838838818388768885673184881488248882388837887188836788876288828805761388328820888381886182388838876381883882388857613208488820848808832408808588488204884588578880848832188821088480881886231848818088388238188876321858882185088818832882188823688688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2644480.mids PN4.CrossLeaf.Archive.CrossStrict2644480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2644480.numeric) 184 72) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2644736.mids PN4.CrossLeaf.Archive.CrossStrict2644736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2644736.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2644992.mids PN4.CrossLeaf.Archive.CrossStrict2644992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2644992.numeric) 0 216)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1239 50)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5731
namespace PN4.BankArchive.Chunk5732
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6324243; DFS class starts [2645208, 484617, 32335]; lengths [118, 35, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,2048),(-2560,0),(-4096,-2048),(0,2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754950495867946561610811862956252439700733491316731985027072
private noncomputable def shape : Shape := (BankGlue.unpackShape 305 0x03617480929829891748889176428809258882488826488968893674129829812950888295098842982918588142987298298748298298764120858858825098858812054818885483688187884838805885487888250943883678887688288094838788509487288809814258882058853888588425888250938689098509882416896588961058858850974889098964188108858848188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2644992.mids PN4.CrossLeaf.Archive.CrossStrict2644992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2644992.numeric) 216 40) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2645248.mids PN4.CrossLeaf.Archive.CrossStrict2645248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2645248.numeric) 0 78))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1289 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5732
namespace PN4.BankArchive.Chunk5733
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6324549; DFS class starts [2645326, 484652, 32335]; lengths [29, 20, 0]. -/
def input : Box := [(8192,10240),(7680,10240),(0,2048),(-2560,0),(-2048,0),(0,2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754950495867992234233876741126528278024747071181357395763200
private noncomputable def shape : Shape := (BankGlue.unpackShape 97 0x3617092954888290958891709298298916709254189189481895481894882095488488095887092548848854888290989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2645248.mids PN4.CrossLeaf.Archive.CrossStrict2645248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2645248.numeric) 78 29)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1324 20)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5733
namespace PN4.BankArchive.Chunk5734
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6324646; DFS class starts [2645355, 484672, 32335]; lengths [667, 310, 22]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(-2560,0),(-2048,0),(0,2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754950495867992234233876741126528278024747071181357529982976
private noncomputable def shape : Shape := (BankGlue.unpackShape 1997 0x367129450839678880839850639886397298839808639788829540939672988809639729829839298409396880963978882914508885087890885409809789480987129458850888295480984882914885489876120451380848836098809486883688186885136087888086788788360972988097880967258882887288836180988108688096788845361487884788708298298148848788146788867082888708884762888288670288258882088872088829836481858848864788718588188481858853617029829488029829870294882945885398829084881708298298702982948829816702488824588518884858820848588084887028824858848829867024588508a848588245a18388a452188885a21888204858845789857a978905884858870248588588245689856a96894588588290848836517088870829829818788518788861750828885288857028824888208887088851708887082882981878805476188887618209883882188847887628888457624818388488382882648888762388882885762130880848830848805884858813883883218882180858882613883808838868876235885188858838288265888825094364729829872910989291894729887291892984762109891892189826189968876209154838889091588921095889109892609158899609189189367092951439839a9148398929095148891897290951891892910989672095a143aaa9095142a788a914278882a78892095417a991a914728897a99095418917a991488972095146a9a9146896a99095146886a991488929095148991890943654788729887885487888576482098848288482689876488828836570929189290987298298572982987885672091485388890914889209148890948872091488909189290986720918909820988720988298540976243883189091894838823848882648388880976230951488918909541891278889148893518981098923189095189189381892631098910989381896388840976238882882688809762530980948838853888382588826538888821054386893689618098948386894536188961488482989386488956318298129789297088993689651829889540936482989642982978990963297882970959899094386529889635298852978929891405885638888506896382788890863888540963828880963288271898894096880963888261045718898571088239989738894572399483889723998957239961838838997239938895409723994863888909723996309598109893899409723998909723993858899614058858850872688890878854097288809726388889409809728881548908854098948098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2645248.mids PN4.CrossLeaf.Archive.CrossStrict2645248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2645248.numeric) 107 149) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2645504.mids PN4.CrossLeaf.Archive.CrossStrict2645504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2645504.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2645760.mids PN4.CrossLeaf.Archive.CrossStrict2645760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2645760.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646016.mids PN4.CrossLeaf.Archive.CrossStrict2646016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646016.numeric) 0 6))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1344 310)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block31 PN4.Local.CapBoxData.ok31 591 22)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5734
namespace PN4.BankArchive.Chunk5735
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6326643; DFS class starts [2646022, 484982, 32357]; lengths [156, 49, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,2048),(-2560,0),(-4096,0),(2048,4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755146658290378420564537498573068081830206698024085582012416
private noncomputable def shape : Shape := (BankGlue.unpackShape 409 0x4036718918918976128891892168991893675418812982984818829588297887642518885885120888209882188825184888548882648518889648588803671509889158891578889671509288098912588891750988298936751290848829480981298298529184882985712982982987298298675120483884385885368867888804884876888209453868885368867888388409809578882108488480981088488251048848789409809758891088488510884881887521048848809486891084884809821881882951888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646016.mids PN4.CrossLeaf.Archive.CrossStrict2646016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646016.numeric) 6 156)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1654 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5735
namespace PN4.BankArchive.Chunk5736
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6327052; DFS class starts [2646178, 485031, 32357]; lengths [214, 26, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(2048,4096),(-2560,0),(-4096,0),(0,4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755146655297223067310848322091924020345116576392242693955584
private noncomputable def shape : Shape := (BankGlue.unpackShape 479 0x54076138288931892189823688189388762348185884188158858834884818832188824818882364888648188868807631209588891209588893218982109891892631891893818963888762314508885086880885409809688480981540878807887268888048848788540972888097263888884098097288831588548881548885488488321488588188215480884885480984881858826315885488815488854888318815885886381883884073688628882388873625888862485888288238688807632189821898382189823688688688763251888588251088488188518883288251888823658886518888688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646016.mids PN4.CrossLeaf.Archive.CrossStrict2646016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646016.numeric) 162 94) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646272.mids PN4.CrossLeaf.Archive.CrossStrict2646272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646272.numeric) 0 120))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1703 26)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5736
namespace PN4.BankArchive.Chunk5737
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6327531; DFS class starts [2646392, 485057, 32357]; lengths [105, 87, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(-2560,0),(-4096,0),(0,4096),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839317257718669838857830071627746627873270170416288226519048192
private noncomputable def shape : Shape := (BankGlue.unpackShape 383 0x12405381862989386895361889612982989368962989053618896108829893861829895361298298961297892974899936188962918789945038838628890838850386788963288271888890388638288925403618996129899362918896291789748899036129899612978999362971888962971594895948999403689618993629896297899036518989629189936298962975188899540386288936896278889036788967218988963278882718598878894038838288038689638278889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646272.mids PN4.CrossLeaf.Archive.CrossStrict2646272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646272.numeric) 120 105)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1729 87)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5737
namespace PN4.BankArchive.Chunk5738
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6327914; DFS class starts [2646497, 485144, 32357]; lengths [98, 86, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(-2560,0),(-4096,0),(0,4096),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746358249091527429766174887190631433258208700322535402786283520
private noncomputable def shape : Shape := (BankGlue.unpackShape 367 0x2164057318818893878957361829829829188937298972989057136882983629882989371889729895736291848929829168960889973296882918899645073298291899723993648884868990372989729897329829895073629189298291689997239936148948918861489489990372989729189973296588829658899961450872889087895072188897263888890872388894507288972388890878950723818989726388388890728897238889195409894098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646272.mids PN4.CrossLeaf.Archive.CrossStrict2646272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646272.numeric) 225 31) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646528.mids PN4.CrossLeaf.Archive.CrossStrict2646528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646528.numeric) 0 67))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1816 86)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5738
namespace PN4.BankArchive.Chunk5739
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6328282; DFS class starts [2646595, 485230, 32357]; lengths [112, 89, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(-5120,-2560),(-4096,0),(0,4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545534057755938040112388462975893320437378944971978668273664
private noncomputable def shape : Shape := (BankGlue.unpackShape 401 0x67129450639748883986397488839803967888396788850639729488298397298863972948829839729880639729883986397298298392982945063972988397886397298839806397888396788850639729184882983972988639729189298397298806397298298397886397298298392982914503983980839850673989398673929893980768896789845073989739890788788507639889763988907688976889129745088088506896398908840858859088729450880885063989639890882940588859088)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646528.mids PN4.CrossLeaf.Archive.CrossStrict2646528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646528.numeric) 67 112)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1902 89)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5739
namespace PN4.BankArchive.Chunk5740
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6328688; DFS class starts [2646707, 485319, 32357]; lengths [186, 37, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(-2560,0),(-4096,-2048),(0,4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755146655297177395384681731375727679276235969337436258988032
private noncomputable def shape : Shape := (BankGlue.unpackShape 445 0x5036471298298298712982958812982984298297188867412588825888125088088088250483818848386880483883885088088421888210885088088185884217897897882175889750880889718588188364718298298712982908929188429829788674128820898120588588088205483883889058894218882108805889180894271889788271088058899718089188036471888178875882984818298674182881528885208888428821858818842188821588578987188836471888718588298482986741828815288852888428821881884218882178978971888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646528.mids PN4.CrossLeaf.Archive.CrossStrict2646528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646528.numeric) 179 77) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646784.mids PN4.CrossLeaf.Archive.CrossStrict2646784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646784.numeric) 0 109))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 1991 37)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5740
namespace PN4.BankArchive.Chunk5741
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6329134; DFS class starts [2646893, 485356, 32357]; lengths [718, 149, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(-2560,0),(-2048,0),(0,2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754950495867992234233876741126528278024746350594422302863360
private noncomputable def shape : Shape := (BankGlue.unpackShape 1733 0x03671429508882950839808829450398398088506397188886397298880396883968812945885882945088850880882971485884588568981488488671245018388183848801883885013883688678881388368867888018388183884058856888501878818678880818824501364888486788836487298848846788867288872888364188187884818814867888467888672888788036184888168864878848836188816886485884885013670882987886720888288728829836729480882948872982986720485884588588408808588240880858848872408808588480882981367298298788672488828872882983672948588294882978867245188851808818845885188824588588488724588588485882980136886588836578885886572882887885728888361857888185881657888865728828878857288884506718288823888672481888823888067288886738888507612388823488488388381828821863888688671238882348848838821838882378871888788067182388828823888671823888288382881240588588501878971889088408850880882450718482399897368829890738897388950712399823996388897123998239968890713882399897368818298945088088507288972889088712450838808850618896388908845088850880882450386184889386481889038689386895063182981298297899631829812982978990386185889638185889450688688088506382889638288906886882914859845885983671294508885088088294503989089503967888903989291458858840895089089712948588294588588291488488671245018388388038885013883688678883688189018388388450688808850618886880688824053648187884818861488487288848187883648886184881889503617298872904889298178872982981672088828872888672048588904889204889089720488908929890361857888188165888657288885788894056738883886238888950672318818089388238882387887889067388838892140588588507188980884057368829897388990573618298829188973688298991408850888405889507288990897124508808850638896890884508885088824056384889388950631881298298990638188994058895063889906889291485984089598)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2646784.mids PN4.CrossLeaf.Archive.CrossStrict2646784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2646784.numeric) 109 147) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2647040.mids PN4.CrossLeaf.Archive.CrossStrict2647040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2647040.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2647296.mids PN4.CrossLeaf.Archive.CrossStrict2647296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2647296.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2647552.mids PN4.CrossLeaf.Archive.CrossStrict2647552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2647552.numeric) 0 59))))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00236.records PN4.Certificate.Domain.DomainBlock00236.all_ok 2028 20) (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 0 129))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5741
namespace PN4.BankArchive.Chunk5742
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6330867; DFS class starts [2647611, 485505, 32357]; lengths [139, 32, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(-2560,0),(-2048,0),(2048,4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755146658290378421261435786027150055003197173457411651956736
private noncomputable def shape : Shape := (BankGlue.unpackShape 341 0x03617542982984885298875294808848298529488298152982982978867152408808848088248885240388388038518883851888408806886882488488215488854088088488514884881881257488978975488858825740880889748897548885883671529488298529480892982951888297188588671524088088488288520438838588904868892089089215088850488985180891882175488897540890894889715885089851888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2647552.mids PN4.CrossLeaf.Archive.CrossStrict2647552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2647552.numeric) 59 139)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 129 32)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5742
namespace PN4.BankArchive.Chunk5743
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6331209; DFS class starts [2647750, 485537, 32357]; lengths [265, 79, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,2048),(-2560,0),(-4096,-2048),(0,4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755146655297177395384681731375727679276236689924371754545152
private noncomputable def shape : Shape := (BankGlue.unpackShape 687 0x503647129829829871295390888295088088291858829748188488674215088850888158858821504388367888678878843883688678880483868848386885043883678887628882884388367888678878804836887884838688150482688848688048848850487688848268880482884828842158858818821507488974889088507482889748288907897891588578884271588588971888271503883880885038689386890388388971508885088818588364729189298729105889929189429829718986742108991089921054836886788848388990154868889924108990157898994189108994271899718987210588991089929189036745188851298298298294882978867452188885210880881882188824588518884858824578985718897897485188848836475882987529189189291892978867452888521089918918924588518984818924789751898974851898488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2647552.mids PN4.CrossLeaf.Archive.CrossStrict2647552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2647552.numeric) 198 58) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2647808.mids PN4.CrossLeaf.Archive.CrossStrict2647808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2647808.numeric) 0 207))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 161 79)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5743
namespace PN4.BankArchive.Chunk5744
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6331899; DFS class starts [2648015, 485616, 32357]; lengths [78, 46, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(-2560,-1280),(-2048,0),(0,2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754950495867992234233870094986549353445382552146056262479872
private noncomputable def shape : Shape := (BankGlue.unpackShape 247 0x6729145390678886788803968839688560397298298397298298390298298603972988397298839088453906729888672988839068868856390729829872982983902982986039729883972988390882914508885076889768890884508808857068868890882971458856398984568885639088968814859848598)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2647808.mids PN4.CrossLeaf.Archive.CrossStrict2647808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2647808.numeric) 207 49) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2648064.mids PN4.CrossLeaf.Archive.CrossStrict2648064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2648064.numeric) 0 29))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 240 46)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5744
namespace PN4.BankArchive.Chunk5745
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6332150; DFS class starts [2648093, 485662, 32357]; lengths [568, 122, 88]. -/
def input : Box := [(12288,14336),(7680,8960),(0,1024),(-1280,0),(-2048,0),(0,2048),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359756794638634747833100024544563465440322256250967181783040
private noncomputable def shape : Shape := (BankGlue.unpackShape 1555 0x450364178872988172982987295088829841829812982978846712882588821888178872888671205885880882504818a48a04884838850848808812088825084880885881725888298725088088588298364718298298712982958829188429829788467128825888218887182882986712508808858825048a48a04838848850488808821588508808818588712588825088689588291880364518885178878818848518884675188885188865712882882188871888517887881883645885718829878848529884675888528886571828821888788521878978828850361729450888508396880882940885887294503968839a083985039aa03968839a294508885087890881297485888297458856898488671240518a183885a1838a5a018aa40518885182a81885018aa0188182a82a450aa026a882a768885a0aa124058857188980518789857a9718894088508808824507a9a0718a97a95a07a9a4508788088507a9a0878871245086388908850618896a9086388945088850868908824506a9a0638896a95a06a9a4506886a8088506a9a06886a82914859845885908836712945390888539088390882945390a68839088539a390a688291458858845788857390889088297148588458856898184886712450a1388a01838a183885a0a1388a450218a8218880188850a1288a0182a8218882a45a02a6882a688a214507188971889088507a97a907188971889450aa07a9738a95a0aa1458857288978845708887088857a97088871245603888960889560aa9608894568885608896882456a960a38895a6a94560a886088856a960a808829148598458859803651729488298729480882981788729829851298297881829865712408808848088240588538880538a85a8408805885288821488408808789184887128824884882188857124884882408808689480882918871828829836571294882948398291887182982985297188829865712408808848088240538885388805a85a8408805288858821488408807898184887128824888218885712488824689608894868829188718288298)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2648064.mids PN4.CrossLeaf.Archive.CrossStrict2648064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2648064.numeric) 29 227) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2648320.mids PN4.CrossLeaf.Archive.CrossStrict2648320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2648320.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2648576.mids PN4.CrossLeaf.Archive.CrossStrict2648576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2648576.numeric) 0 85)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 286 122)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block31 PN4.Local.CapBoxData.ok31 613 88)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5745
namespace PN4.BankArchive.Chunk5746
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6333705; DFS class starts [2648661, 485784, 32445]; lengths [371, 210, 116]. -/
def input : Box := [(12288,14336),(8960,10240),(0,1024),(-1280,0),(-2048,0),(0,2048),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359756794638634747833100024544563465440322616544434929561600
private noncomputable def shape : Shape := (BankGlue.unpackShape 1393 0x450364729188298729153908808853908882951888429829718884762158858815885882188188261889688762510aa0aa104838a48a048a48a510482a848a048a48a1084880848821506896a90885608a90881560888856888265107897a907897a9108789088965188188518883647291892987295108991892918942982976588884672158891892189872189189298672510a991048a9951048a99104889925107a9991089915889725106a999108991508989291890365478872982984878854829885476288828876210880881882188826188968847886728887883645788857298298788485298845672888788688567210899189218987218982986728887885036729541390aa39a1aa4103968839a390688a1039aa39a29541708887390888170398a9739a9410887881088739088829754618886139a398964188391883985489488672a5a410aa0aaa2541aaa4107a9a07a9a1aa4517a87a81087887088851aa17a87a872541aaa4106a9a06a9a1aa5416a0886a380881aa4106886a8608a816a0886a088295417688878894188170888768883672945139a91390a9951a9139a9294510899108995170a9991089929746518918939856139899618984189598672a45a10a99a2451a910a99a4517a89170898951a917a8972451a910a99a4516a0899160a98951a916a089929451708989189591208989036572941088810883908829481887294882985297648888729885672410538a85a805a85a810aa0aa410852888085881052a885a805a85a82410878908810758897a90758895a84188178887241088088106896a906896a94188108868829488672418818848188248188872481884882983657291439839089929148897291892985297189829856721405a890a99140588905a89921408907a9991488972146089960a99914868892918976214889148892189189261899688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2648576.mids PN4.CrossLeaf.Archive.CrossStrict2648576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2648576.numeric) 85 171) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2648832.mids PN4.CrossLeaf.Archive.CrossStrict2648832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2648832.numeric) 0 200))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 408 210)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block31 PN4.Local.CapBoxData.ok31 701 116)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5746
namespace PN4.BankArchive.Chunk5747
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6335098; DFS class starts [2649032, 485994, 32561]; lengths [477, 42, 16]. -/
def input : Box := [(12288,14336),(7680,10240),(1024,2048),(-1280,0),(-2048,0),(0,2048),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359756794638634747833100024544564703399251367850690851401728
private noncomputable def shape : Shape := (BankGlue.unpackShape 1069 0x1450762438831881858848388382481888264838838868867243883188185884838824838882378874888788026738488838876888672384888288382885076231485884508885088088140885088088450828808850278882a80827888318488148848588321848882148588458856898188263184881488485883818863888762314858845688856088868814588520888088452088820888520aa708880288831848814884858832184888214858845885689818826318488148848588381886388807623518885184888385883288251888826538883886882673518885184888388378875188887638886885407624388318851881884838832882481888264838838868876234851898481588938488328824818982648388388688076235416088862888160828886238a8841881088628885410278882a820aa78810aa2a7088841082882088810278882a820aa7883548848854188188481882354886885418816208889628894188188385488826354818848854788718894878838548986388876234510899189516089891089954102a89910a9941028899102a899345885189854189189189236485888541891628899418918938548882634189518985478871899189385489863888407623848882388826888276384858838863888768880762534818841881088838853888238548883882653888388688762531891488938853888238518983882653888388688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2648832.mids PN4.CrossLeaf.Archive.CrossStrict2648832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2648832.numeric) 200 56) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2649088.mids PN4.CrossLeaf.Archive.CrossStrict2649088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2649088.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2649344.mids PN4.CrossLeaf.Archive.CrossStrict2649344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2649344.numeric) 0 165)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 618 42)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block31 PN4.Local.CapBoxData.ok31 817 16)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5747
namespace PN4.BankArchive.Chunk5748
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6336167; DFS class starts [2649509, 486036, 32577]; lengths [102, 73, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(-1280,0),(-2048,0),(0,2048),(0,1184),(1184,2368)]
private def inputKey : Nat := 33132389798294470312340935765260226387082483064844432514815701288217267433472
private noncomputable def shape : Shape := (BankGlue.unpackShape 349 0x2145072399486388897239964838889073629882989736882989507239963184891848938997239963184891848938990723996538883899723996538883899450723996483883899723996483883899072399388972399388957023996345989745989938923996341899741899931899907239965388838997239965388838991457028828880885702638888263888897028828884570288268888708885702638888263888897026888268888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2649344.mids PN4.CrossLeaf.Archive.CrossStrict2649344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2649344.numeric) 165 91) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2649600.mids PN4.CrossLeaf.Archive.CrossStrict2649600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2649600.numeric) 0 11))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 660 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5748
namespace PN4.BankArchive.Chunk5749
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6336516; DFS class starts [2649611, 486109, 32577]; lengths [131, 84, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(-1280,0),(-2048,0),(0,2048),(1184,2368),(0,2368)]
private def inputKey : Nat := 33132357878204693187038950565822258615451418305817362708194269546510783901696
private noncomputable def shape : Shape := (BankGlue.unpackShape 429 0x721450364829896429829789963482984298297899036896485298893864829895603297188829714894899329788297148948999603529885297892983298297588995460348298429829718893482984298297899630297639898297639898029759648999297645989999436088906529889629896305298852988052978929829751898991456038288382880886088856032882718888328827188889603828838288088546038288382880886032882765989883288276598988946038838886038288382880882914528885928854088948088)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2649600.mids PN4.CrossLeaf.Archive.CrossStrict2649600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2649600.numeric) 11 131)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 733 84)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5749
namespace PN4.BankArchive.Chunk5750
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6336945; DFS class starts [2649742, 486193, 32577]; lengths [205, 151, 0]. -/
def input : Box := [(14336,16384),(7680,10240),(0,2048),(-2560,0),(-2048,0),(0,2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754950495867992234233876741126528278024747071181357798422528
private noncomputable def shape : Shape := (BankGlue.unpackShape 711 0x367294105396788839899150639729883989063978889929140588950789908997291408950898929148598967201453647189871298929848297884671892887288867120898921891897218918929836485788848588647887518982884288257898788536712904858899291048899729108992918967120451898513889189904588521898899210458857898990148899721045885689899104858899291089936571298929871892985297882986751208908991895218908928875218918928829588990145672348848189388248882387888672388882388857623104889910488993189018993218982108998263089018993886388826735885089838838788763888899201457364829882989736882989572399630890189938997239963888999104578885726888978899720145634884829893864829895632978829718999632982978999914056388889506382788899063888992914089590899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2649600.mids PN4.CrossLeaf.Archive.CrossStrict2649600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2649600.numeric) 142 114) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2649856.mids PN4.CrossLeaf.Archive.CrossStrict2649856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2649856.numeric) 0 91))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 817 151)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5750
namespace PN4.BankArchive.Chunk5751
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6337656; DFS class starts [2649947, 486344, 32577]; lengths [211, 55, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,2048),(-2560,0),(-2048,0),(2048,4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755146658290378421261435786027150055003197894044347147513856
private noncomputable def shape : Shape := (BankGlue.unpackShape 531 0x036752914088088408808398291882951488488188297518885188867521403588568883856888053678886718887883885367888678878838840538688853848788805367888672888788388536788876288828838814028828802568888256888840288258880526888857688882148088480881488488251407897890753888975288894078978907538889752888914884885148848788188752140880386896388940838806388963889148088408860888214884881882951848883675291048899129892951089918929751898189765210438568885368876888388991042882788899120890899251048689991089951048899189265104878999108999651089918951898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2649856.mids PN4.CrossLeaf.Archive.CrossStrict2649856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2649856.numeric) 91 165) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2650112.mids PN4.CrossLeaf.Archive.CrossStrict2650112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2650112.numeric) 0 46))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 968 55)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5751
namespace PN4.BankArchive.Chunk5752
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6338187; DFS class starts [2650158, 486399, 32577]; lengths [592, 49, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(2048,4096),(-2560,0),(-4096,0),(0,4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755146655297223067310848322091924020345116576381247846117376
private noncomputable def shape : Shape := (BankGlue.unpackShape 1281 0x145067348218884288218588823848883278887248188886734821888248180894882384883883278887248888036748888762481888288268883672888867248188828827888506732145885884588508808814884882140885088088450880885076888768880878814884858823148848814884858838188372184888218887214858845885088818821848886732145885884588508984188188214588508884058895076888908914884858823418818814884858831881883721848882188872148588408958818821848880673215885488858825148848818851888235885188838832788872185888288673251888588251808918851888235885188838832788827518888788450763248185884882418815885088848188324888248188823648886481888638887632481894882418910899481893288248189826348848189388638880736248888624858882488823688688388367248882882887624851898824888268885076231456088885608886088845088088560788788088608881450726888872888088507263888887263888880726888872688885407268888726888870263888826388880828847088870268882688808831485885488814588588548788488321488485881882145885608898546886088948688158858826314858848588145885885488488318814885886318818838876231405889506889089910457888572688887889931485889154880899321488918921408950898915889263148588914089588931891488963189189388076235148848818851480884808818835885188832588825188882635885188838863888762351089918951048899189358851898325888251898826318918938863888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2650112.mids PN4.CrossLeaf.Archive.CrossStrict2650112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2650112.numeric) 46 210) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2650368.mids PN4.CrossLeaf.Archive.CrossStrict2650368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2650368.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2650624.mids PN4.CrossLeaf.Archive.CrossStrict2650624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2650624.numeric) 0 126)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 1023 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5752
namespace PN4.BankArchive.Chunk5753
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6339468; DFS class starts [2650750, 486448, 32577]; lengths [131, 109, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(-2560,0),(-4096,0),(0,4096),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607660314937550474024418813239132483478576245243256300678180864
private noncomputable def shape : Shape := (BankGlue.unpackShape 479 0x21450736298298294868997362982982968990376298897294889376298897296899507362914894892918829614894899973629148948929188296148948999073629588298296588997362958829829658899450732964888296488997362948829829648899073298296899732968829689950723993614894891886148948999723996314899148993189990723993658886518889972399361898618999145072388897238889072889723888950726388388688972638188388688907238889723868889450723888972388890728897238889507263818838868897263189189388688907238889726388889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2650624.mids PN4.CrossLeaf.Archive.CrossStrict2650624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2650624.numeric) 126 130) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2650880.mids PN4.CrossLeaf.Archive.CrossStrict2650880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2650880.numeric) 0 1))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 1072 109)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5753
namespace PN4.BankArchive.Chunk5754
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6339947; DFS class starts [2650881, 486557, 32577]; lengths [147, 118, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(-2560,0),(-4096,0),(0,4096),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053409710967151598088875551109614429338963002379772887711117312
private noncomputable def shape : Shape := (BankGlue.unpackShape 529 0x2714503629896294878993648298962948789903689629488936298962948895036297188896297148948999362971888962971489489990362989629718899362989629718899450362978896297481889936297889629748189990362989629789936298962978995036297188188962971459895948999362971891899629714089999903629788962975188899362978896297518989997145038628893689628890386893868950632882718888963278882718887889063828896382788894503689627888936896278889038628893862889506327888271489598878896327888271898788906382788896382788891405885288859028823898405288852888590288288)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2650880.mids PN4.CrossLeaf.Archive.CrossStrict2650880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2650880.numeric) 1 147)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 1181 118)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5754
namespace PN4.BankArchive.Chunk5755
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6340476; DFS class starts [2651028, 486675, 32577]; lengths [631, 119, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(0,4096),(-5120,0),(-4096,0),(4096,8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545926382600710414167519845057094723553009628768560169902080
private noncomputable def shape : Shape := (BankGlue.unpackShape 1499 0x03671542908829086398842982908852940880688639882948088129548088488295480884881729458858829548848872954884882954888167250438688368867888436886788288365788858867518885288851828884083880388386884508387880838850387883678887688803883882540838789038837897298940880838840858850878908827504838843883868904884838897540880838848088509488084886725403688768883678887652888828803678886751898588578883657188885788865721888288788572888840388388038838588540388387880368876888367888762888840880388388254038838789038298372989729894088083885408808789480882750438838843868938652988904884889754088083884808854808848836714295083980882950639886397888083982954039839806397888639788840880881295408808848088295408808848812974088058858804884882975480880885088088176254036548888657888548883648886578884858803657188885188865718288288788521887888365718888298765188851888526898840388388038518883858854036887688836882688803678887628882887638288388238884038838803878873888254038689386890368962989368962989403883880388388540838803868938689408808826540378972989378972989073298298973298298940388388038878996540788788072889728894088088504884880488488765240365788858857648882887883657888588516788891890365718829878857888567128828828871882987688188365718918918915889576189189128891788940378872888326888728880763288288388238887625388883882388824038838803851888138894081890388189254038629893862989036896529889368961298994088038838854038838803883868940880882654037897298973829890732982989725399838890483884878996540880789789048848850488488088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2650880.mids PN4.CrossLeaf.Archive.CrossStrict2650880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2650880.numeric) 148 108) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2651136.mids PN4.CrossLeaf.Archive.CrossStrict2651136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2651136.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2651392.mids PN4.CrossLeaf.Archive.CrossStrict2651392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2651392.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2651648.mids PN4.CrossLeaf.Archive.CrossStrict2651648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2651648.numeric) 0 11))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 1299 119)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5755
namespace PN4.BankArchive.Chunk5756
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6341976; DFS class starts [2651659, 486794, 32577]; lengths [305, 0, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(4096,8192),(-5120,0),(-8192,-4096),(0,8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545926376614308362414011735754254923934802225775623303880704
private noncomputable def shape : Shape := (BankGlue.unpackShape 609 0x503671425888250888588245885088845885088812488488254888588172488488208887204888088208887614258882508808858824588508788088458850888124858848824588508885488812648588488648882648588508886588836714208882508808858824088058858848588124808848824808848817248848824888724808848828876124088508688088408850880882405888507887880884588508882148088408805888148848088162480884882480888264088088088648880317624884882882688688762588588288268868817624858848824888264888688726485885886488826588868831672485884882488827488878876248588488248882648886881762458850888485882480884882648588488648887264588508884858864858848826488088688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2651648.mids PN4.CrossLeaf.Archive.CrossStrict2651648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2651648.numeric) 11 245) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2651904.mids PN4.CrossLeaf.Archive.CrossStrict2651904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2651904.numeric) 0 60))
private noncomputable def domainPart : Key.Checked := Key.empty
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5756
namespace PN4.BankArchive.Chunk5757
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6342585; DFS class starts [2651964, 486794, 32577]; lengths [793, 18, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(4096,8192),(-5120,0),(-4096,0),(0,8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545926376614399707660141492094806600582829385504874393788416
private noncomputable def shape : Shape := (BankGlue.unpackShape 1621 0x5076312450868808850688673888808678884508808850868808825406886788806738888673888840880788678885408808788408808812450788763888808788507618888762381888388688078876288885408808788408808825407628888762388888076238189838868876231881883883886884078876888076888762388888540880788768884088088312458850888408858825480884885488088125408808848088548088488254088068967889408808854808848836124588508885488488254808848854888124859808825489858816254808848088548882548948858862540880884808854884882548948858876312450638886388806886885067388886738288838806788867888450880885068868808824506788867888068868850673828883886738288838806788867888540880688688408808812450763888876388868807688867388885076238188388388628887623188188388382886238888076238888288762388838868854078878807688876888408807887882540762388838828876238888288076231881883882388826888762318918938823888268884076288887628888076238882882887623888828854078878807688876888408808831245885088088458858824588508885488812450880885067889678890885480884882540880678896788940880885480880886132450880885088088458858824508808850878908854884883245088850880884858825408808840880885488088312408859848824859858812408859854898205885885880736124588508808845885882548088488548881248588088254888588612450880885087880884588508882540880878848088548088488125488488588254884885881362548885882588826458858858865888362548885882588826548848858865888367124508885068880885480884882540880884808854884881254884885882548885881270488488088708887250888088208887612540788388076888768884088088540880880882540878807688878840880885048848808812504884880880588825048848808858812654808808805885886588826508808808865888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2651904.mids PN4.CrossLeaf.Archive.CrossStrict2651904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2651904.numeric) 60 196) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2652160.mids PN4.CrossLeaf.Archive.CrossStrict2652160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2652160.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2652416.mids PN4.CrossLeaf.Archive.CrossStrict2652416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2652416.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2652672.mids PN4.CrossLeaf.Archive.CrossStrict2652672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2652672.numeric) 0 85))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 1418 18)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5757
namespace PN4.BankArchive.Chunk5758
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6344207; DFS class starts [2652757, 486812, 32577]; lengths [679, 106, 0]. -/
def input : Box := [(8192,16384),(0,5120),(0,8192),(-10240,-5120),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]
private def inputKey : Nat := 37316124046266593192927139969640904725284933166541739871692839908007655530496
private noncomputable def shape : Shape := (BankGlue.unpackShape 1569 0x674502939176488488648840880887468868864884858829397148848816488488486880293917680886088048886788784882939176886887868850293961745885088845885884578885788788714088508808845885088814058885088088458850888293974158856888165880885680886886148588458850888415885881508885088802939167485884858874088088408805888647885887485884858829396174885885488874188188148588485884502939167488488740880884858867488874858848829391674884884788788674888478878802939167088088704888088678874888293916788788687885029391674588588458858874508885088088458852980887645885884588529886548884588588293967154888548298488154888529887145885088088458852982981548298488529829802939167480880488874088058884088088674884887485884858829396175888758881748588548887485885887405293971068868840886881064884886488840886088829391704868880468868848874808846886885293976188188164884886488829397148881480884880529397164088058880485884884608886058880881640588805298858840588805882986458850888408808829391740688806588868840658886886058858805888746886588088465888658858852939764188108808841881886410880881058829802982981408802988408808829397410888108868814068886088088468865882984052939167480884088088074884884878867485884887088088293916704888048880748848848788674885887488588295391407888076886886884298678829839164878847887886788482985029139746058880886508808805882986450888529808840588829088397645885298840882986458829829088293916740880588298408829088047887298298294886742982908829088297088802939176405888058858840880588588640880588588054884885488876458858848588648588529882939174680886088088642982982908874688296886298298)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2652672.mids PN4.CrossLeaf.Archive.CrossStrict2652672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2652672.numeric) 85 171) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2652928.mids PN4.CrossLeaf.Archive.CrossStrict2652928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2652928.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2653184.mids PN4.CrossLeaf.Archive.CrossStrict2653184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2653184.numeric) 0 252)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 1436 106)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5758
namespace PN4.BankArchive.Chunk5759
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 6345780; DFS class starts [2653436, 486918, 32577]; lengths [678, 13, 0]. -/
def input : Box := [(8192,12288),(0,5120),(0,8192),(-5120,0),(-8192,-4096),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052119615269871469966215409309565471311902923579392
private noncomputable def shape : Shape := (BankGlue.unpackShape 1381 0x5237106588485886588488650880880548884881605488488588054884884588588654880885408808840880887106542982984298298452882882588588654829848845885288288605429829842982985482984880452882885288288458852888160524884882488488542882882488488045288238838825838858388452882885288283886504288288428828804288288488540288288028828804288288428828831746088058886058880588864028880588588402885880582885887465880886508885088864588528884208885288088174602588588528880258858828860528828388528828802583885838852882886402588588258858802583885838852882884025838188583818825885880253883818853883818825838858388746205888088205888088650288288028828802588588528828864250880885885208808820880884205885880588820588588058858823176058880485884886054888588054884885488488670880588870588805885886170542982984829854884880524884882488488528488284887054884885488805428828848854884887104528828825885838845885288288045288288528828845885881025438838843883884538188381885381883816888542882838824884838805428828843828828854288288482883176048848804588588488604588588488045885288288458858867480884858874088088408805888176045288288528828845885288804528828852388381882388381884528885288288604528828852388388238838845288288528828804253818838178885381883817888523816888381688823816888381687888452388388238838852381883818823818838188674058858805288858840258885880528828858874025888288052882885288840258858825885880253883885885288288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2653184.mids PN4.CrossLeaf.Archive.CrossStrict2653184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2653184.numeric) 252 4) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2653440.mids PN4.CrossLeaf.Archive.CrossStrict2653440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2653440.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2653696.mids PN4.CrossLeaf.Archive.CrossStrict2653696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2653696.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2653952.mids PN4.CrossLeaf.Archive.CrossStrict2653952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2653952.numeric) 0 162))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00237.records PN4.Certificate.Domain.DomainBlock00237.all_ok 1542 13)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5759
