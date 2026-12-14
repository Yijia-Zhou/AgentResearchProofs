import CrossFrames1988608
import CrossFrames1990656
import CrossFrames1992704
import CrossFrames1994752
import CrossFrames1996800
import CrossFrames1998848
import DomainBlock00162
import DomainBlock00163
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData025
namespace PN4.BankArchive.Chunk4224
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4697773; DFS class starts [1989432, 333276, 26200]; lengths [403, 40, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,12288),(5120,10240),(-4096,0),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659432170802960389995218677628137134861168156889088
private noncomputable def shape : Shape := (BankGlue.unpackShape 885 0x613574029880298840288802869828874029698298940286982880269188691589828698570482884884028880288288704269869894288940269869188288026918869158958928698357428828842882808874209808894028828820880698857408808840880288874028828894028880286982881375402868828820880687988402683886588380882880236886887965893882188188405268868488268488618848188528828488502687886588781882868802613888381886138058885838831088801788882688688750426886858826886879842882880426188108886058880158888265891798589658979018884288268868805426886805888268158886581880581883884261884818860188801488488488261580885881038980389861058388805888015388388538838813888452882868852688688268868088375420880688820880688842088016888820688688061881883884250880880568816888588520880681888026818816838868826881887504286882868842882884026881688828802681881683886882688688054286882688681884268868188261881389816088038886884528828852882688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1989376.mids PN4.CrossLeaf.Archive.CrossStrict1989376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1989376.numeric) 56 200) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1989632.mids PN4.CrossLeaf.Archive.CrossStrict1989632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1989632.numeric) 0 203))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 1500 40)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4224
namespace PN4.BankArchive.Chunk4225
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4698658; DFS class starts [1989835, 333316, 26200]; lengths [560, 90, 0]. -/
def input : Box := [(4096,8192),(0,5120),(12288,16384),(5120,10240),(-4096,0),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659432170802960389995223629463852140108182076805120
private noncomputable def shape : Shape := (BankGlue.unpackShape 1299 0x631570428828824884884028828802698698288704269869588924894894026948869488288026958969538892698693885740288802882884028880288288740286982889402868828802691886918826988157024884882488804288269869848288702469588946958892489489042694886938926953889695389942882698698570248848828804288288482887042869892489489042688688269188691884288288317052468788687984681886588795882460588803888796589038884605888079887906589188688524688688468868824688188468879388054268048886588518808826587887588058886587887058880588842648188104888488648058880418813888826015838858388188031788817887887886057887818878807188138838878854268868388268388683884268868820688803888750426886882687886878824868848388042168881688826188179886188179884288238838804526886818821688816888526813888618817888216088038886881608807888688452882885268838821883881705246805888687958846805888687958824605838880318818886790589807938589798460389803798980796589389687985248848824088388468838905426803888658830889265808805788388388658389075883893894260481888014838848838860348898034818893892061538838835888137887858837887886388318818806358788937588188963893788952486884688688426883892068883088970524688683884688683892416888163883886884618818831688895248848824838848805426818868389268138886389318894216808881680888216038880388868816389038986885428828842882688389)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1989632.mids PN4.CrossLeaf.Archive.CrossStrict1989632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1989632.numeric) 203 53) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1989888.mids PN4.CrossLeaf.Archive.CrossStrict1989888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1989888.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1990144.mids PN4.CrossLeaf.Archive.CrossStrict1990144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1990144.numeric) 0 251)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 1540 90)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4225
namespace PN4.BankArchive.Chunk4226
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4699959; DFS class starts [1990395, 333406, 26200]; lengths [625, 81, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,16384),(5120,10240),(-8192,-4096),(-8192,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919600179532033265382114773497794472187065618336686555136
private noncomputable def shape : Shape := (BankGlue.unpackShape 1411 0x5263714028880588288425888258881409828842882887104288588485884288209881409809842882887314025885882588588052882868852882884509288098520980980928814025885882588588052882688687885288288409258880925885883140288288028588288450980985209880981402888058288588409288092886371408852880884288288140985809848288714088580884288582881485884828873140528828825885880528826878868788528826886884092588820958850980981405288288582885028828802687886878826886884092882095885098098314028828805288288582884095882098098140288805828858842882098098276134058858850288802882884058288588502882880269869788288340980958840985098092881340528828788582880256878876818885687188876188148388868825878856887688840528788278876888528828805276818886788748188827618814838981887648188418813888486885278868788276888768481888340958809258858840928809528828788613409809588409850980984388309820985881340288802588588288402888052882885884309809830958809288671340582885885028828802698697882884058288588502882880269788697882884309809835098098528809288134098095884098509809834809848258858871430526886882768887688852882880527887882768887688852882883052678874818886788748188827648188481388868488764818848138886848852687886878827684888768488805267887481888678874818882764818841881388848688764818841881389389486885268788687882768481888768481884884309528828809258858830952868827886880952688688276888768883140288288052882878952882884098092884102888098102588588528828809288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1990144.mids PN4.CrossLeaf.Archive.CrossStrict1990144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1990144.numeric) 251 5) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1990400.mids PN4.CrossLeaf.Archive.CrossStrict1990400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1990400.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1990656.mids PN4.CrossLeaf.Archive.CrossStrict1990656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1990656.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1990912.mids PN4.CrossLeaf.Archive.CrossStrict1990912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1990912.numeric) 0 108))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 1630 81)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4226
namespace PN4.BankArchive.Chunk4227
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4701370; DFS class starts [1991020, 333487, 26200]; lengths [367, 0, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,16384),(5120,10240),(-8192,-4096),(-8192,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919600179532033265382114773497794472187065618336954994688
private noncomputable def shape : Shape := (BankGlue.unpackShape 733 0x5236174088588482887428828845882887140288288052882885288845028880885028828802888140880288288450888508808861740880884808874088088480887140588805288288588402888052888288140880588840880288863174088582884828874288288482887148588485881488488371402885880528828852882884052888528882058858805885881408802882884058880288288714058880528828858840288288025885885881408805888408802888276134588508808845885088028883480884088058881340588802588588288405888052882885883408802858828840880285885881346886588028884688658805888364884808846886088088763415888150880288852882884158828815088028885088088314058858805288278878852882884058880528828858841058858802888105288278878852882880528828858836418815882884108808810588588058886418815885884108881058858802888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1990912.mids PN4.CrossLeaf.Archive.CrossStrict1990912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1990912.numeric) 108 148) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1991168.mids PN4.CrossLeaf.Archive.CrossStrict1991168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1991168.numeric) 0 219))
private noncomputable def domainPart : Key.Checked := Key.empty
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4227
namespace PN4.BankArchive.Chunk4228
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4702105; DFS class starts [1991387, 333487, 26200]; lengths [589, 100, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,16384),(5120,10240),(-4096,0),(-8192,-4096),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420527281321161710963772134275098991969207828132308774305792
private noncomputable def shape : Shape := (BankGlue.unpackShape 1377 0x263175428808840880288288452880985298092987425885885288288428852880981754088088402888028828854288098409809288752098488409809845828852880987134502868828688026878868718882688687885028688286882068138886818806188158738887886815878878850426886882688685884286882868840268738986875818848826886878802658815878838965818851788817388488738882687886853887188188340952882868820958850980968189509428828809428688268868189134052882868852882885028688286882068789688068718896878945028828802868828850286882880268718896875848188926878968748893409528828820958850980984095288288509288092868863175428828840288288028698288452880985288092887524884884288209809845828852882881754288288402882880288288548288409809288752488842882098098458288582887135420688688068868820681886838806818868840268718848867887158881882687488868738880265818815788738848858788658188153887388488587882658875818815888658853887388188540268868826888026858388685882688688402678875848188485886588758481884882687388868758880265818851788788173848848388738848865818851389817389389738938926588538873883886588538937889352409809688409809842096880968820968189096817889524098098409809842096878809687882096813889096815889314502882880268868789288502688688268868802678971488896198715888926874889687588945209809809288520980980926886881450288288026878968789288502688688268880267897584818896789758481889268748896875889452098098209809852098098092688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1991168.mids PN4.CrossLeaf.Archive.CrossStrict1991168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1991168.numeric) 219 37) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1991424.mids PN4.CrossLeaf.Archive.CrossStrict1991424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1991424.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1991680.mids PN4.CrossLeaf.Archive.CrossStrict1991680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1991680.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1991936.mids PN4.CrossLeaf.Archive.CrossStrict1991936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1991936.numeric) 0 40))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 1711 100)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4228
namespace PN4.BankArchive.Chunk4229
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4703482; DFS class starts [1991976, 333587, 26200]; lengths [367, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,16384),(5120,10240),(-4096,0),(-8192,-4096),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420527281321161710963772134275098991969207828132309042745344
private noncomputable def shape : Shape := (BankGlue.unpackShape 735 0x263174508808850880884528808850880887045885884858840880588817548840880884588580887058488588058488588371405288286885288288052882688683885288288024588588458858688452882882588588140528828858805288286885288288045288825885884588288714052882868858288052882688683885288288045288288528828688458858288140582885880528828688582880458852882884588588631754288288428820880884582885288208887524884884288288428852882881754828840880884588580887548840880884588580883715042688826886882488488402687886878828802683886838826886884205885885088068885028828802688688288145028828802882885028828802688688288402858828805288288528828871504288288428828804268868826838868389428828805428828842882688688542882884288288140528828858805288268868858288405828858805288288588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1991936.mids PN4.CrossLeaf.Archive.CrossStrict1991936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1991936.numeric) 40 216) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1992192.mids PN4.CrossLeaf.Archive.CrossStrict1992192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1992192.numeric) 0 151))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 1811 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4229
namespace PN4.BankArchive.Chunk4230
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4704221; DFS class starts [1992343, 333588, 26200]; lengths [101, 71, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(5120,10240),(-4096,0),(-4096,0),(-4736,-2368),(0,4736)]
private def inputKey : Nat := 37316251725651592722985452188978343262816272577387814533496532482145120174080
private noncomputable def shape : Shape := (BankGlue.unpackShape 343 0x7345028698288026917898691487388948788218869481885206918880691584885886918820169328858969385891693858969388069147385899934894788969147388894788954026978869788286980269581389869581483884882695886958188402691748389974888694718887158388588198269148886948718880269135789993589969154738899954788992691538995896915489954899439509298092983950929694889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1992192.mids PN4.CrossLeaf.Archive.CrossStrict1992192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1992192.numeric) 151 101)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 1812 71)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4230
namespace PN4.BankArchive.Chunk4231
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4704566; DFS class starts [1992444, 333659, 26200]; lengths [569, 35, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(5120,7680),(-4096,0),(-4096,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643267079834902736546804084332352644768302696817496178688
private noncomputable def shape : Shape := (BankGlue.unpackShape 1207 0x4025618871388818876138881384828838488168488688567148881887143883858288384881483884887614388358858088483858814380288832808820588805878858843883288280986481388841881380883882568718887168388688481885678874813888488764813888418813808838846881688688250613858788388312878881728588288728886188138788788031628788278874888628788287881672858488482887248845885808828485886728588488728485882848813768868867288872808848863878873828088388506153883788748848853883788788137528828488485828875482882488408806888458288582808837582885848875288248848848582886158738887588817305888580288834884808873288058883848801637258488458858088458828589754280882808842088069882069880693815898693818845828852809893724088580884058858850880381888428088208805885887245088038788850388803828188382884056873888736886488481884838856887384888506385883815828858868381880361881288861287588872888172848828488728488288376888761880188810888420588805885882508803888057683889738489957887388963745885828848589745828098528820980984588528893724858840985809842882809874258098509809825098098509809138688942098098258098509809817634808804588582884883028488488042858825885838848288346886808846808860589802858887634808848058883048288804288285884886483808834884802888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1992192.mids PN4.CrossLeaf.Archive.CrossStrict1992192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1992192.numeric) 252 4) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1992448.mids PN4.CrossLeaf.Archive.CrossStrict1992448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1992448.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1992704.mids PN4.CrossLeaf.Archive.CrossStrict1992704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1992704.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1992960.mids PN4.CrossLeaf.Archive.CrossStrict1992960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1992960.numeric) 0 53))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 1883 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4231
namespace PN4.BankArchive.Chunk4232
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4705774; DFS class starts [1993013, 333694, 26200]; lengths [192, 32, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(7680,10240),(-4096,-2048),(-4096,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643267079789230810393505850920432688991661162528564592640
private noncomputable def shape : Shape := (BankGlue.unpackShape 447 0x052671588848871348893894813898674188581884818874158388388153883088029883588580984188158388388276143893298938913482908893482989416888163893896838976413858838813580288850880298835809858098413058880588588309809813025878856887486888258858788052968788297486818885298297488830928588095829846188138886135885883881302888058883098098526788710888867488874088015888848188276148881480389848389481688876418810588808841038880881032885883880388846886188103888088)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1992960.mids PN4.CrossLeaf.Archive.CrossStrict1992960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1992960.numeric) 53 192)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 1918 32)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4232
namespace PN4.BankArchive.Chunk4233
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4706222; DFS class starts [1993205, 333726, 26200]; lengths [160, 33, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(7680,10240),(-2048,0),(-4096,-2048),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192447107650604069659588515601721031437502042419514608467968
private noncomputable def shape : Shape := (BankGlue.unpackShape 385 0x0261538937889358788913758290882958488937582982958896517388488788173480884808843883809873488488483881573408808840880884388308808873402868828820688806858188688402968587882980296858178882968588430880298832088068789802968789298753488098342809820980984098092985438838843809832809809826158788583891758389038987389088651088810748887880788817504888043883884880548848388488705834884885880584888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1992960.mids PN4.CrossLeaf.Archive.CrossStrict1992960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1992960.numeric) 245 11) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1993216.mids PN4.CrossLeaf.Archive.CrossStrict1993216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1993216.numeric) 0 149))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 1950 33)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4233
namespace PN4.BankArchive.Chunk4234
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4706609; DFS class starts [1993365, 333759, 26200]; lengths [35, 25, 0]. -/
def input : Box := [(0,2048),(0,2560),(8192,10240),(7680,10240),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687147560502340332535874294521954025095168
private noncomputable def shape : Shape := (BankGlue.unpackShape 119 0x16372954884088088429829589973294058389588506888038929893429088295088088963729584884829589937294580985098098429829580989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1993216.mids PN4.CrossLeaf.Archive.CrossStrict1993216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1993216.numeric) 149 35)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 1983 25)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4234
namespace PN4.BankArchive.Chunk4235
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4706729; DFS class starts [1993400, 333784, 26200]; lengths [84, 66, 0]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(7680,10240),(-2048,0),(-2048,0),(-2368,-1184),(0,2368)]
private def inputKey : Nat := 33132357876743462843676193084512385809110584752867918637504257505909796782080
private noncomputable def shape : Shape := (BankGlue.unpackShape 299 0x17543028828802969829832088069581886880296958148882968843206988069487188868488029694788715888829684878832069318812988691880691358954899358958969105898038880296951478994899296905188958943509809850980929853209809809298973542882809842098098209809169895409809298409298092969109894358098580983528098950989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1993216.mids PN4.CrossLeaf.Archive.CrossStrict1993216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1993216.numeric) 184 72) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1993472.mids PN4.CrossLeaf.Archive.CrossStrict1993472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1993472.numeric) 0 12))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00162.records PN4.Certificate.Domain.DomainBlock00162.all_ok 2008 40) (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 0 26))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4235
namespace PN4.BankArchive.Chunk4236
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4707028; DFS class starts [1993484, 333850, 26200]; lengths [648, 260, 22]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(7680,10240),(-2048,0),(-2048,0),(-1184,0),(0,2368)]
private def inputKey : Nat := 33132357877230539624731724770820281068722237580219845118920643390877848322048
private noncomputable def shape : Shape := (BankGlue.unpackShape 1859 0x1734205687388876483883848188486885688768488850648587887418815838838848188687481888076418813858838841388388132808820880588838285884688618813828838874680886188013888848680882506583883281881295882986828188032188617888178878829617588878817485884887488832868188612988297188850651881378872888387881537887288837284884887248848088482808835878857887284884886581088815088038788858038880613725885488480884828589752488480882480884088069a6984582885288937285848848288752848842882809845885891372485884580885088038884280882805888724580885088028a84506848880a4878850a68388a42088058882580885076889807a978937248845885809848285887245885809845098098509809189428098258850980986103728887584884887388803788758887887013284882488485883288284881382883880134884828838488138884052964858718887458188518812908838948581882976415888153893298958389413298938912930584878858893290989468188615888132989389529648874805888829764801888401888012958829818848680188850296514888174298290884829874829848851729480884829872948848817294038938903688938942908829038938972943893098943892938929658017888805178881729488488729885817888029617542903898290369893894290369a9368892903a9369a9453893290989529093899754329892930989429309892930989453893895293899172945036aa936848890a34788a950a36aa9a42930587a95889290357a9a95376888937a99729435098091899530918993091a99429309892935098091899296017548298429829389458858975488482984858917584884887588807142953893892953893068889429583892953893891429389295389389429829389714298295884858814829848843025885768897486889258858805297688929748681889529829748883205768388973188489957887489905765848814838848388974619813888995768188874188990529765848198415888158293995838992974619813298938999529768048588892974068889973425098098509189091768889520980916858892091688909163809873809838894095296818929176888950929168580989092916098097889430928588095829832509809850980917899509291788909291748999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1993472.mids PN4.CrossLeaf.Archive.CrossStrict1993472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1993472.numeric) 12 244) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1993728.mids PN4.CrossLeaf.Archive.CrossStrict1993728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1993728.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1993984.mids PN4.CrossLeaf.Archive.CrossStrict1993984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1993984.numeric) 0 148)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 26 260)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block25 PN4.Local.CapBoxData.ok25 600 22)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4236
namespace PN4.BankArchive.Chunk4237
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4708887; DFS class starts [1994132, 334110, 26222]; lengths [144, 33, 0]. -/
def input : Box := [(2048,4096),(0,2560),(8192,12288),(7680,10240),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687147560502342808415952865282503957563392
private noncomputable def shape : Shape := (BankGlue.unpackShape 353 0x21673058889408838973029485884889034889483896730889389730294888934889617054388388438298328698296985488483884038880538895897053884388328829858488403888035895895897104325885878852982907888325806888568088076818818885296808829061887188868843288588358858298034285885288281884582985298291088843883588588104328858832588588529829789438838588043883285885829848388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1993984.mids PN4.CrossLeaf.Archive.CrossStrict1993984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1993984.numeric) 148 108) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1994240.mids PN4.CrossLeaf.Archive.CrossStrict1994240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1994240.numeric) 0 36))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 286 33)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4237
namespace PN4.BankArchive.Chunk4238
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4709240; DFS class starts [1994276, 334143, 26222]; lengths [127, 73, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(5120,10240),(-4096,0),(-4096,0),(-2368,0),(2368,4736)]
private def inputKey : Nat := 37316315567779454097811549333085859844525013404849660072404939505430293397504
private noncomputable def shape : Shape := (BankGlue.unpackShape 399 0x430257897481889576848897486818892588578974889052768897684818892748169889748619813888952876889274889748188930526198173889789619789714388385828848388921734894899736886848997146938098946838899251789789713848938895761881488897143889489905267198971483893899674198195889741583883881538830980993588580989271436989946838999746193881309809830980989952768148889674858897418810588808892714088948997416808868899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1994240.mids PN4.CrossLeaf.Archive.CrossStrict1994240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1994240.numeric) 36 127)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 319 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4238
namespace PN4.BankArchive.Chunk4239
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4709639; DFS class starts [1994403, 334216, 26222]; lengths [111, 85, 0]. -/
def input : Box := [(0,4096),(2560,5120),(8192,12288),(5120,10240),(-4096,0),(-4096,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919606165934085018890224076337594165952332348182992273408
private noncomputable def shape : Shape := (BankGlue.unpackShape 391 0x6374509809288520980982091890916978894509809850929897450928809286985092880921693899169589945098092885092889734092568817889568189176888952096818909618917388892091638873888909167384884887348848098384889409526878868718982176888917684838848895092618917889615889170980989092163788973098938991670958848098709388409809893409258858809258178995168891768899409528828789095268189618917899217688991748999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1994240.mids PN4.CrossLeaf.Archive.CrossStrict1994240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1994240.numeric) 163 93) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1994496.mids PN4.CrossLeaf.Archive.CrossStrict1994496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1994496.numeric) 0 18))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 392 85)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4239
namespace PN4.BankArchive.Chunk4240
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4710031; DFS class starts [1994514, 334301, 26222]; lengths [176, 128, 0]. -/
def input : Box := [(0,4096),(0,5120),(12288,16384),(5120,10240),(-4096,0),(-4096,0),(-4736,-2368),(0,4736)]
private def inputKey : Nat := 37316251725651592722985452188978343262816272577392766369212258305099419369472
private noncomputable def shape : Shape := (BankGlue.unpackShape 607 0x1743502691886948188269869802694718881758897886947188817588978826948718886948718885026948588694858826986980269471888715838858819869471888715838958819826948718886948758188853026951881488488695188148388488269581886958188026951881487894886951881483894882695814888695848188302691475388999475895899691475899947589589926914758989478896914589947889026915473889995478899691547389999547889926951478894899695418899435092880928488509288092488488350926948869488950926948869488974350928809269869852098098092691896918935209698096980921694899691489950926986980926914788996914788994350980928852098098209809835092889520980989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1994496.mids PN4.CrossLeaf.Archive.CrossStrict1994496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1994496.numeric) 18 176)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 477 128)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4240
namespace PN4.BankArchive.Chunk4241
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4710641; DFS class starts [1994690, 334429, 26222]; lengths [523, 74, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,10240),(-4096,-2048),(-4096,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643267079789230810393505648101288488189962170069971648512
private noncomputable def shape : Shape := (BankGlue.unpackShape 1193 0x35026714888481887145838853883808843883858841881583883886714858884818871458388538838088485838841881583885882674888741881588848188674888741881588848188027614388358088580288848358858814308805888305288288588052688688274888748688852882884380983098095886418813858838841388813088058883809867143883580885808848385884188138838871430880588830582885885028928902748889289438098309850980984138881308805888380982764188138838841388813088058883808846886188138886471888713883881887410888130880588838088481088850267418858188485887415838858815388306888068288853883098098418815838858867548848188485818874158389583891538930889538938941881583895838926748588874018885088018884818867485888743895389018884838902764158388588153088088306928880692886885388309809841305885880587885883098098130526878868788274868188874868188852882748887488850268788687488828688072486818848681884828872486884868848835098092885092880928846188138886158388588130588588058858830980987641358893891530889302898953893289941305885889328991350268892890274868889278899325098098994618813898613588938913028958893289927641881058880588841038880881035828858288388035885888468861881038880887641881058389805888410389808810358893890358893894683896138981389088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1994496.mids PN4.CrossLeaf.Archive.CrossStrict1994496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1994496.numeric) 194 62) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1994752.mids PN4.CrossLeaf.Archive.CrossStrict1994752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1994752.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1995008.mids PN4.CrossLeaf.Archive.CrossStrict1995008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1995008.numeric) 0 205)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 605 74)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4241
namespace PN4.BankArchive.Chunk4242
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4711836; DFS class starts [1995213, 334503, 26222]; lengths [218, 16, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,7680),(-2048,0),(-4096,-2048),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192447107650604069659575223118944038077971305356453212078080
private noncomputable def shape : Shape := (BankGlue.unpackShape 467 0x02615748887348848088483885788738488483881753488408808834028880288288402688688288026858388685818826886885438838088340880288840880268868828875348848834098098409809288358480985488480986157488488743883808848388578874838848815734884808843883808873408802888402892890268588928943808830880289289753488488348288428920989548388348848289265178881748848874888715038883048880488835808858048881438838580884388385886517888170884887488875103888388103848838830880488815488483885848388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1995008.mids PN4.CrossLeaf.Archive.CrossStrict1995008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1995008.numeric) 205 51) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1995264.mids PN4.CrossLeaf.Archive.CrossStrict1995264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1995264.numeric) 0 167))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 679 16)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4242
namespace PN4.BankArchive.Chunk4243
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4712304; DFS class starts [1995431, 334519, 26222]; lengths [752, 201, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(5120,7680),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687134268019565815056422128219442426953728
private noncomputable def shape : Shape := (BankGlue.unpackShape 1905 0x261734508802882885028880269388693882884506928880269487886948788268868850269588695886828802693148981478994896931489814789948926938148986938489435809850980983509895092889734580985098092884509809288509288092189189435885809835895098917340526886882387883876888528828388502386886838188238868802318816878868831881678878868823878838687884502648588738481884886488748381884882687886878802764838188348841881088846883868188764838188348188418810888468861883818827468838688483887648848388486885026518838178883158788588157887488488587488865188318817888315878858815788748848858748882658381883188178878865838835885870888023617488878817482884887488861745808858280884858974588582884858917405828858852808820880884088028588288745809852882809848098361748848874888174858848874888617458088580698848589745885809848589174508803888503888038288388408805885887458098509809848588237618818816888761048880880148848818816488048886883617888718818861704888488708887104888048881048880883405288288588052878927388973818895288287894052789789274889748895288288052765883818897658838188927348946889973489468899527688876888273848997348948997340958288509288092818945092880921891788950921688916889092138687889136886878893409809582884095885092880921891896173450880288850288802693886982885402898026958892894026948188928902691348958938589926938589943580985098098350989509897345809852880928845289209895209892096989435885809835895289917345026888288026878868824888502683818868826888023188168788688389238688389450264887481884889268788902764818841883812898486818892478867887388895026581388831588851881748887889265838835885801888902361758887881748588488748886175488482894858974858848817425889528920889428925889742895828948289926318810788878837018888701488881088893405828858850278982880273889789288450289289027488992895026789713888992687889027134894894899927489997345098092885209809809288452098920918995209168899209163883889943098509820989350980985209892091899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1995264.mids PN4.CrossLeaf.Archive.CrossStrict1995264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1995264.numeric) 167 89) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1995520.mids PN4.CrossLeaf.Archive.CrossStrict1995520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1995520.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1995776.mids PN4.CrossLeaf.Archive.CrossStrict1995776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1995776.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1996032.mids PN4.CrossLeaf.Archive.CrossStrict1996032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1996032.numeric) 0 151))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 695 201)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4243
namespace PN4.BankArchive.Chunk4244
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4714209; DFS class starts [1996183, 334720, 26222]; lengths [191, 18, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(5120,7680),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687134268019565815056422128219442561173504
private noncomputable def shape : Shape := (BankGlue.unpackShape 417 0x216734088058884580885088028884380883058980589873045828852882884858804528828788526886882038788803868884588582884308805888305888052882885886734805888405888058288843883088058987340588805828880458288528828188485884380883058880582888617543880388834808840880289843858835895897438588358858028984388358958971304588582884858804528928952892068889458858834058880588804582895289289485881430880588830588805289289588438088308805888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1996032.mids PN4.CrossLeaf.Archive.CrossStrict1996032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1996032.numeric) 151 105) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1996288.mids PN4.CrossLeaf.Archive.CrossStrict1996288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1996288.numeric) 0 86))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 896 18)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4244
namespace PN4.BankArchive.Chunk4245
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4714627; DFS class starts [1996374, 334738, 26222]; lengths [269, 69, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(7680,10240),(-2048,0),(-4096,-2048),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192447107650604069659588515601725983273217047666528528384000
private noncomputable def shape : Shape := (BankGlue.unpackShape 675 0x026517488488788174380883088088438830980987438838848388157430880883088068884388308808874306825878858788682880628825878858788682883062882581388388581788788628825808858088062882581788788581748887886288258088580188843068880682888306288275889758892688688062882758897588968288574388309809843883809874309688096883092880968288430980983092880968865134889788174389308894389309897438938948389517340882899438930889734889438938917430268892899320685817888688994302898930268588928997432098993209899432899320989926513883881704888480887088488750138838818801438836886883488488138838851480884881408803888408803888653188910483893897389488570138938938934808897013488934889318894108838901389389389)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1996288.mids PN4.CrossLeaf.Archive.CrossStrict1996288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1996288.numeric) 86 170) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1996544.mids PN4.CrossLeaf.Archive.CrossStrict1996544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1996544.numeric) 0 99))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 914 69)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4245
namespace PN4.BankArchive.Chunk4246
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4715305; DFS class starts [1996643, 334807, 26222]; lengths [133, 77, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(7680,10240),(-2048,0),(-2048,0),(-2368,-1184),(0,2368)]
private def inputKey : Nat := 33132357876743462843676193084512385809110584752870394555361760129416756740096
private noncomputable def shape : Shape := (BankGlue.unpackShape 419 0x17543069288688069288682883069258148885814888682588588069258148885814888682588580884306924788715888198478871588886288248788487880692478875816988198478875816988198628824878848758883069215478999547889915478999548992691475898947889695478899069251476989947889954716988198996925048948995048948994530980983092880928853096828809682889754309809830968288096828843092880968288309216948996914899096921589915899453883098098530980989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1996544.mids PN4.CrossLeaf.Archive.CrossStrict1996544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1996544.numeric) 99 133)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 983 77)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4246
namespace PN4.BankArchive.Chunk4247
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4715727; DFS class starts [1996776, 334884, 26222]; lengths [433, 63, 14]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,10240),(-2048,-1024),(-2048,0),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578505100529917829582899201288224655614850612061902032879616
private noncomputable def shape : Shape := (BankGlue.unpackShape 1019 0x3502648587188874158885188138088388481588864858718887458188518813808838848581882648588748581884886488748580188848802764138881358088580288838580984130880588838098130528828858805284868824878848a528828488309850980928846818861388388130880588838098764158881538830880698838588413088580883858813508804828885068482884868804728882aa482883580985098098468188613888130880588838098274680188861038888013858838818848618801888764810588884018881038588803888486188188506247885871888478858718882745818851881036888388309884858108887458188518810389389389485813898264858874858018884886485887485801888485880276415808858815069388803694828869488388538830980984105388388583885388388150324868848a468868a3284884868288032aa472888a324878848a482aa5309809830928809482884681886158098588105388738895878830980987641580888150693898036948893895683893098941503898038938953893891503248a99348289903472898a93482a99509389309482899468188615838958810358893893758889276480158888401888015388388583881884688608801888764088015888840188801538938958389138984688608801888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1996544.mids PN4.CrossLeaf.Archive.CrossStrict1996544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1996544.numeric) 232 24) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1996800.mids PN4.CrossLeaf.Archive.CrossStrict1996800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1996800.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1997056.mids PN4.CrossLeaf.Archive.CrossStrict1997056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1997056.numeric) 0 153)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 1060 63)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block25 PN4.Local.CapBoxData.ok25 622 14)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4247
namespace PN4.BankArchive.Chunk4248
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4716747; DFS class starts [1997209, 334947, 26236]; lengths [413, 62, 18]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,10240),(-1024,0),(-2048,-1024),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578407020815325249007496706163624954989105802690395054817280
private noncomputable def shape : Shape := (BankGlue.unpackShape 985 0x30265148838814738883788768883788748885137488488748088480883788748848817340288820880884028688288026858a68a28685884380883028880268868588288734828840980928834809848098651488814738883788768884788387885173488480884838873848848817340688806828868840682886828806582882a58a6828843808830688806825888682887348098409809688438838098265188104888078885107888078881073848848388788073848848878865088014887884885017887887880713848838488148388488718818806251487884881476808887680388809847887680986809851486884881476808887680389868098478876838968389251740688806838868840880388874098098480981740362882588a682588a36828868288036288a658aa326858868a65882588a40368868838803628825878958a658288258a58a32868868288740936888093288682884309809809328868851740683898038938940880389389746883894838917403682a993682899036289a9362892a994036889389036289258a99368289974093890936828994309890932899265088014878848818850178878818801743883288848388748388488174888788650880148788488488501788788788071438938948389418813898713898488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1997056.mids PN4.CrossLeaf.Archive.CrossStrict1997056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1997056.numeric) 153 103) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1997312.mids PN4.CrossLeaf.Archive.CrossStrict1997312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1997312.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1997568.mids PN4.CrossLeaf.Archive.CrossStrict1997568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1997568.numeric) 0 54)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 1123 62)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block25 PN4.Local.CapBoxData.ok25 636 18)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4248
namespace PN4.BankArchive.Chunk4249
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4717733; DFS class starts [1997622, 335009, 26254]; lengths [436, 140, 83]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,8960),(-1024,0),(-1024,0),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578505102026518342521269582473956918898966695086588327641088
private noncomputable def shape : Shape := (BankGlue.unpackShape 1317 0x0261735408802882884028698288026938869a286938854069288688069a6828840269aa268868a0a269aa43580985098098350989509682889735482884098092885409809288409288092189169a9435885809835895098917340526886838a238aa52868823883848a50238aa23883868a0a238aa4502aa26848a6488a0a2aaa43052882885880527897a927a9a5288287883052388738a92387897a9528828738890527a9aa5276838887a68827a9a73450980928852098098092813889450928189092148891a95092168891a90921a9a43098095828835098092885092818909218917a9961753408806928884069288688069a68288340692886880692aa69238884069a682a80a69a4358098509809835098950968288973548098409809189540980968840968189096912889435885809835895098917345026838a6838828802a3488a23848a48388502a6388a238688683880a2a3688a450a26488a6848aaa430578974828895885072a897288807a974828883502738a976889288027a97a97238889502aa27a8768a80a2aa73450980912889509128890912388894509128890912a488950912a6889091a943580985098098350980918950912889091278978992617034858854884288286983858488403888035895893887034858845885828838488408803858987013458288528828845288280488852088068882038a80a834588588458288528828188134884858838488014385883588528828789438838582881483884838867015483883488482698834884588586981584884838841038880881035895893880385898701345885288288452882048880885268868820a80a834588588458188528812888134884858838488104385883588528872889483880438838588488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1997568.mids PN4.CrossLeaf.Archive.CrossStrict1997568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1997568.numeric) 54 202) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1997824.mids PN4.CrossLeaf.Archive.CrossStrict1997824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1997824.numeric) 0 234))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 1185 140)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block25 PN4.Local.CapBoxData.ok25 654 83)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4249
namespace PN4.BankArchive.Chunk4250
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4719050; DFS class starts [1998058, 335149, 26337]; lengths [267, 180, 101]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(8960,10240),(-1024,0),(-1024,0),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578505102026518342521276228715347891496589566241625985794048
private noncomputable def shape : Shape := (BankGlue.unpackShape 1095 0x02617540693aa683288288069a63883aa403aa36288a6288a0a3aa45093880937288878850936828868288975430980980936828868288430928688096828809321a91a9269aa45388309809853098098971450a32aa2aaaa450932168891a9216889681a909321a9a21a9a509321a9a21a9a093aa410537a97a93aa53728887288837a87a8530928809809372888728881503aa327a698a27a689a0a3aa509321788917a8921788917a9909321a91a921a9a671540693a93682899069a368a9403a936289a9a546389093890936828994093682899093269a99415093890937889538930989150936828999509389971450a32a99aa4509321a9990932a9950932a99093a9415037a99372898903a937a89530978893097289891503a932a99a5093217a899909321a9992601754388388432886883269869a269869a45885388975483884388328828845885891754884838848589758488488071453286882868832048880a820a80a8532068880a820a80a832aa2aa4532888328828853288288321881a821881a81453883885328789288327897a920880a8435885885328883288288714583885388388458858388148588485886071543893894368893269a9954838943893289941583895881538995897514888148389488418815898071453268899320a8995320a89932a99453289932899532899321a899415389389583891532899327a999538932899714583895389389458858389413898158389588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1997824.mids PN4.CrossLeaf.Archive.CrossStrict1997824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1997824.numeric) 234 22) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1998080.mids PN4.CrossLeaf.Archive.CrossStrict1998080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1998080.numeric) 0 245))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 1325 180)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block25 PN4.Local.CapBoxData.ok25 737 101)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4250
namespace PN4.BankArchive.Chunk4251
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4720145; DFS class starts [1998325, 335329, 26438]; lengths [63, 37, 0]. -/
def input : Box := [(0,2048),(1280,2560),(12288,14336),(7680,10240),(-2048,0),(-2048,0),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578505100529940665545982496646321588190362164277551904604160
private noncomputable def shape : Shape := (BankGlue.unpackShape 199 0x4350921688968189092176848889176888950926817889681788909217684884889176848889350921685878891685878890921670984887093880989167098488709848098950921685809896158891580989092160978809748889160978809748889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1998080.mids PN4.CrossLeaf.Archive.CrossStrict1998080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1998080.numeric) 245 11) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1998336.mids PN4.CrossLeaf.Archive.CrossStrict1998336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1998336.numeric) 0 52))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 1505 37)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4251
namespace PN4.BankArchive.Chunk4252
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4720344; DFS class starts [1998388, 335366, 26438]; lengths [186, 82, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(7680,10240),(-2048,0),(-2048,0),(-1184,0),(1184,2368)]
private def inputKey : Nat := 33132389797807393531089241656566144099964955166601317324815963641059343351808
private noncomputable def shape : Shape := (BankGlue.unpackShape 535 0x1430527688976889724868188486818895288274888748880572684886848897248681884868188957288872488486888350276584819841588815838098583889675848198974158881583809858388927648848108886887658848580886880274619388130980983809899746198138098388992746188018889974618818899502675848198974581885188109388388967584819897458138985138981093893899276588480581888684897658488408858018886848807246195891097388930987899461958917093899738999927460880188899746088018889943095288288509288097288835092178891788909217489991748999509217889176888909217489991748999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1998336.mids PN4.CrossLeaf.Archive.CrossStrict1998336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1998336.numeric) 52 186)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 1542 82)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4252
namespace PN4.BankArchive.Chunk4253
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4720879; DFS class starts [1998574, 335448, 26438]; lengths [231, 190, 0]. -/
def input : Box := [(0,2048),(0,2560),(14336,16384),(7680,10240),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687147560502347760289446802392474904969216
private noncomputable def shape : Shape := (BankGlue.unpackShape 841 0x6175430289289930269581889268899430269487188892684889923069154789995489969548999945309893092899530928999754328993209899432098993209691489999453893289953209899917453026485878874588581389848581889268748588899230764188158389583894138938913258899328994688615888138938947681888670188887013898188188995230651881478873898487885173894838973898173248899438932899734889483896580188850188801738948878878899230617543893289934208892069889945389389532899975438938943893209899438953899173425088048389892506888036889389994325889932508807898997342580989250980989943289932580989960175488483894858975848389485897581884818807132485889934828991438932899483897138938914884889943502768899289207486889788995302675848897418815838958899267887485888993207416938968899746818899997435209688920917688899953209168587889992309167098870984889994325098098992350918909174899999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1998336.mids PN4.CrossLeaf.Archive.CrossStrict1998336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1998336.numeric) 238 18) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1998592.mids PN4.CrossLeaf.Archive.CrossStrict1998592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1998592.numeric) 0 213))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 1624 190)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4253
namespace PN4.BankArchive.Chunk4254
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4721720; DFS class starts [1998805, 335638, 26438]; lengths [282, 69, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(7680,10240),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687147560502347760251667870529517877479424
private noncomputable def shape : Shape := (BankGlue.unpackShape 701 0x26170543883868843288682883269018886905898269058986905898548843883884058388805388958970548388438832882885388483884058880538895897104532688688268868832704888874808882076888870688885326805818886805888268058788868058788832076188138881488878806718887188188788206718887148881886880675884887148884886884358858835828858288043528828852882883528821078888107888852868821068888106888843858835885881403582885883880352788827048989704898952788788270489897048989358858840358858880352882885288288388671054389389432899326989953893488905483894389328993488941058389389058881053899389053899389701435289270888995326889932067887188889943528928993528921889913458858289934858891403588938903528927899935889403588938903582899389)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1998592.mids PN4.CrossLeaf.Archive.CrossStrict1998592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1998592.numeric) 213 43) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1998848.mids PN4.CrossLeaf.Archive.CrossStrict1998848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1998848.numeric) 0 239))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 1814 69)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4254
namespace PN4.BankArchive.Chunk4255
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4722421; DFS class starts [1999087, 335707, 26438]; lengths [188, 100, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,10240),(-4096,0),(-4096,0),(-2368,0),(2368,4736)]
private def inputKey : Nat := 37316315567779454097811549333085859844525013404854611908119944752444213313536
private noncomputable def shape : Shape := (BankGlue.unpackShape 575 0x43052768481889678974818892746886198188974688619818895276889768892748688974868890527684818897684818892746886198138889746886198138989527688976889274868897486838993502671948897145838835885809843883858896719488971458853883809848583889267481889714838848896748588974188158889027416930980986388380989971469309809896438894388992741683886889974168088688995026745819858198974158388588153883098098583098098967458198519819897415838958815389309895389389926748581889741881580880889674858188974389538910888902746195891309809830980989974619389130989328999927461088810880889974613898138938999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1998848.mids PN4.CrossLeaf.Archive.CrossStrict1998848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1998848.numeric) 239 17) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict1999104.mids PN4.CrossLeaf.Archive.CrossStrict1999104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict1999104.numeric) 0 171))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00163.records PN4.Certificate.Domain.DomainBlock00163.all_ok 1883 100)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4255
