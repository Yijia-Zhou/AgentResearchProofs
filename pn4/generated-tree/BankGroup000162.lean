import CrossFrames2422784
import CrossFrames2424832
import CrossFrames2426880
import CrossFrames2428928
import CrossFrames2430976
import CrossFrames2433024
import CrossFrames2435072
import DomainBlock00207
import DomainBlock00208
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData028
import PN4.LocalCapData029
namespace PN4.BankArchive.Chunk5184
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5755446; DFS class starts [2423416, 424699, 29638]; lengths [826, 120, 39]. -/
def input : Box := [(1024,2048),(0,1280),(0,2048),(-1280,0),(-6144,-4096),(14336,16384),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932580074399908938816520271929681013539100071594297141091124224
private noncomputable def shape : Shape := (BankGlue.unpackShape 1969 0x23541076395883951881488863983958876886880768398688810673958839873954881488839588678878806788739888410763948839458915898639488394886788739880768398688688106739148883987391054889298589391589867887398806788739888541076534884288288341881884208868862982a18853418810888420a8108882a10a883410a8810a828842a1a0880a2a1886538488348842982985348847887288834878847288872a1888763858088358088528820884886588538838488076315888258815888315828885218818812488488288638582983158885288128887683858868810675438682883868843688680a8386802888543888348846888754310288882a10a8830288820a81883410a80a801a8840a2a1880a281885348847288828834188188472a18887288867538838488588753848832882088488538838288067538288381288858382987315828885218818812488488288538288381288867887385888410763451889518894520886889562980a893450a8951a0a89450a2818895a964358952989358952989435895728889351889570a889763088458928830482888452889205898589638488348845892880763148881248848828831482888142589589258958924884886382983148881428828828876388381488868388106734501888958945680a8956802888934589589456978995688973541a0a80a8945a950a2a188935418808895470a88702888896730882088488382987328088204589885488932882088589067312888124885892883812988731258988125488954889258983128881258958928867887381088881543607288878870238158888802888672051881488858805888025848882887025148388388314888410888102888851881488825388384885880253848848388588258883607288878870238588880288867205488148885880588802581888288720541388818813488420a88288384885388381880518814888588205488138488858805888430762388823814888862882388867887388876024158981385898148882384888201453808893589520a88934884589589318845895890145895893881384888620458918880882045188915893883848801488883067288872381589882886788788670231589814589589589138882385898201384888808870231548895891542088808895488913858938823188158981388820153848893858938589015898835468788687884768828868788546270888788720138588888208886270888788720158888820888427601888013848888608801888768188688267088870138589880887688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2423296.mids PN4.CrossLeaf.Archive.CrossStrict2423296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2423296.numeric) 120 136) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2423552.mids PN4.CrossLeaf.Archive.CrossStrict2423552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2423552.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2423808.mids PN4.CrossLeaf.Archive.CrossStrict2423808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2423808.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2424064.mids PN4.CrossLeaf.Archive.CrossStrict2424064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2424064.numeric) 0 178))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 763 120)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 966 39)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5184
namespace PN4.BankArchive.Chunk5185
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5757415; DFS class starts [2424242, 424819, 29677]; lengths [143, 145, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-1280,0),(-6144,-4096),(14336,16384),(-1184,0),(1184,2368)]
private def inputKey : Nat := 33132389797807393532658541035564295074254388201293268234525393666146088009728
private noncomputable def shape : Shape := (BankGlue.unpackShape 575 0x02457316909395886098098169095729897294899692910989971369093974899692974095890959993629929869291748899957316909583986098098169095729897299969291588997136909392986929709599936298298692917098999415732691988269758488969897326919882697485899698957382688897382688891573269198826959719896989732691988269758996989537897268889738268889245371068888971069587896980693898937106888897106974838996980693898953170688897897106958738996980695888931706888978971069738996980693898945173068886088028883883876889173028886288208883983872698885137068888760880288893872688891370889762882088893872889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2424064.mids PN4.CrossLeaf.Archive.CrossStrict2424064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2424064.numeric) 178 78) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2424320.mids PN4.CrossLeaf.Archive.CrossStrict2424320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2424320.numeric) 0 65))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 883 145)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5185
namespace PN4.BankArchive.Chunk5186
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5757990; DFS class starts [2424385, 424964, 29677]; lengths [65, 45, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(-2560,0),(-6144,-4096),(14336,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212569451988407661436993435625187263040737967786181017600
private noncomputable def shape : Shape := (BankGlue.unpackShape 219 0x367290980929870929139890929867209315488488915469869846909869891093588548848892909145885889720931540980984098098915409788096884097688809688910934588588542688826888427888278889209314588588914578978957897899109348845885889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2424320.mids PN4.CrossLeaf.Archive.CrossStrict2424320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2424320.numeric) 65 65)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1028 45)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5186
namespace PN4.BankArchive.Chunk5187
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5758209; DFS class starts [2424450, 425009, 29677]; lengths [638, 87, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(-2560,0),(-8192,-4096),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458833053710849529500399152604959420310184437760000
private noncomputable def shape : Shape := (BankGlue.unpackShape 1449 0x541367205885885882098872051881488858488581882058488588158886725480884088018818858488250984809858872540880188188401288813888012386888813826888388548840881088825408808840880188188584883627888271898862758189588788275189148895818971898136275088018885809875888725018818801488813848885810888250880188188588627504884880148848814884885098091488875810888588275401881880188188140238688832882688802386888328826878884028838802883885048848801478978948814788388488750818801488814888548810888362788827189882675818958875189148895818967887158898413762014888481881488820145895894884158981385898148589826409809840589801589818868148887264501881889105698956889058958945012388881382888915023788768883883268882687888950238883889640880188188450889015898158982645098909158984501881889510789788088964809845891088832768109896887882761485899145895899648814858997681488968813267015388488813858880913888710348845885883488458858803848838488104588588384880886710888188714588088814888276150469288692884683886838840269388838698069288386885048848840880881504236887681886883882368867887188838688432688826788718886883268882678871588886884023768887681088868838788327888276810888688788023788768088688387883268882768188688788405238882387888358852688827888502388838268880238883828864109588098109588588145072889738880723888973888502789838789072889738884508808850880887610488488088014588588488145838858848861098098014888148883267887138898687882761409858891093848896148891458809897681098968189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2424320.mids PN4.CrossLeaf.Archive.CrossStrict2424320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2424320.numeric) 130 126) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2424576.mids PN4.CrossLeaf.Archive.CrossStrict2424576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2424576.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2424832.mids PN4.CrossLeaf.Archive.CrossStrict2424832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2424832.numeric) 0 256)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1073 87)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5187
namespace PN4.BankArchive.Chunk5188
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5759659; DFS class starts [2425088, 425096, 29677]; lengths [639, 87, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,2048),(-2560,0),(-8192,-4096),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458833053710849529500396676687101917686677612021760
private noncomputable def shape : Shape := (BankGlue.unpackShape 1451 0x54310765839853983948865885887683986887608803988068881760524884884288238838858488054288238838842380883818832818820178888106888854884388382886052982948858805248848842882388388584887602583885883828802538838488538848838584886029880258858858831076583985398394886588583986788739880768398688788176054288288423869838688238698386885488288054238838823883883420881882088188240178888016888841078880881068880885288238488384886052982948858805248848823488488348847887885838288760528823888588052388388238488381488858388605829880528823888588431076394858939458958964884398395896788739488806788739488868810764523883889325895892569895188945238018883810888935201888188952017688878818810687888068889642958929385894523883889352889257899578897645893828845382889328825895896483884589382887602438838589483883848804238589385892385893815898384858960294888042388823883884883106739291883948873929148883942982986788739298398067887391888687881067352488488428828854269088169882690886818824069188869088416988681885294388388429388382987342501888016888815068880688858852018881088820188810888542017683886887881881076838868878806888201678872888688168881067887385888688068884201678873828886878816888106788738288868806878882016788728886881688810678873828886880688834528828852882884257088970188895718887188852708891788827018889178986723858838588382948872348845885883488458188588238488384886072381588838148882938188738288388703214888148882145885884881458858848838458818802384188188381488838488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2425088.mids PN4.CrossLeaf.Archive.CrossStrict2425088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2425088.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2425344.mids PN4.CrossLeaf.Archive.CrossStrict2425344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2425344.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2425600.mids PN4.CrossLeaf.Archive.CrossStrict2425600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2425600.numeric) 0 127)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1160 87)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5188
namespace PN4.BankArchive.Chunk5189
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5761110; DFS class starts [2425727, 425183, 29677]; lengths [385, 12, 0]. -/
def input : Box := [(2048,4096),(0,2560),(2048,4096),(-2560,0),(-8192,-4096),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458833053710849529500399152604959420310184571979776
private noncomputable def shape : Shape := (BankGlue.unpackShape 793 0x5413670288808870258882880288867205848858805888205888088720548841881388858488058488584880258488588258883678878867208882887205888088208881367028880887025888588028886720581488858858088205888588752043888801888201438688386883848838488014888388502888021488882883678878867208882887205888588208884136702488880288870248388188288024888876024589158984818824838848802451388891358956889385894589158982438589385894838188620481884880488820458951889483884088018883678870888672048888208887201488848808820488881367023888802888702381488818838288023818882886720154388388438838838588384880148883818820458858838488014888488720134588588546788788687884678878868788348845885883148884158881588801438588538838838488138488388201453883885388388384883848588014888138883678872888672013888882088872013848883818810888201388888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2425600.mids PN4.CrossLeaf.Archive.CrossStrict2425600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2425600.numeric) 127 129) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2425856.mids PN4.CrossLeaf.Archive.CrossStrict2425856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2425856.numeric) 0 256))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1247 12)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5189
namespace PN4.BankArchive.Chunk5190
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5761903; DFS class starts [2426112, 425195, 29677]; lengths [162, 151, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(-8192,-4096),(12288,16384),(-2368,0),(2368,4736)]
private def inputKey : Nat := 37316315567779454099380848712084010818814446540958610836088087185237404041216
private noncomputable def shape : Shape := (BankGlue.unpackShape 625 0x0245173690958869095298294889376098098976929098917369094829869094295892958993760980989769294589098951376909582989769509298092948893760980989769295899173690929399692909479999376098092989769290919994517369209886925848889736882688891732694886982694589589694889732882688895173692098869250980998937288972688891732690986982694587895886909893728897268189892453170688897897169058488869029889317068889708897106945892986948869048889531706888970889716905829886905888931706888970889710694298299694886902988945173688628802888937897688917368088620888204888488937897682889513768088976028880288893789768288913768088976208892098089937897682889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2426112.mids PN4.CrossLeaf.Archive.CrossStrict2426112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2426112.numeric) 0 162)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1259 151)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5190
namespace PN4.BankArchive.Chunk5191
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5762528; DFS class starts [2426274, 425346, 29677]; lengths [101, 93, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-5120,0),(-8192,-4096),(12288,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488905544932235993179657009622448893118775788517590056960
private noncomputable def shape : Shape := (BankGlue.unpackShape 387 0x367290954884880929488709295488488092954884886720945318916978993189169789953189169789931891697899094513889138698951388913869892909458189518918972094531688917609809868098931687889176098093886098098953178891760980986098098931098917609809388609809890945138678878891368876828868895138768868891368876828826888920945318917698993189176989953189176989931891769098990945138891387899513878991387899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2426112.mids PN4.CrossLeaf.Archive.CrossStrict2426112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2426112.numeric) 162 94) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2426368.mids PN4.CrossLeaf.Archive.CrossStrict2426368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2426368.numeric) 0 7))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1410 93)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5191
namespace PN4.BankArchive.Chunk5192
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5762917; DFS class starts [2426375, 425439, 29677]; lengths [82, 77, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-5120,-2560),(-4096,0),(12288,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488905545023581239296121070216276382416176860230380961792
private noncomputable def shape : Shape := (BankGlue.unpackShape 317 0x67029541396929881396988413969298398139698829451398813988539839188092945188139885188188702954139672988729829839688139678872988396884139629788729829839298139629872982983968842951396788788398139608870888396882951396878839813968088396880295413976989398139789398413972989398139729893984295139789813978982951397898139789398)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2426368.mids PN4.CrossLeaf.Archive.CrossStrict2426368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2426368.numeric) 7 82)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1503 77)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5192
namespace PN4.BankArchive.Chunk5193
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5763235; DFS class starts [2426457, 425516, 29677]; lengths [148, 119, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(-4096,0),(12288,16384),(-4736,-2368),(0,4736)]
private def inputKey : Nat := 37316251725651592724554751568067839483235462054048441945206839891203320725504
private noncomputable def shape : Shape := (BankGlue.unpackShape 533 0x70254136970958896975094880942988936975885886975298298913695789098695709897098936958869578972989416930974298897094295882958893697098098697290948893169097896909869170942989972909895416932789827588978936986927888136928869278983869841693270989789275488488975889369288692788816932789827488978936986927888524316907888698691075889789708893691886910789808843169788816975808858869788316988169788698243169078886986910745888978907488983691088869107897890789843169078886981697028880288869788316908886917088088788092959413698697893869831881698698)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2426368.mids PN4.CrossLeaf.Archive.CrossStrict2426368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2426368.numeric) 89 148)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1580 119)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5193
namespace PN4.BankArchive.Chunk5194
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5763772; DFS class starts [2426605, 425635, 29677]; lengths [450, 103, 1]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(-4096,0),(12288,14336),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194016407029693565183109417421473113759625878808289066631168
private noncomputable def shape : Shape := (BankGlue.unpackShape 1107 0x4136750298488029418884298298509809298750294188842988029413968881398842939188298502982980294188829488675024693888418884238882880246913587895874889385878969138838841693828869816988423698691883188681882386986885092980929438887540231586888518816886881583888238581883818820158388838801888204135678874888670488809874029880880488856748887408884886740288808840988742058a8088208884208808828835688678872988567887488867248882987240988488248881358687885688647888748883586885868788431068588806888150688806788748886886580885807888310888158068885868840132568868788688256886788748885868832882586888136858856886788728883858688013588582688838288138586883885204385878984388840188808820417358698586948893789758698917388938843188710888938789401738288938813878938801789818836752982985829875298290985298298675209848820943888409809852982909875209438884098820943816889381894109388910989520984882094388840980981365708809870298809875048880429829842988508802984886574028882882987420698808820888409298298754208808828842013858838838801881882088088542888420188808820888367580985887582985829865728829872098829875248882409884098852882409888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2426368.mids PN4.CrossLeaf.Archive.CrossStrict2426368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2426368.numeric) 237 19) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2426624.mids PN4.CrossLeaf.Archive.CrossStrict2426624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2426624.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2426880.mids PN4.CrossLeaf.Archive.CrossStrict2426880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2426880.numeric) 0 175)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1699 103)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 1005 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5194
namespace PN4.BankArchive.Chunk5195
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5764882; DFS class starts [2427055, 425738, 29678]; lengths [50, 32, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-2560,-1280),(-4096,-2048),(14336,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212569452034080284495225465922101007689438503642576470016
private noncomputable def shape : Shape := (BankGlue.unpackShape 163 0x6702941539839839588518818843929588392958809295488398702914539296883929688539688392984395883958839429150688806888588295188188029145397893978958854883983929415888588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2426880.mids PN4.CrossLeaf.Archive.CrossStrict2426880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2426880.numeric) 175 50)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1802 32)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5195
namespace PN4.BankArchive.Chunk5196
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5765046; DFS class starts [2427105, 425770, 29678]; lengths [109, 57, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-1280,0),(-4096,-2048),(14336,16384),(-2368,-1184),(0,2368)]
private def inputKey : Nat := 33132357876743462845245492463556209406464895957838183789084770019129046351872
private noncomputable def shape : Shape := (BankGlue.unpackShape 331 0x7024569317098978817540988409698098972958896931097890981709469298897294889569134098847588983847898693109881470999847898451693278982758898693828816932789827488986938288516938869816938869842536910888691074889807898369108886910789807898531688868170888831688868102888825369869188369869108885683818831886818809429516838881683888295388388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2426880.mids PN4.CrossLeaf.Archive.CrossStrict2426880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2426880.numeric) 225 31) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2427136.mids PN4.CrossLeaf.Archive.CrossStrict2427136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2427136.numeric) 0 78))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1834 57)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5196
namespace PN4.BankArchive.Chunk5197
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5765379; DFS class starts [2427214, 425827, 29678]; lengths [544, 164, 49]. -/
def input : Box := [(0,1024),(0,1280),(0,2048),(-1280,0),(-4096,-2048),(14336,16384),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932580074399908984489143336807851289377424085174161766568968192
private noncomputable def shape : Shape := (BankGlue.unpackShape 1513 0x2451367054298842918829854884392988095848870452918829139a8529829845392983929188583929805429882941888543988439298867450269a188238868802a1a698269a683818852088088206918869801888540929809840929688092987452a0a138588388a5201a83880188820a381880138881388845207a9388018818820a3789a01a789173889388520880882071889808836709398298729158892918967254098840938809854884109898295848872450918909381a950980985410989841093889109892540988409189098548841098983167042939169882984392983929809439298870429139a39588293918843929158883929804291395888291884392918839298670939809870939148890939189167402a169a69a2369a69a638588538a38a02569a69a158882569869868588409295683883880929588740a2a5aa02a51aa1a8253aa3188a51388838188402a5aa25aa571a8831887a90257a97a9518878925388388588672094381698938841098910989294109898724093158891a90913858894109385889109892094381588938841093889109895136470588858878847058298858088758886475288208885809875888475208882018880885288208887582885883647888745888864725888298788742588858842588883164702988098788740298808840298886478887409884881647025888288098708887402518838858825885880288840258882880886472098829878874209882884209888451326758488588754884138888584886788788267458168885885848874510888102a83882088858188458178885886758887458188848832687888267588875818958868788132674108888488741380888108884108888678878826741685886881884158888741520a38808802a8388523888208881508808858841578878858818876488410888868488326878882671898714388891897688851326488788688264788874888687883288268788813264887886882647888748886878832882687888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2427136.mids PN4.CrossLeaf.Archive.CrossStrict2427136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2427136.numeric) 78 178) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2427392.mids PN4.CrossLeaf.Archive.CrossStrict2427392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2427392.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2427648.mids PN4.CrossLeaf.Archive.CrossStrict2427648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2427648.numeric) 0 110)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 1891 157) (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 0 7))
private noncomputable def capPart : Key.Checked := (Key.append (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 1006 18) (Key.cap PN4.Local.CapBoxData.block29 PN4.Local.CapBoxData.ok29 0 31))
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5197
namespace PN4.BankArchive.Chunk5198
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5766892; DFS class starts [2427758, 425991, 29727]; lengths [321, 6, 3]. -/
def input : Box := [(1024,2048),(0,1280),(0,2048),(-1280,0),(-4096,-2048),(14336,16384),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932580074399908984489143336807851289377424085174161766636078080
private noncomputable def shape : Shape := (BankGlue.unpackShape 659 0x4253106739887394588839588687880687888106745838688588584887453828830288820a8188583884538838788588674888745838884588806758488588745838188588584886788788310673988739418883948868788068788810674358868588388438588874350188802888502a18828820a8188358852882884358857882883858867488874382883884388806743818884887438128883828843818886788738885136078887028880288867025888288205888872045818884885808820584888588368788627888270888788310678872388828868788680881670243888828802488887024318815888388488248880243888828862078888270880887882531068788808810647888748886878860788807888310687886880881067887488868788067887886885136808864788874288883868288316808881647888740888868288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2427648.mids PN4.CrossLeaf.Archive.CrossStrict2427648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2427648.numeric) 110 146) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2427904.mids PN4.CrossLeaf.Archive.CrossStrict2427904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2427904.numeric) 0 175))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 7 6)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block29 PN4.Local.CapBoxData.ok29 31 3)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5198
namespace PN4.BankArchive.Chunk5199
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5767551; DFS class starts [2428079, 425997, 29730]; lengths [100, 67, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-1280,0),(-4096,-2048),(14336,16384),(-1184,0),(1184,2368)]
private def inputKey : Nat := 33132389797807393532658541035609967697319266371569106558538973530771632963584
private noncomputable def shape : Shape := (BankGlue.unpackShape 333 0x204517369095886945909299582989376829897692958897136909394896942970999298368098692918995713698469588838698971369846929883869894531708898710695886980698893170889871069488698069889537188971088893188710888940517326988269488893872889173269882694888973828895137688876828893872889173088682883893872888051738897891738897895173889388173888388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2427904.mids PN4.CrossLeaf.Archive.CrossStrict2427904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2427904.numeric) 175 81) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2428160.mids PN4.CrossLeaf.Archive.CrossStrict2428160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2428160.numeric) 0 19))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 13 67)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5199
namespace PN4.BankArchive.Chunk5200
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5767884; DFS class starts [2428179, 426064, 29730]; lengths [50, 39, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(-2560,0),(-4096,-2048),(14336,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212569452034080284501871605901025587054317832411725971456
private noncomputable def shape : Shape := (BankGlue.unpackShape 177 0x367092980929870939291892909867209431895189189538838810945885889290915889720943158891509688096889315889516889109891409358852688826888095388388920931488941578978995818910954884889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2428160.mids PN4.CrossLeaf.Archive.CrossStrict2428160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2428160.numeric) 19 50)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 80 39)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5200
namespace PN4.BankArchive.Chunk5201
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5768061; DFS class starts [2428229, 426103, 29730]; lengths [170, 36, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(-2048,0),(14336,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212569452079752907566749776176863911067897691539712786432
private noncomputable def shape : Shape := (BankGlue.unpackShape 411 0x136702945888429829809458887042951881882958842958829804295882984295882986740256913888693818851881882538838856886880258858825885884092958809298742051346888468788838468881346888468788838468885318810888318810888051382883881382883885138881388388205138881388858388058858842057138889713888953883880518818851887882058858805888367098098709298290986720945888458098588294588872409538838809588450980985882409588098458098588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2428160.mids PN4.CrossLeaf.Archive.CrossStrict2428160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2428160.numeric) 69 170)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 119 36)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5201
namespace PN4.BankArchive.Chunk5202
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5768472; DFS class starts [2428399, 426139, 29730]; lengths [381, 24, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,2048),(-2560,0),(-4096,0),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458924398956979285840948353335129077415928701929472
private noncomputable def shape : Shape := (BankGlue.unpackShape 809 0x54316075888788075839488588758886078880788816705488423883882885848805842988588705428828843288201688881688823883885488248848805488423883882885828867058488805888705288248838488588058288588316078880758887886807888160758488588788705842888588058488588670588808870584888058884310673942988394887394291882983942988678873929880678873988688160745328826986883288269868853828823883884529829852982987248843888294880743520188818820188818852016878868818810687888068882016878868818810687888068885328820188810888320888201688881088843528828852708897188820789818852388388238838872438588385884385883858824388843888607328842882882938873888073248818824588588415888188238488381488873845888384883160748887880743958884887886088078881607452882885884588874888704523883882388388588428880452882888428886074288848878870423885882884880428888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2428160.mids PN4.CrossLeaf.Archive.CrossStrict2428160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2428160.numeric) 239 17) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2428416.mids PN4.CrossLeaf.Archive.CrossStrict2428416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2428416.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2428672.mids PN4.CrossLeaf.Archive.CrossStrict2428672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2428672.numeric) 0 108)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 155 24)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5202
namespace PN4.BankArchive.Chunk5203
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5769281; DFS class starts [2428780, 426163, 29730]; lengths [640, 23, 0]. -/
def input : Box := [(0,4096),(0,2560),(2048,4096),(-2560,0),(-4096,0),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458924398956979285840950829252986580039435661885440
private noncomputable def shape : Shape := (BankGlue.unpackShape 1325 0x50413627580885809878872548804884885818825808858862754884018818808854884098875848858872540880884102388838258880880188188548840880882540888401881880885848836278887288826758887581488958876858868813672588828872584888258887625848882584088858826588584886883628878826788758887688841367058880887058288588058886752088820488808852882088875204888088204138888488048885208882048880883678878876258882580888628825888136788758858867580885887528820888582883687886788758288288041326701588814888091588871045885884385885880488388104885880886715888871458888148882674510698688088106928868808850188188018818854098098410988098745102368868788388326888268788802388838810237887688838832688826878880238883885012388881382888012388881382888451028838808810789738890885018818801881887604188858488014588588488415888588609588048841888326788718987882761584889145098098588961588915889768109896881362740888458887887240588588088488245888876245088088588408882450188188018818858840880882645888450880885886488408883267887887882674888741588984887688688413670288802888702381488818838288023888867024538838858858488248848802548848858824888702451386878838831881687888538188381884158885882438588385884381883882045188188588438880588148883678872888672018888208887201384888388108882018888316078887028880288867887881670248884880288872045888488408882048884886728828872088820888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2428672.mids PN4.CrossLeaf.Archive.CrossStrict2428672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2428672.numeric) 108 148) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2428928.mids PN4.CrossLeaf.Archive.CrossStrict2428928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2428928.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2429184.mids PN4.CrossLeaf.Archive.CrossStrict2429184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2429184.numeric) 0 236)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 179 23)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5203
namespace PN4.BankArchive.Chunk5204
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5770606; DFS class starts [2429420, 426186, 29730]; lengths [141, 132, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(-4096,0),(12288,16384),(-2368,0),(2368,4736)]
private def inputKey : Nat := 37316315567779454099380848712175356064944202881510287484115246914488493948928
private noncomputable def shape : Shape := (BankGlue.unpackShape 545 0x20541376950980929897695092980929993760985829897692958098913769580999769529829893768588976958298941736909293986929094959893760982989769290918991736909488692940988937609829897692948895431768088976889716905848886905888931768897897169088690889431706988970889716904582995892986902988931706888970889716904888690889054137269588698972695849869893789726888917326988269889387288941732690986982694986989372889726888917326988269488698937897268889541376889765885828893789768891376889768588937897688941376808897620888204898893789768288917368860982889378976889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2429184.mids PN4.CrossLeaf.Archive.CrossStrict2429184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2429184.numeric) 236 20) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2429440.mids PN4.CrossLeaf.Archive.CrossStrict2429440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2429440.numeric) 0 121))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 202 132)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5204
namespace PN4.BankArchive.Chunk5205
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5771151; DFS class starts [2429561, 426318, 29730]; lengths [99, 91, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-5120,0),(-4096,0),(12288,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488905545023581239309413350174125541145935517768679964672
private noncomputable def shape : Shape := (BankGlue.unpackShape 379 0x3672909458858829094858872940958809581892909458858867209543816978993869189431891690989381698940953818938169895093818909381892909451891388953881388972094531688916709887098098931687889160987098098953168891678870988931688916098709809894509318917688688909136887682882889509318917688890931688916788788920945318917698993189176989953189176989931891769899409513889138789950913889091387899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2429440.mids PN4.CrossLeaf.Archive.CrossStrict2429440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2429440.numeric) 121 99)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 334 91)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5205
namespace PN4.BankArchive.Chunk5206
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5771531; DFS class starts [2429660, 426409, 29730]; lengths [815, 107, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(-5120,0),(-8192,-4096),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899558621529485801304047329374087223527266823046189056
private noncomputable def shape : Shape := (BankGlue.unpackShape 1843 0x5317602958488529848805294882943983984582985829860295982980529829488429829876029588529829802958852982986029829802958829817602543878938843816988386918854388388438169883816988245838858854884388388052438718883878843878838788243178881768868876888317888167887887688843178881768868876888317888176886887885243883884388388423818838178882381883817888602959438892959488052438884388824387188938789438718893871889524884882483884388388762045388388583885488488045885884588588205438188388438178883817888543888438838805438884381883818845838858388629048848820548843883884588588054884884588588316705294884298298548848804295882958845885887045293918829391882953918839188542982982948804529829852982939845885829867029588588029488588705294882948854884880295885881670254318816908869831886910888431881690789869831886910789884531881697886983188169788698531881697886983188169078886985423883818823883818824388388438188381880294538188381885381883817898429583885298293887042531078888107682886887688876808868831068788808810672888723884882886878806788788688531687886881670288808870584888058886788708883160880788868816704888088704288382888048886788708885231068880881067288872858858868788608870888316788788688176058880583828886088058887680886882310687888088106728887238838488288678878806788738886883160880788868816703828880288870328824884883880382888670888702888088254381688838168884381068886883188168088688453188168788688318816808868853188168788688318816088078886880425318871088893188710888953188716888931881768897895231887169889318817688978923178981706988970889317898176808897894523883878823818838188253878938188538789381886702543818838188438188381884538838853883818852488488428828802945885882948588702543816888381688843816878868838168788688453816888381688853817888381687888524388388438188381884238188381882381883818802453818838188538188381884538838188538838188254884884588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2429440.mids PN4.CrossLeaf.Archive.CrossStrict2429440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2429440.numeric) 220 36) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2429696.mids PN4.CrossLeaf.Archive.CrossStrict2429696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2429696.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2429952.mids PN4.CrossLeaf.Archive.CrossStrict2429952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2429952.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2430208.mids PN4.CrossLeaf.Archive.CrossStrict2430208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2430208.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2430464.mids PN4.CrossLeaf.Archive.CrossStrict2430464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2430464.numeric) 0 11)))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 425 107)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5206
namespace PN4.BankArchive.Chunk5207
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5773374; DFS class starts [2430475, 426516, 29730]; lengths [696, 113, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(-5120,0),(-4096,0),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899558712874731931060387881050735250686996074136096768
private noncomputable def shape : Shape := (BankGlue.unpackShape 1617 0x531670529842982982948809488705429829842939829398429588295884058298298052982982987640298588029858840298588029858864298298429088290881670524884884238698386982388388524884882488488975024388843888248843888042318861881788831688817688878823688681883188168882438688386884381688838688520488488408808802438789388438789387894238838828388760258488548848852848842882882054884381883884583885838854088088403818838803818838862940980982405838858850880388845088088508808831607452982982958842958852982987295488488548848870429539188391882953918839188294588583980452939829398529398293984529829852982986704588588548848804298588588704529829852982984588529829804588529829845885881670245386918831886910888538691883698691885431886918838691884318869108883698691882543883884388388543883884386883868805294386983884293869188293869829548848870254316808868816078880758858878860880788831688861088810788808843106878880881067288872838828868788607888078883168088688610788808810728887880788854316878868816708887058488805888678878831688816788708886878843168078886881607388878870384288838803828886788708883168788688167887048880886788788245386818831886188108885386818836886818845318816878868831688816878868853188681883188168788688052431887169889318869789431789817688978931887188942310888170698897088931789817688978923188716988931881768897892543883884381883869845387893818853883818867025438838843883884538838188538838854288288428828802945885838854298298429829870245381688838168788688538168883188168788845381788831881687888538168883188168884523883818823818838188523868838188238188381880245381883818853818838188453818838188538188381884528828388523883882388388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2430464.mids PN4.CrossLeaf.Archive.CrossStrict2430464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2430464.numeric) 11 245) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2430720.mids PN4.CrossLeaf.Archive.CrossStrict2430720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2430720.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2430976.mids PN4.CrossLeaf.Archive.CrossStrict2430976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2430976.numeric) 0 195)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 532 113)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5207
namespace PN4.BankArchive.Chunk5208
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5774993; DFS class starts [2431171, 426629, 29730]; lengths [783, 114, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899558621529485801304047334325922938532513836697665536
private noncomputable def shape : Shape := (BankGlue.unpackShape 1793 0x51367205488418885488488048848820959488094887204516888138688851881386888541881884138881388804518818858188458188581880245188169885813888458858825488418884588588672504188841888041698816988416938881388850488488408188081882095941889094598598725041683888168884168881388804163883788788386881368788628878838688413687886788788386881368788678878838688504188188418818804168881688841386888138688820541881884176989817388985418818841738898173889805488488548841881883672095885882098098720958850980982095880986720945885884098588209488098725409809840918909189548809488209548848850984881367204518813888518813888451881885188188054884884588588209458858809488720541386888138688841382688881382688884513868881386888513868881386878880541881884188138884518813888513888138882054178981388841789813888451881388851881388850488488048848876240516938288698169238789838851369869788388136986978838850169382883881369869788388013698692789838813698697883869845018816888018813888051881388851388813888245013628827888267887088876888382688813678872888672588887258488825888368868788012376886887608801884886808837887688832882768888136788728887624888241881088886288248883688768828850136288278882675888708588088768883826888136788728886725888288725810888825888368868788013267887188868827608801881488868088768868832882768888136788720888288762108888210488388088188628821088883688768288288054168788813878884123878888123878878838845136886878838813688768883885136887688838813788768288288387886240951789817898095138881738998450980985098098245017269889789173868893880172388897891738688938805172388893881723869889738895137897688938817382698893878945018818801881788805188188518817888367209588588209858872509488094885488488250980985887624509809850980918945880958825409138890913889409138890913889094588588624509809809588458858825409809840980985488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2430976.mids PN4.CrossLeaf.Archive.CrossStrict2430976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2430976.numeric) 195 61) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2431232.mids PN4.CrossLeaf.Archive.CrossStrict2431232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2431232.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2431488.mids PN4.CrossLeaf.Archive.CrossStrict2431488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2431488.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2431744.mids PN4.CrossLeaf.Archive.CrossStrict2431744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2431744.numeric) 0 210))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 645 114)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5208
namespace PN4.BankArchive.Chunk5209
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5776786; DFS class starts [2431954, 426743, 29730]; lengths [677, 98, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(-5120,0),(-4096,0),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899558712874731931060387886002570965692243087787573248
private noncomputable def shape : Shape := (BankGlue.unpackShape 1549 0x5136725088048848840885808829094887250418884880413888168884138881388804588581884581885818820548841888584880458885848876250488488041388818841388838854088088408188088520418818841388818840188188088240136886878838813788768883878801387883881387883880413888178884138788817888692504884880417898188413888188504884884088088367248588488248948872409858098458858820948848876245809858098409809825409809840918909189409588095886294882509840980984588098136720541881884138881884518818851881884058858850880882094588581884095885098098720451386888138268888513868881387688838845138688813868885138688813868838845018813888013888138880518813888513888138882045188138885188188451881388851881388840588588508808876254013869288388138697883880138698388138698388401369869288388136986978838698013869288388138697883884051881388851388813888051881388851881388825041362887288827685886887688832882788813768887682882883878841376828868876288258488868288378876888137688876828868838788041327688688788276088081886808876888328827688881376828828872680886882688832882788841376828868876210888821408888826818868837887688288137688688762882488826888378876888045138788817382882883885173888817388838854137887688838817388838841378876888387881378876888388625094138881389840913878980913888450980918850980982504173889817388984137897688938817388980417238889388172889789417382889388173889388045188188581885418884178881883762409809848588245098098509809845885098098624098098488240980984858876240958189509809189409588095882409513889138890951388913889409581890958189264095885098098409581890958189645880984098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2431744.mids PN4.CrossLeaf.Archive.CrossStrict2431744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2431744.numeric) 210 46) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2432000.mids PN4.CrossLeaf.Archive.CrossStrict2432000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2432000.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2432256.mids PN4.CrossLeaf.Archive.CrossStrict2432256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2432256.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2432512.mids PN4.CrossLeaf.Archive.CrossStrict2432512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2432512.numeric) 0 119))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 759 98)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5209
namespace PN4.BankArchive.Chunk5210
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5778336; DFS class starts [2432631, 426841, 29730]; lengths [656, 8, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899558621529485801304047334325922938532513836966105088
private noncomputable def shape : Shape := (BankGlue.unpackShape 1327 0x5316720488488408808820488808870254884388388458858842588588258858802584884882488488672488488208887205884884088588208808817620548843818838188458388583884058188588508803883882504381883818843883880431688816878868831688817688878843817888381788840518813868885388381688850188388013878838838178886205948845885984088059882504884880438789381884388388054884188188548848876240588588058858840885882405818858850880388840588588508808862408808848820584884880488488136702458858845885884288258880248588488248848870245188138885138881388845188188518818842588588258858802458858845885882485884886720453816888138687883885318816978881386878838845381883818853818838188405138881388853883880513888138885381883818820451881885388138884588583884058858805885887204531687888167288872088828868788316878881670888720888288687885316878881672888720888288768883168788816720888288720388808820888678878845318816878868831881687886885318816788788688316888167887088868840513688687883881368868788388538168788831881687888051368876886883881368876828868838788531881768888318816788788688204513878838813876888388513876889388138768893884538188381885381883817888045178981788851388813888453883818853818838188367204888488208887205884884088588205888088672045885884588588408850880882048588488408808872045138881388853818813888453883885388381884508808850880882045885884588588458858088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2432512.mids PN4.CrossLeaf.Archive.CrossStrict2432512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2432512.numeric) 119 137) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2432768.mids PN4.CrossLeaf.Archive.CrossStrict2432768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2432768.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2433024.mids PN4.CrossLeaf.Archive.CrossStrict2433024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2433024.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2433280.mids PN4.CrossLeaf.Archive.CrossStrict2433280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2433280.numeric) 0 7))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 857 8)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5210
namespace PN4.BankArchive.Chunk5211
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5779663; DFS class starts [2433287, 426849, 29730]; lengths [661, 16, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-5120,0),(-4096,0),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899558712874731931060387886002570965692243088056012800
private noncomputable def shape : Shape := (BankGlue.unpackShape 1353 0x531764208808825808858088402581885882588588520880880218818828862408809848824058885808840880887642588825885884258858825808858862488488248848817652408808840880882043818838843888403883880388852043888438878840188788088204318817688883188178884318817888387884013878883817888017888738886259094885904884885204884880882041887894388804884887624580885808840858805885882450880388388508803883884508808850880886240885984882458088580884588588316704258858825885884258858852882880245885884884288288702451388813888513888381884518813888518813888425838858388523883882388388024581885818845885882458858845885887642088588528808842058885882058858850880886428820888240880884808817602543188169883869843188168883868188451388813888538188138882543869838843818838688453818838188538838688205431768888176588582886858876888316888176886887884316878881670888720888288768868831688816788728886878845318816878878831688816788788688531881687888318816878868840513788768883881378876888387885318817688883168881768868878805138768883881378876888388531881788831881768888620543883884138883884583885880458188581884588588205413878938817388938841387688838813878938845387188938178885387893878850417898188438188788041388817898438188387887624058388588058388588450880885088088240538188381885388381880538188381885388381884508388018838850188388018838862405885880588588408808824058188588058188588405885880588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2433280.mids PN4.CrossLeaf.Archive.CrossStrict2433280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2433280.numeric) 7 249) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2433536.mids PN4.CrossLeaf.Archive.CrossStrict2433536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2433536.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2433792.mids PN4.CrossLeaf.Archive.CrossStrict2433792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2433792.numeric) 0 156)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 865 16)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5211
namespace PN4.BankArchive.Chunk5212
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5781020; DFS class starts [2433948, 426865, 29730]; lengths [674, 234, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(-8192,-4096),(8192,12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546318707445391442976508178517786600861882673591415981752320
private noncomputable def shape : Shape := (BankGlue.unpackShape 1815 0x137605429139588829139884291397629880883929829139765888586883985429188291884291390888291397888054291398829188429139689829139885429188298429139882918806542913988291884291397098939829139789896542918829842913988291398859429188976504213568867888578876088868835868856886788813587885878838588213586885867888358858688158386883884231788815878858788138587883858823188158788588138588388024135670880887088876029829802988062989688576028828808860880987602418858388488248848802488828860248882880929836758098098578870988567288288728886720980982098872098829813567088878867029488488029887029880985670288808872882986702458388581884882488488024884882887204884884088829488367580985809858788567288878867209488488209848872098829841356788788267887887885768828876208882882688832678888267885886881357688876208882886288856788788672488824888278878837688288627888258882431076885887880768888176580288858088058688588760588858805868883105876888788768881576880887604888088068885768887602888806888413706888088576888760888068883788765888582881375868858857688876028882886088837887658885828854021368965889386891638896892318818813888201385883883818801689818820413650980989657897299993658098965298298913658789965789729899365889658298943160889816580889658893168981658088965889401632588825888963889136896588938689016358858288963889136896588938689650423178981758897891758897892138588388178982431887188938188417893881388802431709897098917568960989975689609899137580989756896098993758897586298994173582882588897388917358288582889387288924317898710880889317898175808897588941378975889387891378975889387899376094295882958840929588092986094295882984095929809298672540931891788909381890943178891760988098931891765888588945091388909138788950918909138788920954381893884381789938178990945189138895818972540938189093884093816899093818945098091388950980918929409591899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2433792.mids PN4.CrossLeaf.Archive.CrossStrict2433792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2433792.numeric) 156 100) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2434048.mids PN4.CrossLeaf.Archive.CrossStrict2434048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2434048.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2434304.mids PN4.CrossLeaf.Archive.CrossStrict2434304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2434304.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2434560.mids PN4.CrossLeaf.Archive.CrossStrict2434560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2434560.numeric) 0 62))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 881 234)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5212
namespace PN4.BankArchive.Chunk5213
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5782835; DFS class starts [2434622, 427099, 29730]; lengths [362, 103, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(-4096,0),(8192,12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546318707445482788222637934858338277509909833320667071660032
private noncomputable def shape : Shape := (BankGlue.unpackShape 929 0x13675029418884298298029413976888813978884291398829139885029488294880294139881882941881887504298298429829802941398818842982989675204135885868838588158388388438188388401583888138880188188204135678886702988088708809856748887886742088088288208848872488488298356886788788567888672488828872882981357886788788578876488868835868856886788788431580688878815788760888688578867887883158688815867888586884013578876886885768887628886883788768828813758885788762888688387688801375888587688838788137885878838788520413888188438880418884188820413758689975862989937897586899135878975868993878943178981758897893188178984013789758893878913878938801738893881789875204138881884388840188808820413658789965872989936896582989136896588938689431881658896893188168984016385889689138689388016388981689893672950980948829094887509488094889675209438838840980982094318916788893189168890941388913889250948809438189381895094880948872540980980943818938854098840980989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2434560.mids PN4.CrossLeaf.Archive.CrossStrict2434560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2434560.numeric) 62 194) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2434816.mids PN4.CrossLeaf.Archive.CrossStrict2434816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2434816.numeric) 0 168))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 1115 103)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5213
namespace PN4.BankArchive.Chunk5214
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5783767; DFS class starts [2434984, 427202, 29730]; lengths [80, 90, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-5120,-2560),(-8192,-4096),(12288,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711032290163817031612976039072305660054560670851497213952
private noncomputable def shape : Shape := (BankGlue.unpackShape 339 0x760295413972968829839298139762982982968839788413976298298296883929813976298298296883929852941390788839813907888842913907688878839829139076888788398029541396298939813967899841396298939813967899398529413988139884291396898291396898602954139729893981397298984139729893981397298939852941398813988429139789829139789809529413988188429139882913988)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2434816.mids PN4.CrossLeaf.Archive.CrossStrict2434816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2434816.numeric) 168 80)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 1218 90)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5214
namespace PN4.BankArchive.Chunk5215
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5784112; DFS class starts [2435064, 427292, 29730]; lengths [411, 107, 1]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(-8192,-6144),(12288,14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756127470402172338530036376019431424923409107004609831911424
private noncomputable def shape : Shape := (BankGlue.unpackShape 1037 0x31760529481882941398813929885392948839429829188052918829481885392983929488065294882948188965392984398392985839488760929809298609298092981765024135885878838588315868858815876886885868841388815838288388243818831881580888418813888024137648588488648887648582884858864858848837688876485884884868831567088878876048298488048886048880987658098588586881576024888488028886028880987640288288023188a18823888420888026898288640288802789828840980985672882887887624809848820988620988298413278882768888382881327658885868878827658488588586887688832688827688868842310888107688880788813876888388231076888788078881076584885885868876888076588858878813076888857688876288802888382768888502461889163889388481882483884818820461387893889613587895789729893858298943861889318861088894016898168880163828896388913868938865024738897381889481882483884838802471384883889731098815689609895868994178981738288978942387891789823789710888931887188850929488094298291887625094838809438189381098950914889140980938892509388093848851098914809896209538848388509840981098929509810989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2434816.mids PN4.CrossLeaf.Archive.CrossStrict2434816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2434816.numeric) 248 8) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2435072.mids PN4.CrossLeaf.Archive.CrossStrict2435072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2435072.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2435328.mids PN4.CrossLeaf.Archive.CrossStrict2435328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2435328.numeric) 0 147)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00208.records PN4.Certificate.Domain.DomainBlock00208.all_ok 1308 107)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block29 PN4.Local.CapBoxData.ok29 34 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5215
