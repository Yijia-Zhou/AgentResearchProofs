import CrossFrames3807232
import CrossFrames3809280
import CrossFrames3811328
import CrossFrames3813376
import CrossFrames3815424
import DomainBlock00347
import DomainBlock00348
import DomainBlock00349
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData050
namespace PN4.BankArchive.Chunk8352
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9144738; DFS class starts [3808903, 711966, 51564]; lengths [37, 51, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-5120,0),(12288,16384),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391970252803677190065823800591854029502602880862928896
private noncomputable def shape : Shape := (BankGlue.unpackShape 175 0x3096297489458892975489489458892679094513098298913098692989970954130987929899413098298990945130929820968788098913092982096878809899609745889458897095489418990945123888912388899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3808768.mids PN4.CrossLeaf.Archive.CrossStrict3808768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3808768.numeric) 135 37)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00347.records PN4.Certificate.Domain.DomainBlock00347.all_ok 1310 51)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8352
namespace PN4.BankArchive.Chunk8353
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9144914; DFS class starts [3808940, 712017, 51564]; lengths [432, 337, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(8192,16384),(-16384,-12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731419742631631982342444205235195512008088960662301404441886720
private noncomputable def shape : Shape := (BankGlue.unpackShape 1537 0x4137062959439109809813909839098295943910768887880983910729829878809862945939859398294593918859391880692959439178983917898629459859829459398598760259431690978969098169709298969729891369097298969709298936909298692970989594130969869278978930982698813096928869270989789230986978838825943018881690298869029883106988069881690298298690298859431881088088138028883828802594317062958829584886298298069298682987609809298092981760258488584882588588025488483818858481882584838858488609298205848858488058858876209588098209584880982690958860980981307659294895929439896929594897629829598629829876059246938894188925948959489059243108878815978878894138889259438018889594388962909598205947188995943889059489594893709629829809296887265909489590941899609598095982695909489609809859413702688868802698887260880588868820698808837209882882768887881307265985986882698827688878827605948959805948959860980598870685986880698823709809876098098688309876888259431076888688076888688107628825888629828867887880768288269886288788301768298298768298298178829810762598825948959826959868826789788687882076598598695986878807688688688594310788808810278882882088831027888808810276888788268882078888629095941388388138882059413709298972909897329829897130929829096983290982969895943718891702988972989371088897102982982989059417309820988973889173098209889738288959431881789831881728898370962945985982945985980962945988294598598762095943189169298913829890945913889591892095943109891276880987889310989126098709880989094591388959138892695909431891789931891729899609459859809459189591899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3808768.mids PN4.CrossLeaf.Archive.CrossStrict3808768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3808768.numeric) 172 84) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3809024.mids PN4.CrossLeaf.Archive.CrossStrict3809024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3809024.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3809280.mids PN4.CrossLeaf.Archive.CrossStrict3809280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3809280.numeric) 0 92)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00347.records PN4.Certificate.Domain.DomainBlock00347.all_ok 1361 337)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8353
namespace PN4.BankArchive.Chunk8354
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9146453; DFS class starts [3809372, 712354, 51564]; lengths [67, 61, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,-2560),(8192,12288),(-12288,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134956476663372646976851284409982585088502268051840843776
private noncomputable def shape : Shape := (BankGlue.unpackShape 255 0x107629453910980981390983985391098098391098098295439107298878809839107298298788098413907298298839098391029788298098692954391789839170989789439178983917098987629453988539839829453918839853918839088629458858829453988539887096294588588294588588290964884588588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3809280.mids PN4.CrossLeaf.Archive.CrossStrict3809280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3809280.numeric) 92 67)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00347.records PN4.Certificate.Domain.DomainBlock00347.all_ok 1698 61)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8354
namespace PN4.BankArchive.Chunk8355
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9146711; DFS class starts [3809439, 712415, 51564]; lengths [99, 108, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(8192,12288),(-12288,-8192),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378629747554017948399845436710400440682455046481238423477698560
private noncomputable def shape : Shape := (BankGlue.unpackShape 413 0x02453169097896909298169709298969297893691094880929816947098909298692978951369097298969709295899369092986929709893691097298909298691092975889290978954130969869270989098230986983881309692886920978909823098697883884169309820988238698816930928820978909823698690983882543018886910298802988301692986981881690297892986929088436901888691029882983069129881886910297892982984531881088813869838851308802698883828813806988388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3809280.mids PN4.CrossLeaf.Archive.CrossStrict3809280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3809280.numeric) 159 97) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3809536.mids PN4.CrossLeaf.Archive.CrossStrict3809536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3809536.numeric) 0 2))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00347.records PN4.Certificate.Domain.DomainBlock00347.all_ok 1759 108)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8355
namespace PN4.BankArchive.Chunk8356
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9147127; DFS class starts [3809538, 712523, 51564]; lengths [193, 57, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(8192,10240),(-12288,-8192),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191858617390518518438493425338948194386778298403445400420352
private noncomputable def shape : Shape := (BankGlue.unpackShape 499 0x5310764298295884298295886942982987629829488629829870962982980929817604258882569388693885882485884858804258858825318814878883148881487884885138881388824588538088380884858860929488024588573889738894858824858848872640980958840980958860980948826940980986098098130764588295884588295884698692987648298482986488482984760288288205885880588862982088088760256948885882588588205438831881788848138885384883880514888188588629098205748898588058883297096880982764588095884588095884695886909588764809848098648848098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3809536.mids PN4.CrossLeaf.Archive.CrossStrict3809536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3809536.numeric) 2 193)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00347.records PN4.Certificate.Domain.DomainBlock00347.all_ok 1867 57)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8356
namespace PN4.BankArchive.Chunk8357
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9147627; DFS class starts [3809731, 712580, 51564]; lengths [557, 199, 16]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(10240,12288),(-12288,-10240),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191662457961333357287688435089748793135288679660431444295680
private noncomputable def shape : Shape := (BankGlue.unpackShape 1543 0x31076295483918843983918829543918839102988843910888391029882986929548398439839718897629588293958488629588295880929768588688176024569318817898693109881480982985693109809817098929869310929809298109297892978954169388816923888269884169388288169230980983882693888245386983869088530886901888306918886901298298188548388438838188024531076886987887098098176480884802888609848288276886987883104788768298698768880972988147680886887602888025888288069288288247887680986987486888531076582985829869582987682986880929788176508802488828850288288024859388488248882569088690488805869868827658098580985698690987685809868831076294858829458853983918869294858876298294882968809297688817602458698569aa45885188169a82458853883869a48588024538188aa4581288851a8a2458388538aa458853880a8026945878957a9a69458857897a926945885789387a9648588485882760948581890945885189138a96909485887609809488096884513208882788823888123078887480884883878823878885123076888870688688069883088708882309878838812307684858869876888706485884858188684880694886883078880768887882309870980983882453018880178828818830188801487688827888178885301788298801768288269882768888127888288301768298298298188012764884858388694887684886882768485886987688812768887882688854381883088102888843810888301888102788882882069457318812988973109881482982989571309829098329829897130929829096983298290989695438789378970188894387088937018889701298818890695417898172388897894172889817238098388972889654884818854838843883818827609548138894189138890954138891382098894138288913098209889690954818941891388976095880915488488960958809588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3809536.mids PN4.CrossLeaf.Archive.CrossStrict3809536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3809536.numeric) 195 61) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3809792.mids PN4.CrossLeaf.Archive.CrossStrict3809792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3809792.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3810048.mids PN4.CrossLeaf.Archive.CrossStrict3810048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3810048.numeric) 0 240)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00347.records PN4.Certificate.Domain.DomainBlock00347.all_ok 1924 124) (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 0 75))
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 364 16)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8357
namespace PN4.BankArchive.Chunk8358
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9149170; DFS class starts [3810288, 712779, 51580]; lengths [675, 247, 27]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(10240,12288),(-10240,-8192),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191858620383719544315247479990370570113739502523420793389056
private noncomputable def shape : Shape := (BankGlue.unpackShape 1897 0x1307629453988539109883918829453910888391885391029882983910298829869294539885391883918867294839829488729458839588294887602456931480984881480984829869138485883885693109298092981092978929098693109298098109294882909845169238882881692888516923098098388269388816923809838826938882453869018883869088530691888690129829818836908869012988188453888513808881388820453140788807682986987688840980929814768088688760288802588828862982088842788827680986987688813408806878868846878867288298725888288438288329098268788788531076429829395884293958829395aa6942982939758896729829872948398298290976888176042569488694885882a51a2881a2882458835885aa4850880880425aa51488814888a2453848838488a45885aa26940574889748895880a370a897a9069458817a97588964858848578818827640980915889409158890915aa9694098091758899760948809481890968813064758897295889742982953918884298295886297887429829829846270588890789788720548a85880588820588808862075a694889756938889075169888975888720a5a3808805a1288852a88205a748895387a980517898858832909768882467588975098858867095889709513889809588764809840980984688096884530148888014827888248881488830188801482882881885301296882981880126748388974838058884838867887480888276488483886948876888126878868826888301296882981880126487897485884858867887488826789748886881268788688268880451230487888487088838488238488812438830886883882388851230764884818869488768880764815888418812588886948188764884828868830768888076888788230987098098388123076848869876888076488485884869867887488830788807688878823098768098098388451382888138885130880278888238881308820688882388826904571348848298382989713848298483889571309298290969832909829098971309298429098290983298294889453871889387188953071889870129829818893071889871029882989069451728898178985172309809838897238889172380983889278986458851888451888538188138883290976848868827609451898513869891388909451382889138895130982098891309820988969094518985138891388976095880945881588960948809488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3810048.mids PN4.CrossLeaf.Archive.CrossStrict3810048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3810048.numeric) 240 16) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3810304.mids PN4.CrossLeaf.Archive.CrossStrict3810304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3810304.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3810560.mids PN4.CrossLeaf.Archive.CrossStrict3810560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3810560.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3810816.mids PN4.CrossLeaf.Archive.CrossStrict3810816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3810816.numeric) 0 147))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 75 247)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 380 27)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8358
namespace PN4.BankArchive.Chunk8359
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9151067; DFS class starts [3810963, 713026, 51607]; lengths [222, 29, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(-2560,0),(8192,12288),(-12288,-8192),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191858617390564190364660016055144535455658184871316608270336
private noncomputable def shape : Shape := (BankGlue.unpackShape 501 0x541307268488688269882768888270648848588684880694886887068880882370988768098098309878813027658488548848188695848876886982768868878827065148881488845188188512388881238888658854884880695488481886588588076815888698768868823097887609809809830987098841302768488486987688827688882760488804858848804869868870688808823709887680986883878813027654884884588518818869485887684886982768488688788207645885188188451288818851203888881203888886945885188188765884588588658848807618814888698768882309788760980980983098788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3810816.mids PN4.CrossLeaf.Archive.CrossStrict3810816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3810816.numeric) 147 109) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811072.mids PN4.CrossLeaf.Archive.CrossStrict3811072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811072.numeric) 0 113))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 322 29)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8359
namespace PN4.BankArchive.Chunk8360
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9151568; DFS class starts [3811185, 713055, 51607]; lengths [272, 24, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(-2560,0),(8192,12288),(-12288,-8192),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191858617390564190364660016055144535417879253008359580780544
private noncomputable def shape : Shape := (BankGlue.unpackShape 591 0x245301768868876888168881076248882485884882694886886288728880276848869876888268788830167887882981881062487897887248588488248882687886882067897488868807688885301762982982982978816878829810276548848388543883801888438838018886954884838876588548848865885882678973858886878820765848854884838869584886789788067887886883016298729829829688129829810267458853883889745380883883588502188880218888458838588674885887458858848826789738488868788206748588974588538838848588678974888067887488868854310288808810278882882088831027888808810276886886882688820688884130882078888382881302788882067887888088382068888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811072.mids PN4.CrossLeaf.Archive.CrossStrict3811072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811072.numeric) 113 143) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811328.mids PN4.CrossLeaf.Archive.CrossStrict3811328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811328.numeric) 0 129))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 351 24)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8360
namespace PN4.BankArchive.Chunk8361
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9152159; DFS class starts [3811457, 713079, 51607]; lengths [99, 101, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(8192,12288),(-12288,-8192),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439232849990248155098709475578939949920356409159255535848013824
private noncomputable def shape : Shape := (BankGlue.unpackShape 399 0x629094513883889513829838813888204513709298972909698973298296989173092982946986909897329829488957130929698290969588329098296909897130929698290969489329098296909895437188917029889729893710298808897102969829829088943178981702988972989310729898708891702969829897298904517309820988973889173288209889723888951730982096980989732882889137098972096980989273889789453188178981387893885318817288928831881278988)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811328.mids PN4.CrossLeaf.Archive.CrossStrict3811328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811328.numeric) 129 99)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 375 101)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8361
namespace PN4.BankArchive.Chunk8362
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9152558; DFS class starts [3811556, 713180, 51607]; lengths [50, 53, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-2560,0),(8192,12288),(-12288,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134956476663372646990143767191927780334244589122273427456
private noncomputable def shape : Shape := (BankGlue.unpackShape 205 0x2760945318912989138298951309829891382989095431098912096880989132982096880989413298209809891329820968809896909541387899137897298994138298913298298976094518985189809451388918951388912889609458858809458851898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811328.mids PN4.CrossLeaf.Archive.CrossStrict3811328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811328.numeric) 228 28) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811584.mids PN4.CrossLeaf.Archive.CrossStrict3811584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811584.numeric) 0 22))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 476 53)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8362
namespace PN4.BankArchive.Chunk8363
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9152765; DFS class starts [3811606, 713233, 51607]; lengths [30, 47, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-5120,-2560),(12288,16384),(-12288,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134956476754717893106607624961659233114941421362551472128
private noncomputable def shape : Shape := (BankGlue.unpackShape 153 0x076294539109809839109809892945391072968829829809298391029768882980929896929543917098978994391709897899762945398398929453901888390188896294588929453983989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811584.mids PN4.CrossLeaf.Archive.CrossStrict3811584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811584.numeric) 22 30)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 529 47)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8363
namespace PN4.BankArchive.Chunk8364
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9152920; DFS class starts [3811636, 713280, 51607]; lengths [53, 70, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(12288,16384),(-12288,-8192),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378629747554018039745091566466740992359103073640967674567606272
private noncomputable def shape : Shape := (BankGlue.unpackShape 245 0x02451693097298972909599969329097882970989693109729890929810929754998929097899451693092882709890982693098788693881693092882097890982693098098693889245301692986929818816902978929869290883069129886986910297892982908894513088206988838288138690883889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811584.mids PN4.CrossLeaf.Archive.CrossStrict3811584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811584.numeric) 52 53)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 576 70)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8364
namespace PN4.BankArchive.Chunk8365
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9153169; DFS class starts [3811689, 713350, 51607]; lengths [251, 202, 24]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(12288,14336),(-12288,-10240),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191662457961379029910753313260024631459302259525056989249536
private noncomputable def shape : Shape := (BankGlue.unpackShape 953 0x13076295943910988929594391029829829896929594391789897629593948929593948929659859398762059469130929872909588932909829709899594306918886901298298188905941692309809838826938889594138288892059413076295391883941889295394a939a6929539789397489976295882958390a829685887620a53489469a9a05169a26988a5201888801489288382880a2a501a28838288a2690a573088a9a069571a2889a65827389985723888870a38848930929768868827609513889143889909513098a91a9690951789917489997609588095812a896098095889594301297882981298801276538838048985380489830a80a869583807898765885803888685882765885838108886958876886881276886987882768888905941230765885813828886958876888076518812489885124898812a828869581278988765885821888685883076888807688698788230978870968809838098959430128888102768888820888926905947130929829096958832909829690989959437018889701298298188996095941889059417230980983889723888995943817888932909768598688276095941382989909594130982098098996909594138789997609594890959148996095980959489)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811584.mids PN4.CrossLeaf.Archive.CrossStrict3811584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811584.numeric) 105 151) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811840.mids PN4.CrossLeaf.Archive.CrossStrict3811840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811840.numeric) 0 100))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 646 202)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 407 24)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8365
namespace PN4.BankArchive.Chunk8366
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9154123; DFS class starts [3811940, 713552, 51631]; lengths [44, 44, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,-1280),(12288,14336),(-10240,-8192),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191858620383765216938305712020667483858388563352744936620032
private noncomputable def shape : Shape := (BankGlue.unpackShape 175 0x1067295439109883916909884391698839169889729395410298298298102978829829841029829829810298298298293945178981098851709898109886729394882939488729394588058882939488092976839189688)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811840.mids PN4.CrossLeaf.Archive.CrossStrict3811840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811840.numeric) 100 44)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 848 44)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8366
namespace PN4.BankArchive.Chunk8367
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9154300; DFS class starts [3811984, 713596, 51631]; lengths [98, 89, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-1280,0),(12288,14336),(-10240,-8192),(-2368,-1184),(0,2368)]
private def inputKey : Nat := 33132357876743462842891543395287346060275382512583566639783534580261216862208
private noncomputable def shape : Shape := (BankGlue.unpackShape 373 0x0725469310929789092981092976948892909789691309729897290948993092982970999469310929809298109297588929098693109729890929810929769588929098541692309809838826938881692309809789380982693809884169230980983882693888169230980983886923888927543069188869012982981883069188869012978929818843690188869012982981883690188869012982981889754138088813869828841386888381688845188388513988388)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811840.mids PN4.CrossLeaf.Archive.CrossStrict3811840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811840.numeric) 144 98)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 892 89)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8367
namespace PN4.BankArchive.Chunk8368
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9154675; DFS class starts [3812082, 713685, 51631]; lengths [401, 221, 144]. -/
def input : Box := [(0,1024),(0,1280),(0,2048),(-1280,0),(12288,14336),(-10240,-8192),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932577720450840715625797147294406034760274783938722898739478528
private noncomputable def shape : Shape := (BankGlue.unpackShape 1531 0x2543107629394169a298a2939a69293947a9a76293904888293904aa829639839048880929768398688127a69a07a694aa76401a2a8382880a382a8a6423898238984230a8a108882a10a882760914309869aa9091a96909147a9a97609124888909124aa8909618912488891307629439a9a6929439a96729394892939489729394a92939489760a2a40a38a9a629094590198892a0a459a932909768139896882760941a99a690941a997609148990914a9960914899091489943106729543969839a48398972954aa43918839a29543918839a48398629758858872939548848829395882909678875888160275a4aa9754aa4169a869a92754aa469a69a9754268a80a84868854808848827a05a4aa54aa4387a93088a07a54aa417a981a2a875a42a8a54238882a848028882609754169891a948189970954aa4138891a9095417a991a948138896097588588709154884889091588931067295439a39a394889729539a394aa295394aa394886729395882987293950a882939588092967887398816072a5a4a69a9275a4a69a9754a68a468868854388848807a2a5a4a1a28827a5a4a38a75a4aa54a0a8438838826709541a91a914889970951a914aa909514aa914388896097158898097152a889158895412307613824888813088248a82388869138248888768868807612458869a4882488812a4588a24aa8691247897a948824888762108888214088a81886821488883076888807681886987688823097880976888380981230764188941382a889694138889768388688076412a88914a94a969412a889764288942a8964894288930768869878807681248988698768882309788097688830980984123067548889754818848854888678878806751488848897514aa488418812888548188488675888752488848858830768888067897158888687882309688096878838098123067548889751384888381885388867887880675148881488897154aa4288825a881548824888258886758887251488888258883068788806789718886882309688096878838098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3811840.mids PN4.CrossLeaf.Archive.CrossStrict3811840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3811840.numeric) 242 14) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3812096.mids PN4.CrossLeaf.Archive.CrossStrict3812096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3812096.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3812352.mids PN4.CrossLeaf.Archive.CrossStrict3812352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3812352.numeric) 0 131)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 981 221)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 431 144)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8368
namespace PN4.BankArchive.Chunk8369
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9156206; DFS class starts [3812483, 713906, 51775]; lengths [280, 41, 21]. -/
def input : Box := [(1024,2048),(0,1280),(0,2048),(-1280,0),(12288,14336),(-10240,-8192),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932577720450840715625797147294406034760274783938722898806588416
private noncomputable def shape : Shape := (BankGlue.unpackShape 683 0x253401297688829688129880129687882968812982984012673048880469a69a48897304aa80a4588a304888047a9588488670384888870384288a38838048882673810888973018881048a8288381048888678878812678973888687882687888012674380a899734a94a94380a896740889489740a8940889267438899743810a88943818896788718881267897380888687882678978868834012968788296881298801629829788296881298840126753848848897530a84aa4388380885384884886758887504888488588267548889754838848854888678878812678973888687882687888012675384883848897350a8854aa0488835885488488675888705384888858826754888975381488838188538886788788126789738886882687888541302888206878888238088813028882067887888088238088841302888206878888238088830128888102687888820888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3812352.mids PN4.CrossLeaf.Archive.CrossStrict3812352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3812352.numeric) 131 125) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3812608.mids PN4.CrossLeaf.Archive.CrossStrict3812608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3812608.numeric) 0 155))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1202 41)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 575 21)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8369
namespace PN4.BankArchive.Chunk8370
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9156889; DFS class starts [3812763, 713947, 51796]; lengths [88, 98, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-1280,0),(12288,14336),(-10240,-8192),(-1184,0),(1184,2368)]
private def inputKey : Nat := 33132389797807393530304591967341104351129752926314489409237738091903803473920
private noncomputable def shape : Shape := (BankGlue.unpackShape 371 0x20457130929698290969749893290982909698973109296982909812909695982909698957310969298290981690929478992969098973109692980929816909299296909894530718898701296982981889307188987012969829818895307129889870129698298129889307188987016929829818890451723098096983889273889817230980969838892738898517230980969838098927380989817230980983889273889845381288838128885308812789883812888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3812608.mids PN4.CrossLeaf.Archive.CrossStrict3812608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3812608.numeric) 155 88)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1243 98)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8370
namespace PN4.BankArchive.Chunk8371
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9157260; DFS class starts [3812851, 714045, 51796]; lengths [40, 40, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(-1280,0),(12288,14336),(-10240,-8192),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191858620383765216938312358262058456456011434513280152911872
private noncomputable def shape : Shape := (BankGlue.unpackShape 159 0x267095413869891386929891438698386989970915430982098098309820968809843098209809830982098098909145387298938298538729893829896709148890914889709145885889091485889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3812608.mids PN4.CrossLeaf.Archive.CrossStrict3812608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3812608.numeric) 243 13) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3812864.mids PN4.CrossLeaf.Archive.CrossStrict3812864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3812864.numeric) 0 27))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1341 40)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8371
namespace PN4.BankArchive.Chunk8372
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9157419; DFS class starts [3812891, 714085, 51796]; lengths [0, 1, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(14336,16384),(-12288,-8192),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191858617390655536307688059849775709358819037997322035281920
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1381 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8372
namespace PN4.BankArchive.Chunk8373
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9157420; DFS class starts [3812891, 714086, 51796]; lengths [154, 46, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,2048),(-2560,0),(12288,16384),(-12288,-8192),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191858617390655535610789772395693736185827841977060872439808
private noncomputable def shape : Shape := (BankGlue.unpackShape 399 0x453017629829829688297881298298102765938408895934894021888896959438088976594895943889659859489276388385986959876886882076594895943818896959489678975988067887598868830162978872982982968812982981026734885408808848088973458805888540218888021688888402188880218888348845088088507898088674588388488734884588588384882673889738488388678878820674588388973485884518818851881883588458858867897388806788718886889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3812864.mids PN4.CrossLeaf.Archive.CrossStrict3812864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3812864.numeric) 27 154)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1382 46)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8373
namespace PN4.BankArchive.Chunk8374
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9157819; DFS class starts [3813045, 714132, 51796]; lengths [194, 49, 0]. -/
def input : Box := [(0,4096),(0,2560),(2048,4096),(-2560,0),(12288,16384),(-12288,-8192),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191858617390655535610789772395696212103685344600567832395776
private noncomputable def shape : Shape := (BankGlue.unpackShape 485 0x04513027659489594138889695948976859869827685986887882706594128889591420388889489659489594188906959412888965985948907659859188695987688688230978876098098609809830987098098130276458815888145388388538838848588694158885887681886982768388688788207614528828852882884881542038888203878838884203888820388884588588691452882885278982884858867458818848871458858848814888076188148886918867887882309788096788788309809894513027888820768598688688078883088206888813027888820678878868806888328820688889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3812864.mids PN4.CrossLeaf.Archive.CrossStrict3812864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3812864.numeric) 181 75) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813120.mids PN4.CrossLeaf.Archive.CrossStrict3813120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813120.numeric) 0 119))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1428 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8374
namespace PN4.BankArchive.Chunk8375
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9158304; DFS class starts [3813239, 714181, 51796]; lengths [65, 76, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(12288,16384),(-12288,-8192),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439232849990248246443955605335280501597004436318984786937921536
private noncomputable def shape : Shape := (BankGlue.unpackShape 281 0x62909451382983883188129889205471309296982969095948932909829690989947310969298290981692909549849929690989954370129829818897102969829829088994307129829891881702969829897290889904517309288209698098972309868838891370928897209698098923709897098938894531088817208889288310888120789882889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813120.mids PN4.CrossLeaf.Archive.CrossStrict3813120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813120.numeric) 119 65)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1477 76)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8375
namespace PN4.BankArchive.Chunk8376
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9158585; DFS class starts [3813304, 714257, 51796]; lengths [37, 55, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-5120,0),(12288,16384),(-12288,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134956476754717893119899904919508391844700078900850475008
private noncomputable def shape : Shape := (BankGlue.unpackShape 183 0x370962945889295489489290964895489489276094513098298913698298990945132909820968788098913290982096878809899690954137892989941329829899760945189890945123888912388899609458890954189941899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813120.mids PN4.CrossLeaf.Archive.CrossStrict3813120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813120.numeric) 184 37)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1553 55)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8376
namespace PN4.BankArchive.Chunk8377
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9158771; DFS class starts [3813341, 714312, 51796]; lengths [413, 326, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(8192,12288),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870620665414388830991413067174766240676528164716544
private noncomputable def shape : Shape := (BankGlue.unpackShape 1477 0x1370296594179398798179390987989296459398593984598598062959413902982983929813902978829839298295941392983981390983929862945939188593901888294593985939872605947913092982960989329829879130929829096893290982968959437910888791029882983790188879102988298960594179238689879288179230980983887923888459179388798591793887980945912888592389862059413706295889629829860295848829802958829876205848858805885882909862054884813888584880584818858488205848858805885883729688629098298276095889609584880958876098860980981307596294899659294895929489729688629598592987265904791889489960594188959489095986592041359859788382889438018889041238888948925904618899489590489489372909829096882765909489965909489590948976098598609598590985943017298688298178829810726896886258882887288288270689806888780883017298629829829788178829810725968968826594895986598598725988268868820765989659859878688078688788059412370689860888760888605888088738688368868823786887868838788123076598965985987868876059880986059148985980598830786887887608886088088237098098768860988378878845913028882780887883288278885913027888820786887880788832882078888205941360979896792909893629896297989163097929979295909996329788297989594301689868916029889298306178829896298961079298298290889059412638798963889238881263798790989638798926388968945913828828859310888126898832976094598598094598860945985980945985982760959431891798931891798996095941329827868878891329827098098788959094138298913298298976094598598459098590986094591288959123888909459859189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813120.mids PN4.CrossLeaf.Archive.CrossStrict3813120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813120.numeric) 221 35) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813376.mids PN4.CrossLeaf.Archive.CrossStrict3813376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813376.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813632.mids PN4.CrossLeaf.Archive.CrossStrict3813632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813632.numeric) 0 122)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1608 326)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8377
namespace PN4.BankArchive.Chunk8378
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9160250; DFS class starts [3813754, 714638, 51796]; lengths [52, 59, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-5120,-2560),(8192,12288),(-12288,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020518715393039469493628512698771972938127755963680178176
private noncomputable def shape : Shape := (BankGlue.unpackShape 221 0x07296541397983981397909839798410988139098392989629451390296882983929813906298298298390985139029688298392981390296882983909829541392983981390983929843910988391098872964588539884588588629453918839853901888390882945398853988)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813632.mids PN4.CrossLeaf.Archive.CrossStrict3813632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813632.numeric) 122 52)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1934 59)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8378
namespace PN4.BankArchive.Chunk8379
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9160473; DFS class starts [3813806, 714697, 51796]; lengths [44, 67, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,2048),(-2560,0),(8192,12288),(-12288,-8192),(0,4736),(-4736,-2368)]
private def inputKey : Nat := 24764442498080980641567270233633808424027439127676775595273335820828274606080
private noncomputable def shape : Shape := (BankGlue.unpackShape 221 0x06451793092982909689793298296891379092987929094887932982948857913092968929096588932909829609897913092968929096488932909829096899645379108887910298829830188817902988792985307912988798791029829829830791298887910296892982989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813632.mids PN4.CrossLeaf.Archive.CrossStrict3813632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813632.numeric) 174 44)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00348.records PN4.Certificate.Domain.DomainBlock00348.all_ok 1993 55) (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 0 12))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8379
namespace PN4.BankArchive.Chunk8380
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9160697; DFS class starts [3813850, 714764, 51796]; lengths [182, 63, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(8192,10240),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398509883351849751813953092589080703471435371509727232
private noncomputable def shape : Shape := (BankGlue.unpackShape 489 0x513076294858896429829583982948588729688629488298726405888057918879188588960485884880948862405818858805138487883881348848788384885381883818804588512888123888848581882405888056188961889588048588485883297098609809827640980989640980958840980987609809860948809831067429829842982958847929879298672984298298297882909786881472608890689862058858805888028828872605791887985889065889688602541881387883884838188512888188253848088388588025638896895882588827460989609896409809588409809874688098648098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813632.mids PN4.CrossLeaf.Archive.CrossStrict3813632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813632.numeric) 218 38) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813888.mids PN4.CrossLeaf.Archive.CrossStrict3813888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813888.numeric) 0 144))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 12 63)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8380
namespace PN4.BankArchive.Chunk8381
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9161187; DFS class starts [3814032, 714827, 51796]; lengths [549, 193, 16]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(10240,12288),(-12288,-10240),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848605239080698190698946823703893187829213852692357553602560
private noncomputable def shape : Shape := (BankGlue.unpackShape 1515 0x13072964583985398391889629453918839108885391029888391029882982945839853918839188729648886293948588294887260457913829838879130984829838298579130982909832982987913092982909689329829098457938838791885793801888379018887901298818890645179881792888517923888798179238098879288964588578817888458858862045130768968878876482882986482088848288329788276896887881304788768962988487868847288628887260889688620588808820888329098247887689609887868851307568962989658298582987582986582988756288298620488808829098652088088204859188488048885288204888088329097882765809896580985809876886580988130729648588962945885398391a829485887296886294882987260458798579aa4588579879a90645885798179a896485884886204513888aa45838088538aa04581288851a8a458852882a82045868956a9a45885388386a904588518816a98485883290978688276094858896094588518913889094858876098098609488098453018881078880288830129888104827888288024888853017882988017288268882786888128828830129788298188012764889648583884858876886488827689648588878688127868878827888045123088788388238881230788874886883878823878885123078688876886088830887882309878881230768964858887868870648896886048581884880488830788807868878823098709860988388451388813828885138208882881308820788882388820456138798388961309848298382989561309879582983298298961309298297909832909829798945386188930886018889530886018889306188986012982981889045168981628898516238889288126309809896388926388984581885138882381888329097688648882760945885189179899609451388913828895138209889130982098890945818951388913889760958809860941891588909488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3813888.mids PN4.CrossLeaf.Archive.CrossStrict3813888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3813888.numeric) 144 112) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3814144.mids PN4.CrossLeaf.Archive.CrossStrict3814144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3814144.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3814400.mids PN4.CrossLeaf.Archive.CrossStrict3814400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3814400.numeric) 0 181)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 75 193)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 596 16)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8381
namespace PN4.BankArchive.Chunk8382
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9162702; DFS class starts [3814581, 715020, 51812]; lengths [671, 239, 29]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(10240,12288),(-10240,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801401503084377726505868604514964807664675555346902695936
private noncomputable def shape : Shape := (BankGlue.unpackShape 1877 0x3106729453988539188391882945391088839188539102988298391029882982979453988539109883968967294882945883958829748848829097688648881270645791348098482983829879318814829885791309298290948832909829098793109482980981429098290982948896453879018883879853079188879012982981883079887901298818896045134068868806782987986788847288628887260889068986205888088028828834298290984278882768960988786883410888106788868809814786887068928860288808842882786887885130729648395889642958829395aa294839588297648886483984887246057948879488588906a96579a38a9064588179a792a8964852882884858862405aa53848a38488a0451288814888a45885aa02456488964889a458851a81a2882458853088a38a48528808832909786882764098091588996409158890915aa94098091588970968860948189094883104672982987929867295882953918887929588674829842982984298298092967888146702588828802548a851888253888807925888279878867025a7948851798882538798858802a5a1288825a3808850a8807925a64889561a8982795386898785882476098960980987609588960951388980958809678488487884530148888014288268882487888128883018880148288482881885301297882981880127648388964588380588848388768864808882764889648388488786881276896887882786888301678298298298298012674884858848798678488488267848848798688126788868826888045631098488148098298963481884810988956310929829098109294879829098963109488098109294882909894538601888938689530618898601298298298930689860129888907645179288817988517923098098388279388817923809838827988964512304878884807888380882384888123088480883882388851230764889648188488786880764818896418812588884818876886482888306788880786887882309809788388123067848848798688047868867858879867848848830688806788868823098096883884516238889816388985162309809838892638898162380983889263889876458851388838188458852888645381288838188530188812078688882883018881026888828845388853821888382882760945885138891388996094513828891388951309820988913098209889094518985138298913889709648848860945881588909488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3814400.mids PN4.CrossLeaf.Archive.CrossStrict3814400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3814400.numeric) 181 75) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3814656.mids PN4.CrossLeaf.Archive.CrossStrict3814656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3814656.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3814912.mids PN4.CrossLeaf.Archive.CrossStrict3814912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3814912.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815168.mids PN4.CrossLeaf.Archive.CrossStrict3815168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815168.numeric) 0 84))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 268 239)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 612 29)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8382
namespace PN4.BankArchive.Chunk8383
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9164579; DFS class starts [3815252, 715259, 51841]; lengths [212, 27, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,2048),(-2560,0),(8192,12288),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398509929023775918404669286454231725855279735891838976
private noncomputable def shape : Shape := (BankGlue.unpackShape 477 0x453017298629882981788298107264889688624858848824888276896887868820768964888786880786888301729862988298178881027648896485884887688648882786887882074886488878688078688853017298296882978817882981027645885838896438580885380883802188884588385887648886458858848827689638488878688207648588964588583884858876896880768868878830129678882978812982980126745885388388453808838853802188883802188887945885388876488488645885884882764858896458853883884858876886488812768964888786882768964888788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815168.mids PN4.CrossLeaf.Archive.CrossStrict3815168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815168.numeric) 84 172) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815424.mids PN4.CrossLeaf.Archive.CrossStrict3815424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815424.numeric) 0 40))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 507 27)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8383
