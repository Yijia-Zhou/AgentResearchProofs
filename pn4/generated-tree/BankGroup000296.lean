import CrossFrames4261888
import CrossFrames4263936
import CrossFrames4265984
import CrossFrames4268032
import CrossFrames4270080
import DomainBlock00404
import DomainBlock00405
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData054
namespace PN4.BankArchive.Chunk9472
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10293155; DFS class starts [4262001, 828663, 55995]; lengths [105, 81, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(5120,10240),(0,4096),(-4096,0),(-4736,0),(-4736,-2368)]
private def inputKey : Nat := 24764442496132673518129793177764285003610664467968888583331610529817675448320
private noncomputable def shape : Shape := (BankGlue.unpackShape 371 0x65394092980929839490929796983450279683887965819858138882796887968588207931698816949868879368868498079134958949589365894984968879496589388502879828802791887941388882798794688845027965819815838958879658198518814388848826798795838979685848802791369498965894938979149695388949658958927961389589134989498794965891589850279688796882798798027941389887941698688188279468887946888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4261888.mids PN4.CrossLeaf.Archive.CrossStrict4261888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4261888.numeric) 113 105)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 1271 81)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9472
namespace PN4.BankArchive.Chunk9473
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10293527; DFS class starts [4262106, 828744, 55995]; lengths [131, 71, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(5120,10240),(0,4096),(-4096,0),(-4736,-2368),(-2368,0)]
private def inputKey : Nat := 28948400185707456725363921454059500355501630009578567219784129988725292679168
private noncomputable def shape : Shape := (BankGlue.unpackShape 403 0x3540269188695817988269869587880269869781882869842016935895896938589691385895890691579382889578388969571881388890217969388697887691948869153883842888583882697818876948869143888488540269581798869581793887882695886958788026918869781882698697884026915379899578389969517930980987388328809892691538995896951780887889026917953893897858488769194588869154388843098098388548843888269178389788697458881584088858488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4261888.mids PN4.CrossLeaf.Archive.CrossStrict4261888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4261888.numeric) 218 38) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4262144.mids PN4.CrossLeaf.Archive.CrossStrict4262144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4262144.numeric) 0 93))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 1352 71)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9473
namespace PN4.BankArchive.Chunk9474
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10293931; DFS class starts [4262237, 828815, 55995]; lengths [589, 35, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(5120,7680),(0,4096),(-4096,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474984826675290874711643384324571023887863688058592313344
private noncomputable def shape : Shape := (BankGlue.unpackShape 1247 0x54206178388788738188318815828858867818873883818806758138881583828088583887153883488428885838488135288284885284882488406888088358288528828488675818858138887538838188315885881580288858288027168886188138887618814888615838858813488584288838488267887838876886188138848842031762882886285882858867887828816758288285848872858488258854884088867588582887285882858488361788872882818861782887887128881280882880317654884984528828088582886528488248840880882548840888540880884038788808876584984582885886528828488258488548840988716542888492809845208807988207988079381498879388528828088654884928845280982098098582881652048884088088240698808840693815898693858906978388688254038880884038281788838288038788854036878865887858188683878807838688788403718812888716588284886828816285882858488628828588378288768088618802888073848831881468884887838488652848824098840980985240988409809824098098409138688909189736518818841588588188651881498498415802888580881088588361582885828810284884882848861502888028488852880288810258488458388588458880528488284882848820713846888384883168868816284882848868488738688368861881880714368865885883868843688688688136458288842858808864528828088588452808820880788858088364588842888645828884528828098588743688681883883461881886884615888108808868188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4262144.mids PN4.CrossLeaf.Archive.CrossStrict4262144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4262144.numeric) 93 163) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4262400.mids PN4.CrossLeaf.Archive.CrossStrict4262400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4262400.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4262656.mids PN4.CrossLeaf.Archive.CrossStrict4262656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4262656.numeric) 0 170)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 1423 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9474
namespace PN4.BankArchive.Chunk9475
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10295179; DFS class starts [4262826, 828850, 55995]; lengths [204, 33, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(7680,10240),(0,4096),(-4096,-2048),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287278825397444457100855067447631276643630407390494407540736
private noncomputable def shape : Shape := (BankGlue.unpackShape 473 0x40261758389583897588583897135848893891358290889358298965718813888713488488388130488804884883488488751384883881340288884029880883428884098815340880884088088342068880685878868820880788840296858781882968588029786882985348848834280982809840929829098261587885878871389389135889389675818851881038880887518813488088488153880348848838853880328848880276188138986158389813588938976188145888488615843888584881543888430880298838845838098588267818871881389389768418886158881458388845888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4262656.mids PN4.CrossLeaf.Archive.CrossStrict4262656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4262656.numeric) 170 86) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4262912.mids PN4.CrossLeaf.Archive.CrossStrict4262912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4262912.numeric) 0 118))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 1458 33)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9475
namespace PN4.BankArchive.Chunk9476
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10295655; DFS class starts [4263030, 828883, 55995]; lengths [36, 22, 0]. -/
def input : Box := [(0,2048),(0,2560),(8192,10240),(7680,10240),(0,2048),(-2048,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474987819784972202247521632056712590980275648569576275968
private noncomputable def shape : Shape := (BankGlue.unpackShape 115 0x1367548829498529088290488488729450880885882954038980884038938908896735849893529829488973458298588932954098840980989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4262912.mids PN4.CrossLeaf.Archive.CrossStrict4262912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4262912.numeric) 118 36)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 1491 22)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9476
namespace PN4.BankArchive.Chunk9477
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10295771; DFS class starts [4263066, 828905, 55995]; lengths [88, 66, 0]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(7680,10240),(0,2048),(-2048,0),(-2368,0),(-2368,-1184)]
private def inputKey : Nat := 26856453261984003241248363578905356679507780698158455662421796529746074419200
private noncomputable def shape : Shape := (BankGlue.unpackShape 307 0x1653409809840929809849309288092984532079588807958681887858802979568868148882978586883207931881294988793868807931498498149589495897934984958929079149569894958979491058986883502882882088079418887885029798298029794158888297848865432880983884932882909845320980982909832098091796889290917968895328829832809829098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4262912.mids PN4.CrossLeaf.Archive.CrossStrict4262912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4262912.numeric) 154 88)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 1513 66)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9477
namespace PN4.BankArchive.Chunk9478
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10296078; DFS class starts [4263154, 828971, 55995]; lengths [672, 255, 24]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(7680,10240),(0,2048),(-2048,0),(-2368,0),(-1184,0)]
private def inputKey : Nat := 28948432107258464193832504705530835233490239218438184796875595898751071305728
private noncomputable def shape : Shape := (BankGlue.unpackShape 1901 0x165320488488406958788688069788804296958781882969788429685882983240693188589693880697838868840695179388788969578188906974588815838488583886878583884029695179329897829892969517888902969745819881548843898584298829678874885818835420658388378878581886838588065788718813828838875188318814888513883883128488812088408882848865878188758388538831881882078683887880768458886581885188143888488786858488420321881768868878688291768488658858488768868588328687886291882978188037165828498248845808858865828828458881652848828408882584885408884038880886582848825885488409887165428884928845280882088079a798528828088654884984528828098582881652088048882408884069a698069788825408884028a8088540a5838807838884a0a78388652848824884098098254884098854098098409189098376580880148888610588858801285882881887651881088801458885881886105828885808801258854884882858812888207438883281881294884887388382948807413688685883868813888431658828588688165828088258850880886588285881368868288386887438688843680886188018883801888540296578188714888132989389751488814329893894389851329893891293405868880889293409889296587818857818871048888102938980298802976588458188865814888514888143298984389829768865885841888429071654329098938949293098945293079a78892930a79a95329088929307988965429389389492938945293098929309189952938929309891652930469a8488929340a69a069a687889295430a6aa9307aa7868894a30a7aa96529340988929430918993098952943091899309892943091a99309178899617504888049880529389293488958298758049880529829488588710452938929389582984588804582985884880152943893892943028a89389529438982943893891529829488582982907416583895389389658858816888416532989293088929530889307848889652982938929538930989165838953892938965885887410688808884106588582986886088058881068880886532488409809840929809832409809840916989091894092916958992909189354209809168788920980918942091388909167838873883809892091890917846888954290916858788929091788942909167588098709809892909178468889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4262912.mids PN4.CrossLeaf.Archive.CrossStrict4262912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4262912.numeric) 242 14) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4263168.mids PN4.CrossLeaf.Archive.CrossStrict4263168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4263168.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4263424.mids PN4.CrossLeaf.Archive.CrossStrict4263424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4263424.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4263680.mids PN4.CrossLeaf.Archive.CrossStrict4263680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4263680.numeric) 0 146))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 1579 255)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 699 24)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9478
namespace PN4.BankArchive.Chunk9479
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10297979; DFS class starts [4263826, 829226, 56019]; lengths [147, 29, 0]. -/
def input : Box := [(2048,4096),(0,2560),(8192,12288),(7680,10240),(0,2048),(-2048,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474987819784972202247521632059188471058846409119508744192
private noncomputable def shape : Shape := (BankGlue.unpackShape 351 0x261375885829893587889137295882905888973584889329058889617534880884903888503288488388034286982884296982983488488754088849088503888032848842988388714053288298328798297908858388035885883884503888032882983880583888103542868788288420388807388683888287885429680882984290617888718818868829780488834588588548842988035284884281882885429884291088829853883488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4263680.mids PN4.CrossLeaf.Archive.CrossStrict4263680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4263680.numeric) 146 110) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4263936.mids PN4.CrossLeaf.Archive.CrossStrict4263936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4263936.numeric) 0 37))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 1834 29)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9479
namespace PN4.BankArchive.Chunk9480
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10298330; DFS class starts [4263973, 829255, 56019]; lengths [171, 41, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(7680,10240),(2048,4096),(-2048,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474987819830644825312399802335026795072426273745053696000
private noncomputable def shape : Shape := (BankGlue.unpackShape 423 0x027143688938946389389688163458298893429588896345888943295889389741653883098098358088580886583883588588165883886881465302888029883028786982880297869488297883502878488288027887841388882878850297846888298029784168888297848865388308808835088088508802988645380983280982909858388435280982098098529098290983588588274168389688188163488934889638943898746158881038880881688814650880388803588582983886058880388846580388803588588868088)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4263936.mids PN4.CrossLeaf.Archive.CrossStrict4263936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4263936.numeric) 37 171)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 1863 41)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9480
namespace PN4.BankArchive.Chunk9481
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10298753; DFS class starts [4264144, 829296, 56019]; lengths [132, 114, 0]. -/
def input : Box := [(0,4096),(2560,5120),(8192,12288),(5120,10240),(0,4096),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659523516049090146335770354276164294601414094635008
private noncomputable def shape : Shape := (BankGlue.unpackShape 491 0x67534290980984092880983492909849092883542098096982098098420916989091695899209809169895409286980928840921695899691589909218916978897345209809688209168890979168498952098098209809798452096880968798209167987989091796589498950928809287948835420968189096189178388920968809687818942091638838788909167583885838873488488328858098920916878890917488648843888954209618917889096158891758858098920916889096189178894209165788783897389358899091675849850980987458098588095848892091786848890917468886488409889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4263936.mids PN4.CrossLeaf.Archive.CrossStrict4263936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4263936.numeric) 208 48) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4264192.mids PN4.CrossLeaf.Archive.CrossStrict4264192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4264192.numeric) 0 84))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 1904 114)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9481
namespace PN4.BankArchive.Chunk9482
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10299245; DFS class starts [4264276, 829410, 56019]; lengths [187, 139, 0]. -/
def input : Box := [(0,4096),(0,5120),(12288,16384),(5120,10240),(0,4096),(-4096,0),(-4736,0),(-4736,-2368)]
private def inputKey : Nat := 24764442496132673518129793177764285003610664467973840419047336352771974643712
private noncomputable def shape : Shape := (BankGlue.unpackShape 651 0x615340926986980928840926986980928834909279488794698849092796987969835409286980928849092798796985409288092884909279879814530279658198518841388887956848861984188827968584887965885848802796581985188413888188796581985188413893891882796588584188879658858438983027949156938895688979491569895688927949658938879490589688027949156938895688979491569389956838992794965891058985897949658901888350279468887945888279879802794158388588188794158388588188279468887940888502794688879468882794887948802794158698588188794158389389188279468887943898345092796887968189092791496889791496889509288092794887948845092796818979681890927914968897914938995209809809279418987941898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4264192.mids PN4.CrossLeaf.Archive.CrossStrict4264192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4264192.numeric) 84 172) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4264448.mids PN4.CrossLeaf.Archive.CrossStrict4264448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4264448.numeric) 0 15))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00404.records PN4.Certificate.Domain.DomainBlock00404.all_ok 2018 30) (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 0 109))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9482
namespace PN4.BankArchive.Chunk9483
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10299897; DFS class starts [4264463, 829549, 56019]; lengths [238, 143, 0]. -/
def input : Box := [(0,4096),(0,5120),(12288,16384),(5120,10240),(0,4096),(-4096,0),(-4736,-2368),(-2368,0)]
private def inputKey : Nat := 28948400185707456725363921454059500355501630009583519055499855811679591874560
private noncomputable def shape : Shape := (BankGlue.unpackShape 761 0x15340269578871981886957887198138882695878188695878388026978581886975885818826978588697858840269578871981388869578871981389826958781886958783890269785818869758858188269785886978588340269571949813098098384989695179309809873883889269571881088088969573808810883889027691945888691543888430980983885488438887694519819858869154388843809909854884388827694588869458188188769458886904581888488402695719498130980949834984989695719389130989328999269571088810388808896957308890138983899027694519819819869154388843098098388548843098098388769519841938919869154389843098938954389843098938927694581888691584088858488769458389869105848883588935409269189695880926886878840926915788996915788990926917889691784889540926918969588092688688409269157889969157889909269178488969718913899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4264448.mids PN4.CrossLeaf.Archive.CrossStrict4264448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4264448.numeric) 15 238)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 109 143)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9483
namespace PN4.BankArchive.Chunk9484
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10300662; DFS class starts [4264701, 829692, 56019]; lengths [195, 13, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,7680),(0,2048),(-4096,-2048),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287278825397398785174675184248660418133077286483068763258880
private noncomputable def shape : Shape := (BankGlue.unpackShape 415 0x0267518814388848851388813488408808838488751438884881340888402888843828838815348840880883402882880288840268788685882688688027887882885348848834288288420980982809865718813888713848838813088028983828975148848814380883884382893885134884289088382891340288808842068588890289289342888240988926758188518810388808875488438188388510388803888130488804888308804888675838088538801883887538804188848850138838838801384883848813888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4264448.mids PN4.CrossLeaf.Archive.CrossStrict4264448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4264448.numeric) 253 3) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4264704.mids PN4.CrossLeaf.Archive.CrossStrict4264704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4264704.numeric) 0 192))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 252 13)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9484
namespace PN4.BankArchive.Chunk9485
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10301078; DFS class starts [4264896, 829705, 56019]; lengths [741, 184, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(5120,7680),(0,2048),(-2048,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474987819784972202234229149282195111528109346057978134528
private noncomputable def shape : Shape := (BankGlue.unpackShape 1849 0x2716534098840980983490984909288345028828802793887938828850880288845027958388795868827887880279314988491887931498849188279384987938498502888027948879488288653488409883492884909834528820980985828845209809809279189791895098092881365402882880288840238698693882880283882884502386883868788238838802378871881688837887188168882387883878850278878828802387887838188287886540269588695882880269869828840269315898578188969358957889269378858969378858902769488693818876948869384588827868878688450265788387818873858188358188518814888658783818875838188358188581488827683886588385808875868868385880237165884886881658858488685887165849845288280885886584984588816528842808828854280882884208808828088658284885428884288288371658848868816588584886858871658498458088588658498458881654884088088540388808840382883880388865848854884098098237068880681888706588418886880615888148858868188370188806818887046818818848806158881488488681885027458886588384588874588865883845888278688786880274381688838834168888416588588688168887438168883883416888841658858868816888274388838401888874884380188886354288288420980982809854092880984092169891890928835420980982098098420980982098098542091688909168890928788409213788786889138786889092178897818971654309809838098349098490984350288802798828850279588928902793188491889279049889350880288850289802798928965438289388349849098345288098580984520989209798950980981653042888288042698928924889304269388828842882880426953878899269783858892469589687889354023868868828802788828840237887188168883892387883890278388788288542065878388758381885388381289865887858388902758868583889278688942037168488688165885848868588716584984582895886588458881652892488952488924088896582895289248893701888068887065881884880618815888688902743818883418884168289688188927488403888896532488824098893420988098240918909893542098098098420980980928854209168899209894209138788990921899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4264704.mids PN4.CrossLeaf.Archive.CrossStrict4264704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4264704.numeric) 192 64) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4264960.mids PN4.CrossLeaf.Archive.CrossStrict4264960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4264960.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4265216.mids PN4.CrossLeaf.Archive.CrossStrict4265216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4265216.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4265472.mids PN4.CrossLeaf.Archive.CrossStrict4265472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4265472.numeric) 0 165))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 265 184)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9485
namespace PN4.BankArchive.Chunk9486
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10302927; DFS class starts [4265637, 829889, 56019]; lengths [176, 12, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(5120,7680),(0,2048),(-2048,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474987819784972202234229149282195111528109346058112354304
private noncomputable def shape : Shape := (BankGlue.unpackShape 375 0x276541088388188493088018884301588588188015828858288188301888015888861305488488588054884288288584883058488850488804288883014582885884588588148848801452788820387888078885288288452882885828814588845888706514884884918841358858289358858813858838846589158838865881886015382893488428985384883488488153884388858488013458288588452892078889528928934588588452892895881438588388438588388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4265472.mids PN4.CrossLeaf.Archive.CrossStrict4265472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4265472.numeric) 165 91) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4265728.mids PN4.CrossLeaf.Archive.CrossStrict4265728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4265728.numeric) 0 85))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 449 12)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9486
namespace PN4.BankArchive.Chunk9487
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10303302; DFS class starts [4265813, 829901, 56019]; lengths [285, 17, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,7680),(2048,4096),(-4096,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474984826675291571609930838411496032594064955333809291264
private noncomputable def shape : Shape := (BankGlue.unpackShape 603 0x502761881458884886158438885848814538830880885838845838858876584884581881886518814388848814538838088583884583885882768488658488410588858818874688865840888405818880880274165388380983588580886583883858816588388688143650880288805288288588650288802788788288502788788288027843888784388828863588580883058880588846358288509809835288098509809288638588358858874165838830885808865838838588165880885884165380883088028928930582885880528927848895289289653883809835809850980981653883808830880588865838838098274618801888018884301688688688610588808801588880138868838874016886886880884016588385886588388618818801688688188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4265728.mids PN4.CrossLeaf.Archive.CrossStrict4265728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4265728.numeric) 85 171) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4265984.mids PN4.CrossLeaf.Archive.CrossStrict4265984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4265984.numeric) 0 114))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 461 17)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9487
namespace PN4.BankArchive.Chunk9488
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10303906; DFS class starts [4266098, 829918, 56019]; lengths [305, 67, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(7680,10240),(0,4096),(-4096,-2048),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287278825397444457100855067447636228479345412637508327456768
private noncomputable def shape : Shape := (BankGlue.unpackShape 743 0x40265718813888714388848813048848804884883488488751438884881430792888079288288308808843098098388513408808840688808834884098814302685878188685878188268587886858806285882587818858781882685878868587883027868878688288027868878685882788788430928809682883092880928865718813893897134889389130289289932899751348893891432088993088943289938951324889932488991324068587886880788899342098920989926758108885188103888088751088810438888408885103888038881034288842888388034884883886758308895389013893893897530889031889389503188938901324889934889318890276581884158881886518814388848815438884307888078288838845830980985887658418884581389818865188143898438981543898430289893895438984328993892765884588865814888145808858845808887658845838986581088810458389848843898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4265984.mids PN4.CrossLeaf.Archive.CrossStrict4265984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4265984.numeric) 114 142) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4266240.mids PN4.CrossLeaf.Archive.CrossStrict4266240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4266240.numeric) 0 163))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 478 67)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9488
namespace PN4.BankArchive.Chunk9489
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10304653; DFS class starts [4266403, 829985, 56019]; lengths [137, 73, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(7680,10240),(0,2048),(-2048,0),(-2368,0),(-2368,-1184)]
private def inputKey : Nat := 26856453261984003241248363578905356679507780698160931580279299153253034377216
private noncomputable def shape : Shape := (BankGlue.unpackShape 419 0x65143092880928830980984309809838814930978288097828849309809788145307925688619841888586841888278586887858688079256886198418885688648841798882785868878586848830279491569895688979495681889279490589879490589807924956198179889495619817909889279490589589794905688958953079288788079284887828830792415888841588887824888079241588884158858887824884088845309278880927887883092791498979149890927914989791498953098098309782880978288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4266240.mids PN4.CrossLeaf.Archive.CrossStrict4266240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4266240.numeric) 163 93) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4266496.mids PN4.CrossLeaf.Archive.CrossStrict4266496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4266496.numeric) 0 44))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 545 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9489
namespace PN4.BankArchive.Chunk9490
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10305073; DFS class starts [4266540, 830058, 56019]; lengths [185, 83, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(7680,10240),(0,2048),(-2048,0),(-2368,-1184),(-1184,0)]
private def inputKey : Nat := 28948432106771394844865427717052964355453263468965770898505558882706842992640
private noncomputable def shape : Shape := (BankGlue.unpackShape 535 0x1534069258781885878188682588588026978869788268884069258781885878188682588587880692785887858868288430269571938813098098386989695719813869098388926957088188969578018889069257194981690949869098957194981096938969389926957088018889695701888018889302697458198851488841380983881886974581988541888413809838818826785887488458018888678878458088802697458198851488841093880981098869745819885410988841093893891098826785887488584018888678588745888508804188885430928809682883092880968843092169589969158990921695899691589930921688916889092168891687889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4266496.mids PN4.CrossLeaf.Archive.CrossStrict4266496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4266496.numeric) 44 185)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 618 83)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9490
namespace PN4.BankArchive.Chunk9491
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10305610; DFS class starts [4266725, 830141, 56019]; lengths [440, 65, 13]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,10240),(0,2048),(-2048,-1024),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471625822879688745442728129982086580077592169985175884954353664
private noncomputable def shape : Shape := (BankGlue.unpackShape 1035 0x430265781887138838813488048883848875138881340888402888834884098851348840888384881342088088028884025868858a2858688028788288342888409288098657818871488813488048883868875148881438079883884380988513488408883848813405828880884056882aa25888058782887828834098840958809826578870880188875803818885018880138488388188658780188875804188885018880138488388188026578188714098848810469388693884688846809809875148881403795828879588388079388843098098388514038838803888409838814032aa568288a325868858a568868a0325878858a578878a3285885878288409328828830928809865781887140988488103488934889348897514389848814037958893890389389430989389514038938903898438938914032a993258a9903258a99328994309289930989265788708801888758014888850188801438838843888188657887018880138988750880148848818850188801438938943893891389830275846818886584188854188841380883881887584681888658418885418884138088388188274688865884580188887488658845808880725688468188856884681888265841088885418884103788838838818865841389885413898841038938938913898276886584885840188887584688865848854884018888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4266496.mids PN4.CrossLeaf.Archive.CrossStrict4266496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4266496.numeric) 229 27) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4266752.mids PN4.CrossLeaf.Archive.CrossStrict4266752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4266752.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4267008.mids PN4.CrossLeaf.Archive.CrossStrict4267008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4267008.numeric) 0 157)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 701 65)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 723 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9491
namespace PN4.BankArchive.Chunk9492
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10306647; DFS class starts [4267165, 830206, 56032]; lengths [424, 150, 85]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,8960),(0,1024),(-1024,0),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471625920960899915700278819563038815108926519685649896103231488
private noncomputable def shape : Shape := (BankGlue.unpackShape 1317 0x02716534098840980983490984909288345028798288027938879a28798508802888450279aa278878a0a279aa5079288788079a7828865348840988349849098345280982098098582884520980982097918909791a95780980978816354208808802888420386988069a69388023883869a288540269aa2868a0269869a28840a269aa0269aa268783886788a3540238aa23883858a027887838a28840a238aa0238aa238838788540a2aa02aa27858a7488aa6534288288409288098342098098280984092189169a9092818935420980982809842098091388920980985420915889091a92098091788942091a9a092178891a971654309809838098493098097884350792887880792aa792885079a782a80a79a35088079288850792888079a782886543809838849380984350980979850978288092791a979189358098509809788615340692888069884069a682880692a868288340269a69a26938869802693886978828840a2aa02aa26789a6878a534098840968809834091890984092169a9691890921898135402a38a23858a385880278388783887828840a2a38a02a7388a27838878854a0a278a7858aa3540928809840921388918909288540921a9158a90921891894092a1a90921a9178892765013883881880314988149849838498034158858818841582885828815888348841888601538488348842869828853883488428885188318818803145288288588548848815420880588828842038a80a8280788854288842818828831488814588858870651488849188413588582883858288138588388658498413888388065138488388134884269882883488428881345828858845205888820a80a852882088834588588452882188858288651881388388134884588838488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4267008.mids PN4.CrossLeaf.Archive.CrossStrict4267008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4267008.numeric) 157 99) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4267264.mids PN4.CrossLeaf.Archive.CrossStrict4267264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4267264.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4267520.mids PN4.CrossLeaf.Archive.CrossStrict4267520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4267520.numeric) 0 69)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 766 150)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 736 85)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9492
namespace PN4.BankArchive.Chunk9493
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10307964; DFS class starts [4267589, 830356, 56117]; lengths [271, 176, 100]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(8960,10240),(0,1024),(-1024,0),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471625920960899915700278826209280206081524142556804933761384448
private noncomputable def shape : Shape := (BankGlue.unpackShape 1093 0x027651409368288688093884093883881490937828878288490938814503aa37288a7288a0a3aa50793aa78328828803aa378a78a45093287887828809321a979a179a953780980980937828878189615403aa368a68a0369a69a368288685828840a3aa03aa326788aa26788aa540936828868288093288688409321a91a921a9a093216889168a9216889168a9154a0a32aa72aaaa5409321a9a21a9a0932178891a92178891a94093aa09321a9a1a976514093688909389430989389149093782899493098914503a937289a9a50379a9378289903a9378a945309782899093279a99530989309782899651043a9369a94368a936828994309682899309688914a03a932a994093269a9909321688999154a0a32a99a540932a99309278189994093a90932a992706514884881493884981453782887883279879a792088a57883884538832887918858388651881498814588845888061543883884326908869a269869a32868828088543888432882883288815432058a80a820a80a832878878288432aa2aa32078880a820a80a8543288288328884321881a8128a28832881288861584388858488154388843883885488438887065143898488149389498145328993279a99538938945389328995838965188149849814583895884588806513488934889143269a9932899432899389154320a89932899432a99320a8995432899328994321a89932899651389814389838915438984389389458389588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4267520.mids PN4.CrossLeaf.Archive.CrossStrict4267520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4267520.numeric) 69 187) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4267776.mids PN4.CrossLeaf.Archive.CrossStrict4267776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4267776.numeric) 0 84))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 916 176)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 821 100)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9493
namespace PN4.BankArchive.Chunk9494
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10309057; DFS class starts [4267860, 830532, 56217]; lengths [386, 61, 20]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,10240),(1024,2048),(-1024,0),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471625920960899938536590358648263931952667890994617510277431296
private noncomputable def shape : Shape := (BankGlue.unpackShape 933 0x30274136858865885808836886858813883884136580288850288802888650880278878488288502878828802784a878a28788365828858288658098509809288136588588658088580883688658858874156838836886808856883868815888416538088308807828878288350880782888507828878807428882a4a878288653883809835809850980978816583883088580886588385882740368868838884036188188615888158883688688031881888740168888840615885881385883886818801388880724165809857808878038886587809858780981586885884156389780886098780389865838957883891586885882416503782887883880327846988784a874288824a84a83782887828850372882488a782488a37828878428880374a8a74a8a374882488a74884a8650980932888509378880937828878189165088038885078880783887886580985098098416503788938903728924a8993278899503782a9937828990374a8a93278a99653098930928995309893092899165088038938950389803893896583895389389274016886881880884016583885388388658858388168868801688688188740168868818801888401658389538938965838958389168868801688688188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4267776.mids PN4.CrossLeaf.Archive.CrossStrict4267776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4267776.numeric) 84 172) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4268032.mids PN4.CrossLeaf.Archive.CrossStrict4268032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4268032.numeric) 0 214))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 1092 61)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 921 20)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9494
namespace PN4.BankArchive.Chunk9495
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10309990; DFS class starts [4268246, 830593, 56237]; lengths [66, 41, 0]. -/
def input : Box := [(0,2048),(1280,2560),(12288,14336),(7680,10240),(0,2048),(-2048,0),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471625920959403360859615064916296317697379921944773172452671488
private noncomputable def shape : Shape := (BankGlue.unpackShape 213 0x543092168785889168785889092168785889165887588580989309278189781890927816889781688943092167580985809870980938891765809809860980989091276580980986098095887096880968488930921784688891784098890921748840988917488409889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4268032.mids PN4.CrossLeaf.Archive.CrossStrict4268032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4268032.numeric) 214 42) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4268288.mids PN4.CrossLeaf.Archive.CrossStrict4268288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4268288.numeric) 0 24))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 1153 41)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9495
namespace PN4.BankArchive.Chunk9496
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10310203; DFS class starts [4268312, 830634, 56237]; lengths [225, 187, 0]. -/
def input : Box := [(0,2048),(0,2560),(14336,16384),(7680,10240),(0,2048),(-2048,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474987819784972202247521632064140344552783519090456150016
private noncomputable def shape : Shape := (BankGlue.unpackShape 823 0x7651340928909893428928991493092899493092899145302795868488927858899302794956818899279049589498995302892899302794588892899453209899320979149899935209890928996153024695878869788924688899320469571981238998969745888518841289884695788967987805888995324098098993240969158990968899153240657887188123899289571881238992897142389984289812348899238996587808875804888508801289880758468886584188854884138988786804888994203765142389938942898149328994923899145320889932079889953893289945238993209899538938961523088993204698848899523899324098899132540588808840389389078889932540988409809899937065188498415828958815888658841888065128981238992389912358899324889965818814588848899023741658858389658858818841653893289932588996583893289916583893896588389993274018888406581881289868801888995342091687889920978189994230917098096889993092178488999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4268288.mids PN4.CrossLeaf.Archive.CrossStrict4268288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4268288.numeric) 24 225)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 1194 187)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9496
namespace PN4.BankArchive.Chunk9497
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10311026; DFS class starts [4268537, 830821, 56237]; lengths [281, 63, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(7680,10240),(0,2048),(-2048,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474987819784972202247521632064140306773851656133428660224
private noncomputable def shape : Shape := (BankGlue.unpackShape 687 0x276510438884884088810493884984903888104537882883279088798279049887904988538838288453883885884053828832882879835885880538838838861053488428884326905898690882690589869058983268882688688538834884880534884883428828842882885388384880154326807888068788826807888068788832788827887884320768488658838878807468886588188788207658818861881887880765884886581881588878832780488878088278048887804688884532882188188321068888107888821068888107888835288288528821881881453883288288358858834588588458858876051389389149389493895389349890415328993289935828991358893588943158889138938960513248899348891342698928993428928995318891348893488901345206888920748868889528927889934528921889528928991345828958893458889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4268288.mids PN4.CrossLeaf.Archive.CrossStrict4268288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4268288.numeric) 249 7) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4268544.mids PN4.CrossLeaf.Archive.CrossStrict4268544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4268544.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4268800.mids PN4.CrossLeaf.Archive.CrossStrict4268800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4268800.numeric) 0 18)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 1381 63)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9497
namespace PN4.BankArchive.Chunk9498
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10311713; DFS class starts [4268818, 830884, 56237]; lengths [272, 69, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(7680,10240),(2048,4096),(-2048,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474987819830644825312399802339978630787431520758973612032
private noncomputable def shape : Shape := (BankGlue.unpackShape 681 0x027416538830980985380883088088658388538838098165885886881465302888078288830278694887869488278880728826948869458882788786885307288246888468887828807288246888468887828830728824138688388841688887824884880728488241688688841658858868887288240888401888865388038788388530880880378878838846530980983092880928853097880978830978288097828865388380985388309809874165389309893580889653893893588916588389368894165302898930278698928993052784889278418889528927889965309893092899350928909289916538930889305885889635889358098927461588588105888088168868846105838858805838838810358858288388035885883881065883886886088038887401658838936889389018880416538938932899638932899163893896838946138981389816888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4268800.mids PN4.CrossLeaf.Archive.CrossStrict4268800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4268800.numeric) 18 238) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4269056.mids PN4.CrossLeaf.Archive.CrossStrict4269056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4269056.numeric) 0 34))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 1444 69)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9498
namespace PN4.BankArchive.Chunk9499
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10312394; DFS class starts [4269090, 830953, 56237]; lengths [121, 73, 0]. -/
def input : Box := [(0,4096),(2560,5120),(12288,16384),(5120,10240),(0,4096),(-4096,0),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287474984826675290874724935664287372018332627592610811232256
private noncomputable def shape : Shape := (BankGlue.unpackShape 387 0x354092617889175885838896178588917584885809890927688681897688618914889409216758498538838098743858838830980989176538849840980986509809809488909274168898146588388688974109898146809809894509261785889175848858388967581891583899715838991538930989909216754884985098093887430980983880934884889176358498934098896309890934889950927688618914889768861891488909217468884638809868897143898914368893899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4269056.mids PN4.CrossLeaf.Archive.CrossStrict4269056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4269056.numeric) 34 121)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 1513 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9499
namespace PN4.BankArchive.Chunk9500
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10312782; DFS class starts [4269211, 831026, 56237]; lengths [398, 52, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,12288),(5120,10240),(0,4096),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659523516049090146335770354276164294590419246796800
private noncomputable def shape : Shape := (BankGlue.unpackShape 899 0x61735402988288490298298540288288288490288288354208806988028828842069188806958969802698697882885402869828802882884026915898691589589269869802691886978188286883754288088490298288542808828088420880691888208806988754088288490288288540288802888402698691882880281882887314502879828802793887949827987985208808802882884520880688820688688067987983885208808802882881450268879688288027961884987964984982798796885208808802798798288450286882880216888179688688268838852088088028828813452068788806788781886880236886188788736886588488613883883088018882688078880526887868827838874884388852882884052618817888678188758810888261783895881738938978389617058880588807858880714884881388388178878852688688268861880188805268788768868188274688816886887468881468886885268868826887883452068880681886880268188165880788868826881885208806888021881488828845026886818828802168788688163880788868388268818805268868821688817868885288288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4269056.mids PN4.CrossLeaf.Archive.CrossStrict4269056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4269056.numeric) 155 101) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4269312.mids PN4.CrossLeaf.Archive.CrossStrict4269312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4269312.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4269568.mids PN4.CrossLeaf.Archive.CrossStrict4269568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4269568.numeric) 0 41)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 1586 52)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9500
namespace PN4.BankArchive.Chunk9501
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10313681; DFS class starts [4269609, 831078, 56237]; lengths [526, 82, 0]. -/
def input : Box := [(4096,8192),(0,5120),(12288,16384),(5120,10240),(0,4096),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659523516049090146335775306111879299837433166712832
private noncomputable def shape : Shape := (BankGlue.unpackShape 1215 0x367154028828802888490288288450288288950880288288150426986958826886884288288402697589589697058980589826938869388027869878698288540286882880288288402691589869138882698698026886848828874105279688796882794987949852882798798502688786882388802794987934984982388388105288288258858850288288028828810452678588708805888678588708805888270468388688488061388834881886848870468388688468880653884884188863884885278688780688827488403888874880468888452687887868820788870880488825885884052618817888678873881882167880788868388170488806888368808852688388238838805278688786882417888847818882588588671540288288088490288288450288895288028881504269588698268884288288042697589058986970589805898269780188869780884269388698288450288288026913888693188928850288802681886882887145027968879688288027964984987904983892798798052882798825885884502687887882880237918879188379498923888520880880248882881045267858088705888058188867858870389803898207653881884158881886158388388134885883848876388488618818807635889438986358893148889738963893895276886801888786808827406888804168868818848874088804688884526883892076886883880783898257887885884052618817888638978389216308808807838886838813078688893088952388389213888389052786887868821784884887488148882588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4269568.mids PN4.CrossLeaf.Archive.CrossStrict4269568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4269568.numeric) 41 215) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4269824.mids PN4.CrossLeaf.Archive.CrossStrict4269824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4269824.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4270080.mids PN4.CrossLeaf.Archive.CrossStrict4270080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4270080.numeric) 0 55)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 1638 82)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9501
namespace PN4.BankArchive.Chunk9502
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10314897; DFS class starts [4270135, 831160, 56237]; lengths [391, 15, 0]. -/
def input : Box := [(0,8192),(0,5120),(8192,16384),(5120,10240),(4096,8192),(-8192,-4096),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610190716814842487240101812875083428727446950114791235010560
private noncomputable def shape : Shape := (BankGlue.unpackShape 811 0x2017634588288458288288342588588288425885882886345088028880588588542882884028880883452088088028788288052882882588588452088088027868878688278878825088088508808867348848834580985884580985887345882884288288345288098528809845288092885288288617342888428883452880882884258858828873488488345888458887134288288425888288342888428828813420588588058882088088420588588058858820588808834258858828842588058882088088071365488409884528808858088645885884528828828836458884582885886488458288861354088088402882880288854288288402882880883548840980985488409881345028828802786887868827887880528828852882884520880880278688786882788788520880880288288345280980928850980984528809288528809876314588848814884883142888458881428884288861345088088088458088088345808808845888134052882882880288842058880588802882883405828828805888405828828802888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4270080.mids PN4.CrossLeaf.Archive.CrossStrict4270080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4270080.numeric) 55 201) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4270336.mids PN4.CrossLeaf.Archive.CrossStrict4270336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4270336.numeric) 0 190))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 1720 15)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9502
namespace PN4.BankArchive.Chunk9503
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10315708; DFS class starts [4270526, 831175, 56237]; lengths [790, 102, 0]. -/
def input : Box := [(0,8192),(0,5120),(8192,16384),(5120,10240),(4096,8192),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659614861295219902676326982684348595840769933197312
private noncomputable def shape : Shape := (BankGlue.unpackShape 1783 0x0271634509809809845098092885098098345028880288288058858845028828802882880588288634580985884580985883450980985809845288098580981634502878828802781887198169882878698052882878858288450287882880278169887198169488698278698786985028828802788788288345027818878168882788786880278138868871881438688846888278388784188805287882788781885288288450278168887816848868827868878681880271881468389846888741888146588388688468388827814888784168888052788788278188781885288288635409809840928809845098092885098098435209809820980978850928788092189781893509809288509809288713465098092885028880287982886095880588588465098092885028828802882886580980588588346509809850980928865809858098465098098509809288658858098163450278698786982878802719816948869874698869148848827869878469880528827818878188528828845027869878698278878802719869145888488769488691458884882786948878694188850288288027818878188288340527188168488688748816848868827418881463883886884688874188841658808868810888527848878468882784018888784088805278878188278188781885288288450271881684588868874886188145888488278684887868488027418884165838838088658838816888741888416389389368891389827488410886881887840188880527818878827818878418885288288634509288092788781895098092884509288092788788509809288345092788788092784887848850980928845092788788092781897814889509288092882761345808808845288088288345808884580888143258808820880883288288435288288258858832882881643508802888502888028828830588805882883405288288258880288288405278878827887882588588025885882886345088028885884508802888058884305288288588052882885288288305888028828873461580885808810588850880881608808865888146580880588288608808846580880588288688163405288288588058884052882788858288058884305288288288052788827888258883028880258882883460582885880528828828860588805888640582885880588840528828828805888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4270336.mids PN4.CrossLeaf.Archive.CrossStrict4270336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4270336.numeric) 190 66) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4270592.mids PN4.CrossLeaf.Archive.CrossStrict4270592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4270592.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4270848.mids PN4.CrossLeaf.Archive.CrossStrict4270848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4270848.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4271104.mids PN4.CrossLeaf.Archive.CrossStrict4271104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4271104.numeric) 0 212))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00405.records PN4.Certificate.Domain.DomainBlock00405.all_ok 1735 102)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9503
