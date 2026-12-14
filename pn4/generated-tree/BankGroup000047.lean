import CrossFrames0655360
import CrossFrames0657408
import CrossFrames0659456
import CrossFrames0661504
import CrossFrames0663552
import CrossFrames0665600
import CrossFrames0667648
import DomainBlock00071
import DomainBlock00072
import DomainBlock00073
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData007
namespace PN4.BankArchive.Chunk1504
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1623102; DFS class starts [657151, 147100, 7305]; lengths [206, 124, 11]. -/
def input : Box := [(10240,12288),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(1184,2368),(0,1184)]
private def inputKey : Nat := 31040410953507086139243026945761801626082976759422226730964694252871619733504
private noncomputable def shape : Shape := (BankGlue.unpackShape 681 0x3920546712903994882939812908829879967291390883981293992987189864712905648898588293981290992987129503988398293981290882939847188871888546712908881887886729188298788467108881887886710888188788056471643a0a920a398a49293993248689648a8428829699143699098620889924839848699716203aa399a2399399326996099920986094899162038983799089288328608992868847169991997163999918864715643a0980a389964398089953628488948088362889609991569963889562849896498971560a238838830988603883888352608896098962889560298886088815603882888608883562889856888479971891885467103289284883880284882881038880288879867102388634988928802838828810289802888719896471053883983880528888103988088710528888052888810588808847198971888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0656896.mids PN4.CrossLeaf.Archive.CrossStrict0656896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0656896.numeric) 255 1) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0657152.mids PN4.CrossLeaf.Archive.CrossStrict0657152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0657152.numeric) 0 205))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 1692 124)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 137 11)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1504
namespace PN4.BankArchive.Chunk1505
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1623783; DFS class starts [657357, 147224, 7316]; lengths [212, 80, 9]. -/
def input : Box := [(10240,12288),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(0,2368),(1184,2368)]
private def inputKey : Nat := 33132389798781539659738713374557255798490758201824919200229647376459753351168
private noncomputable def shape : Shape := (BankGlue.unpackShape 601 0x63920745129067488887882906888129607488880882968851296075999809829608881629078982982960888451881895198189745290880188852908802988485880745167320a8a40880a8483987439899627048888740880989278974989617340880a840880a848088720488840880598848817348598480884887482988516720399388a9720399803888298620738898730a8089927388873888617025a85a398285399802888720388803598588388280891750288808808873288088845716999967188885179969961888745012788368882868828188061388288138881688850128678992868828188061288818818845088088590983920754618896199946996188849588745885884980754619996188864188188498459858875461889689468968949599)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0657152.mids PN4.CrossLeaf.Archive.CrossStrict0657152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0657152.numeric) 205 51) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0657408.mids PN4.CrossLeaf.Archive.CrossStrict0657408.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0657408.numeric) 0 161))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 1816 80)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 148 9)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1505
namespace PN4.BankArchive.Chunk1506
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1624384; DFS class starts [657569, 147304, 7325]; lengths [652, 63, 44]. -/
def input : Box := [(10240,12288),(1280,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488811392767248040615445922912192190043252966057984
private noncomputable def shape : Shape := (BankGlue.unpackShape 1517 0x73962014572963904888390882963988729639048883908829608885297396018888396882976390188839088639839845729398872968885297398829739881457290888729088852970888729068882984588529880154762310a488088041881a848831a0488488041a8a41a8a2314808880481888314088a48840188801a8188623018880488834108881a8408807a8823808834818848088723601a8148881048888601a59815988014888836a10aa0886a0a1a8263015988801788883188088630a1a80a1a8310888071888847623015a8815888045881a8488351a08801a81880451a885aa45885a83201588885148a810888204858880548a4885488862031884883883054888588048588488328548882088048887632015a881588850aa01a814888201a588158880a5a148883250888510a880882051888850a1880188863201888051a885882015888805a188588320885088820880588854736281882882688610488881882388368860888732688618882688610488881883286882861888476328188280148888382808863828088388736281088828862801588882810888362888628088854170263888631488848838828688206888063888872806888280881702368868863148881488838828688023886388828872803888280884170623883588588283886288806284882882887062888806888170623883588588328828828688062838828388286887038288803888204156729888672988858851672988981673988868954168881688841688816888054617328828488388738881789861732882860989388738881799946173588285883887388817898617358852888388387881799854167028888868816702888886788846170888818861703888881886392074158858815298298588458858874588588488074512688673889828816287388928868851623883882883881632882883886884519819951881887451288810888510288881068888458859839207418858848874888075468968946896894858857488874888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0657408.mids PN4.CrossLeaf.Archive.CrossStrict0657408.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0657408.numeric) 161 95) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0657664.mids PN4.CrossLeaf.Archive.CrossStrict0657664.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0657664.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0657920.mids PN4.CrossLeaf.Archive.CrossStrict0657920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0657920.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0658176.mids PN4.CrossLeaf.Archive.CrossStrict0658176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0658176.numeric) 0 45))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 1896 63)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 157 44)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1506
namespace PN4.BankArchive.Chunk1507
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1625902; DFS class starts [658221, 147367, 7369]; lengths [497, 49, 1]. -/
def input : Box := [(8192,12288),(0,2560),(6144,8192),(-7680,-5120),(-8192,-6144),(-14336,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577358911151907171742207345791861566629433036119212056576
private noncomputable def shape : Shape := (BankGlue.unpackShape 1093 0x067154392048678884876888048678884867888390267154839848848395881485398848588751483983981881588867451888513088088388188458851388388188475888573188188188788276145398852939884852939885148398488488614852988485884818867451888513a088388188458851388887548188488485883942088088206578888567888806548788885678888394520188188018848188028828852106739883987648398868803987880167388838863888167485388848875888678882018818806886188814395708288808839572061888618880648886488820880880728882883945288852708887018818882088088713954628088288602758885487888275888578880288288486288839546088862081880818808848608881394588567088888394588528887614539027486888487688827884878839028828853902761458850298884852988148508884886148508884881488876451388885130880880388818854813888864518885138808884851888276108881881688876450888501888848508886480588848839025768888567888827885688839450284818828808850217688881764853888868876888218817688880218818828815439028828839026788967888268867888439839088394508885026886188828808861439502888088503927688876481888839287688839028828839405888502878828808814539088853902882883908839458850888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0658176.mids PN4.CrossLeaf.Archive.CrossStrict0658176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0658176.numeric) 45 211) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0658432.mids PN4.CrossLeaf.Archive.CrossStrict0658432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0658432.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0658688.mids PN4.CrossLeaf.Archive.CrossStrict0658688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0658688.numeric) 0 30)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 1959 49)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 201 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1507
namespace PN4.BankArchive.Chunk1508
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1626997; DFS class starts [658718, 147416, 7370]; lengths [767, 126, 58]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-14336,-12288),(0,1184),(0,2368)]
private def inputKey : Nat := 33132357877717616404610281922719708916770109766592810074415473261193434521600
private noncomputable def shape : Shape := (BankGlue.unpackShape 1901 0x1739520461753929408808a39482985392948088394887395294088088298395294888157394829839488739883975290888588615739290488a392904884887392908839298397529048848829852908881573929608883929839788395729088298788467152939a39294885293940880883929815294390883908829483985293948839871539294883985392948839815293988539298861752939a3929488529390a7883929873952940880882983952974888817539296a8398529398398397529488852988046571304288288a40288aa3048841881a840828806882aa13408808a40880288a348088480878871308488480883088488134884883885317086a848870888710488488084881488488317888718886531704a288a04884aa704884aa0488248848871a04288288a10488a048824887a8317084880887088871084880848810880885317086a80887088088710688a086488810880883178887188846571a341a288a420885a8a143a7a83aa3478827887884788728887143883a5a83488485881483883848857134aa4688a3486288848628881483883488488713883881886517a3aa732aaa3247881887a8270aa87a0881734a85a8354888508887348845288858832882885713aa3628a862488a488136488867a8836288862888173888378878824065178839885188865713988188788578880651398398188518886517398878818851888406573881888538885671881887886880653188788853888561788788188688395274061539883981588861529788852988158880613958839813988615293988398158884068868806886884706153888538885188861548738888573888851888068868870615308888358858853888615372888728888538788851888061888618882407688876888076888768884076888768880768887688839752104639752988839788396752988298788467392958839298739588398639729588298397588804396883968846397888396880416375088858875084818885488835788857888368867888163570818808878857018828188082887883578885708888368867588878841675314828884288281883885348848288388753848885388863788758883878816357218814888288788752148881488828852818883578885728887883678886758887882401658888165888801639888165398888406153888818816578888688061538888188165388886885274106886880881068868808840880884701638888165888808871063888638880880818820488488407887880788788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0658688.mids PN4.CrossLeaf.Archive.CrossStrict0658688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0658688.numeric) 30 226) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0658944.mids PN4.CrossLeaf.Archive.CrossStrict0658944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0658944.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0659200.mids PN4.CrossLeaf.Archive.CrossStrict0659200.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0659200.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0659456.mids PN4.CrossLeaf.Archive.CrossStrict0659456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0659456.numeric) 0 29))))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 2008 40) (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 0 86))
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 202 58)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1508
namespace PN4.BankArchive.Chunk1509
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1628898; DFS class starts [659485, 147542, 7428]; lengths [143, 15, 0]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-14336,-12288),(1184,2368),(0,2368)]
private def inputKey : Nat := 33132357878204693185665813609027604176381762593944736555831859146161486061568
private noncomputable def shape : Shape := (BankGlue.unpackShape 315 0x173956204395188815398839588471539885881881753988588397880453188768883885318878838845716893881887885713883881887880428828824878848860428828842882880488488395267048848808870988647088970888488642882884883975260148398488143983984880488188604138881388841388813858880488488260888640880888527608880884670888867088882088488)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0659456.mids PN4.CrossLeaf.Archive.CrossStrict0659456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0659456.numeric) 29 143)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 86 15)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1509
namespace PN4.BankArchive.Chunk1510
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1629213; DFS class starts [659628, 147557, 7428]; lengths [658, 61, 26]. -/
def input : Box := [(10240,12288),(0,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-14336,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577358911197579794807085516067699890643012900744757012480
private noncomputable def shape : Shape := (BankGlue.unpackShape 1489 0x16753902476152904398a39802948829852903988290881529048880885290398886152904839839808829508881529088852988617529039a3982903988529039882987295390488839829503988817529039882985290888752939839852988467510a34aa4288a034288a4288a24838843883881048388388038848851304aa48288048a488043883288288482881048838804888751340880a840880a83048828804884881488388513480884880388818865710a234884883aa3024a8a248848802aa284881032aa2aa32848828830287488828802878887103488588388302888088103888388571036a86a8348868832088088028881036288883883088088713883881882471065298886880688810688808810762988688788076888788476051328488488283881388815388858850138881880886051388288188158885018888760512388388283881885188851038880388818860513888818851088883902456718887886885617887881886884567188188788688567188188788688247588857888457688885678888539027461088818861298818848847615738888578885188868876150788885088851888688247188878847601888887608888390247887884788768882488488739502647158881881758887588848864751888518885716883881887884882467888618886475188887518888488026488864888248868853902748884788688248848839028828867395201476295398839862988673929839873988476888397884178881708888041765328088028883885380888653288088853888673858838873888167532808802818828838853288088388753808885388863788758883878841760588858868876888167053888808875888768880241688816888415688868816578888688248841881588839502741881888741688816588884882488748188802488488284887395206148884884880641788817588884886418818848802688648882883952078880764888878802888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0659456.mids PN4.CrossLeaf.Archive.CrossStrict0659456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0659456.numeric) 172 84) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0659712.mids PN4.CrossLeaf.Archive.CrossStrict0659712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0659712.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0659968.mids PN4.CrossLeaf.Archive.CrossStrict0659968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0659968.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0660224.mids PN4.CrossLeaf.Archive.CrossStrict0660224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0660224.numeric) 0 62))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 101 61)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 260 26)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1510
namespace PN4.BankArchive.Chunk1511
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1630702; DFS class starts [660286, 147618, 7454]; lengths [84, 126, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839315688419290658016363442927032718946203241328292640040443904
private noncomputable def shape : Shape := (BankGlue.unpackShape 419 0x39295406739146598960598599948629098913948678993948839719986713940886029928993942882088608891394993948289713993999063971605249849848952499498294990589599620498909991672099488959962948993971689918967139620599588504994990989392069959869913920689865089893920986098971399994063971548689854888148983971989671539489398395488814853988398719890639715604999968956280899815689859839967139560288898395208808881395608888395288879189)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0660224.mids PN4.CrossLeaf.Archive.CrossStrict0660224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0660224.numeric) 62 84)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 162 126)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1511
namespace PN4.BankArchive.Chunk1512
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1631121; DFS class starts [660370, 147744, 7454]; lengths [133, 133, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746356679792148248924708258489917524331141771234539816307679232
private noncomputable def shape : Shape := (BankGlue.unpackShape 531 0x639294057614397893972098993948729891483983948961989761439839570989839485881483983948861981995716439820789873988439873989642882398398394891689976143983908843983908814858839861888057163972408958945985099098294993972948886392748588874959893972999163988639897613957209848088299720884882883957284888287881395728888395728888613978939818857163920799870488489099397290899639209870498993928708991679996987163905728882885288839570888863952808808839588163988639883929450761889976999067199997618899507613983999976139839899067139839899761398899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0660224.mids PN4.CrossLeaf.Archive.CrossStrict0660224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0660224.numeric) 146 110) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0660480.mids PN4.CrossLeaf.Archive.CrossStrict0660480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0660480.numeric) 0 23))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 288 133)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1512
namespace PN4.BankArchive.Chunk1513
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1631652; DFS class starts [660503, 147877, 7454]; lengths [578, 115, 0]. -/
def input : Box := [(8192,12288),(2560,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038543964758376757198645773054744766338565696319873402733092864
private noncomputable def shape : Shape := (BankGlue.unpackShape 1385 0x39762945013976421598810888215908859810593885938808842808821598810868886248159884188170888848281883976284818828862888176392408801598884018880159788598159883942808820880159881886392488480188839284808873962848828839628880139674528885210888108882818845885288875482884885488839672848828878817639452888205888501888088394588528886394088285883948588397628488288628885013976210543983984885488488058858810453878838688538678883868845378876888387688853876888387688805384883884588588210588488088104658886388845885880488488621754884885885881704588588458858848805887882148881408808808839762188108882818862818881739620145885884881488801457382883883876888538728883876888548848815478878847887885882014888158880154884885881548848858839620178888017458858887881748888208801748888188397628108882810888628880139675210488488088104388388438688386880848821488814088088488521788814878882188148887521088810848882868852818828839672858828872888139762051488885885014388386884881488801488818852088014888828088620588850178888088528088839762850888288628882954061397488839813988167394828839839863978880163972860889288939678891639720880689828939963978884061397883983996139748883981880613975888398391981639752888839863978886290457139628883981887163948839839818857139628789839813998713962888398168884571639288398398198716398839818957139628789839813998716392883983981882940576188997689957188976899057169989718895716898971889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0660480.mids PN4.CrossLeaf.Archive.CrossStrict0660480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0660480.numeric) 23 233) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0660736.mids PN4.CrossLeaf.Archive.CrossStrict0660736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0660736.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0660992.mids PN4.CrossLeaf.Archive.CrossStrict0660992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0660992.numeric) 0 89)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 421 115)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1513
namespace PN4.BankArchive.Chunk1514
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1633038; DFS class starts [661081, 147992, 7454]; lengths [0, 1, 0]. -/
def input : Box := [(8192,12288),(0,5120),(4096,8192),(-10240,-7680),(-4096,0),(-16384,-12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038543964758376848543891889518805360166054994441521055903277056
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 536 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1514
namespace PN4.BankArchive.Chunk1515
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1633044; DFS class starts [661081, 147993, 7454]; lengths [0, 1, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,6144),(-7680,-5120),(-4096,-2048),(-16384,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577355918087899164182787205194524893851465886513493991424
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 537 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1515
namespace PN4.BankArchive.Chunk1516
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1633049; DFS class starts [661081, 147994, 7454]; lengths [0, 1, 0]. -/
def input : Box := [(8192,10240),(0,1280),(6144,8192),(-7680,-6400),(-4096,-2048),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488857065390306272645742836656840890579109227290624
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 538 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1516
namespace PN4.BankArchive.Chunk1517
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1633051; DFS class starts [661081, 147995, 7454]; lengths [739, 145, 113]. -/
def input : Box := [(8192,10240),(0,1280),(6144,8192),(-6400,-5120),(-4096,-2048),(-16384,-14336),(0,1184),(0,2368)]
private def inputKey : Nat := 33132357877717616404414119500379194512275943137658919438236222094595697172480
private noncomputable def shape : Shape := (BankGlue.unpackShape 1993 0x7420517396429504884a8041888a29580884290588588290883964295088087882958842908588298397642950880818829588429085882986294580888294088816397429504a8a08a295088842905885788829088397429508882984295888396742905885a82908829408588874295088829829488517294639a3950886a8396580885882964395708887a839588394588829739645088a5884586888396458788848816742939a392950888294395a088395887429395a6883929829394588863929745aa58845788883972945688882948805316740528838aa05885288a405878852788aa0858288740658886a288082884082588588088674052883882aa0828840588258858a08288740825886a80884082888674105240888aaa0521881882188aa105885288a05882588a1405788728885aa058858288405288288258aa0588285881740658886a588085884058852886a80828874065888258aa0828840588258858808288631470538a288a0578885aa705885a80858847053888a0588528828870858808588417a0572888788a7052aa288a0528885a28a170588a058852888705885a80852888314705885a80856888708808847085688808588788417056888a058856a98705885a68805885288817085880887085880885147a6a3257a8aa257a8aa673aa32588a258aa732588a2588a325885882588588346a725aaa25880aa672588a285887280882808874a6a2588a64a2588a4258788a28588641a37a25a188aa1375aa528a2887a5a288375a288285887a25885a81473aa35a628885a6a837528885288875a8528883475a28a528a28875288858847a52688a2887528885288825043917688688768883918841397298298392978839188041396788839678883918841396298788396298839188054316788788678886170880887881788788318861888463178878817887883188178883688618885431672888788678878816728828878867288288788318816888463178878817588588788317888178878836886188842750139642988298396298812963948839829396880163942988398396298816293948829398629398398501398812988016888169880753164087588884886408884886140875989088408788814088848863140878884088814087589908840878983148881488488516388838861993897516342758897a92884728a928834728898472899836428758998428986428758882884288861347289928847259999288342878984728992891347588984758899348847998519689691892570394188841398880880739418888739418888057341888461888838874638838838838857431881688838838874368861888388389)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0660992.mids PN4.CrossLeaf.Archive.CrossStrict0660992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0660992.numeric) 89 167) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0661248.mids PN4.CrossLeaf.Archive.CrossStrict0661248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0661248.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0661504.mids PN4.CrossLeaf.Archive.CrossStrict0661504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0661504.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0661760.mids PN4.CrossLeaf.Archive.CrossStrict0661760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0661760.numeric) 0 60))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 539 145)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 286 113)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1517
namespace PN4.BankArchive.Chunk1518
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1635044; DFS class starts [661820, 148140, 7567]; lengths [182, 41, 1]. -/
def input : Box := [(8192,10240),(0,1280),(6144,8192),(-6400,-5120),(-4096,-2048),(-16384,-14336),(1184,2368),(0,2368)]
private def inputKey : Nat := 33132357878204693185469651186687089771887595965010845919652607979563748712448
private noncomputable def shape : Shape := (BankGlue.unpackShape 447 0x74260517394298839839748881397488839788517294398829398739298398174398839839729880517888188571888188065317408884887488871408984088814884883147888478884175888788188531989398567143628a962889388346288884628888134628888462899834884289873883886174358858838834884883745888488745888488738882056394888641888856439888641888805643888864388885643188188896438888427605188188518818808860888067538188389599758996751389918859858820765888876588880657888857689867999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0661760.mids PN4.CrossLeaf.Archive.CrossStrict0661760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0661760.numeric) 60 182)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 684 41)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 399 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1518
namespace PN4.BankArchive.Chunk1519
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1635491; DFS class starts [662002, 148181, 7568]; lengths [440, 46, 13]. -/
def input : Box := [(8192,10240),(1280,2560),(6144,8192),(-7680,-5120),(-4096,-2048),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488857065390312918785721761236205769907878376792064
private noncomputable def shape : Shape := (BankGlue.unpackShape 997 0x39674210539762941888294886294888396729418882987298853929764188886488839296741888878805397298839688539297883929688015367408288840828887408884886740158882158881a808288405882858808874082880884082888364708128880887884788864705882158885a80288285887085880884708588088788536788867408884887488836488867418884887881536472188a28158887288874281088884288876421a8a281a842158881a088288642158881a82818842817888288364721881a8281588872888472858828878867421a8a2858842158885a82887425885a8288428588853674888788764288842888628883678878867428882887488821053947888394688853942988394688805885880513468884678888384881348846788883885143688678878838838488143688678883883848824715039829398039839850880885108881088857088801881884075136886488838813688648883885188188715362888628883688648885388388158980571388881738888571388891738898742016539839858865888516398881639888065138788388138788388518818856137887428888387881388861378874888388189205188688518868805618886188856138888618884207618888758890675889975619896899208806588857898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0661760.mids PN4.CrossLeaf.Archive.CrossStrict0661760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0661760.numeric) 242 14) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0662016.mids PN4.CrossLeaf.Archive.CrossStrict0662016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0662016.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0662272.mids PN4.CrossLeaf.Archive.CrossStrict0662272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0662272.numeric) 0 170)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 725 46)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 400 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1519
namespace PN4.BankArchive.Chunk1520
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1636489; DFS class starts [662442, 148227, 7581]; lengths [709, 114, 71]. -/
def input : Box := [(10240,12288),(0,1280),(6144,8192),(-7680,-5120),(-4096,-2048),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488857065390312918785721761236205409614410763233280
private noncomputable def shape : Shape := (BankGlue.unpackShape 1787 0x76394205291746039a3983905888396088846039588398398396887394065888688088394608888129647039a39803958839873908839874390588839843983982963974058888408883974088848852910746888488788704888088290174688868873983981788788051476a23aaa620a3aaa230a80a83aa76230a80a8a320880a820880886230880588830a80a83280882808874236a0a86a0a8a362088a28088620a8a20880a834620a8a20880a8268860a882460a80886088864a0a840a808861470a23aaa03aa235885885a388732058885a0880a28588320885088805a828847320a588a20a588a32058880a5a802aa285883720885a8280588872058885a08802858828814753aa30a2880a8532088a0a2883028880887352888508883528885088874352088a2808852088a0a832858852888342088508882884052888588528885701462388a238836888628388288243688688388463aa3886388812488463888824884688801624884378888428388288234888643888438881286882868806174238853a8388285884285388828874238835885883883428882848871452838838838843288288388145288883488488761428882848814884881628886288820542913978839788129884129639839839296883918852941888429188805431762888688768828816728828878876288828688318818788463178878817088872882883178878817887883688688540176886883788288728818831888460178838818801888688394205629714398839813988719986174293988298397881885629718888617887888056741328609892868932882869913883881432892893893488488719896714536888388388345888458881453988388348848871888567041288388188188104888088718886714088804888108808878820564298886418888568880564318878888643818888564788886488839624075291640888399398162939829829639885198188752918818858805714888874188885788788407516420398870a883288288342888294883628478982986248840888289614032887992838832880883428088804298828813498048993488088516799868961789997501628882868818806148838818818851981880754318818838846381883883885498388574188887468888240756298868959875888075888588405761389998671989957689976899057689967899588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0662272.mids PN4.CrossLeaf.Archive.CrossStrict0662272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0662272.numeric) 170 86) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0662528.mids PN4.CrossLeaf.Archive.CrossStrict0662528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0662528.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0662784.mids PN4.CrossLeaf.Archive.CrossStrict0662784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0662784.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0663040.mids PN4.CrossLeaf.Archive.CrossStrict0663040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0663040.numeric) 0 111))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 771 114)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 413 71)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1520
namespace PN4.BankArchive.Chunk1521
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1638276; DFS class starts [663151, 148341, 7652]; lengths [327, 28, 6]. -/
def input : Box := [(10240,12288),(1280,2560),(6144,8192),(-7680,-5120),(-4096,-2048),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488857065390312918785721761236205769907878511011840
private noncomputable def shape : Shape := (BankGlue.unpackShape 721 0x397624015293974688848829396788788529398392981529788290398858801539298398588518818840513742608886a108882868824688846088868872460a808868846a0a86088824608888640a88408883728488288724884688828688136742088508808828842808828874285888428886742018880a58828088240888405888874208850888288284088837628886887628488288628885172038880348846888388028388288728388388170632882883886288806388388688738088388051437887288288388384881436886788838838488514728888388143868883884205162939888163988851881880561378874888388138996137887488838818856173888818861738888820518885880561388886188856188868862047512988129885885818847588858840715328688286886382883885388388159887510288881068888588071538838858818875888240758897890884057689976888578980588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0663040.mids PN4.CrossLeaf.Archive.CrossStrict0663040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0663040.numeric) 111 145) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0663296.mids PN4.CrossLeaf.Archive.CrossStrict0663296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0663296.numeric) 0 182))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 885 28)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 484 6)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1521
namespace PN4.BankArchive.Chunk1522
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1638997; DFS class starts [663478, 148369, 7658]; lengths [808, 87, 8]. -/
def input : Box := [(8192,12288),(0,2560),(6144,8192),(-7680,-5120),(-4096,-2048),(-14336,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577358911243252417871963686343538214656592765370301964288
private noncomputable def shape : Shape := (BankGlue.unpackShape 1805 0x0613975420615394729829878839478883957429884884881539478883983957888615473929a29398397884739839839839529478884788815743988398398395788806315470880887884788854708888488541708a088708a0881788788417887881885314788848841788788188318848865417a3208882a8372882887a2883178878817887884137887883788788318818851473883883883478884788814388838820461398398188688461398398188688046318851888388688463188518885388868842065139888588651488398851888065388858865318848885882068868806886885427061398398188613929839818806886880763158881588588385886389976153488488835885885188861988207648888764888807648888764388886894207688876888067898768882088088397542103967588886392957888392980396883968801364578888865478884885488836886488816354788885472888788488354888578883688678882013988139880138488814386888388420168881688806188861588882088088542170398688870888701386888163888810988210888017888718884208807887882808813975426015398839815788839808860538885318878880882608880868846208808886288854267088886087898268860888428828839754260188188860188138880882688088428688288542688670888828688428886173954026147529398398529088839529883929578881574298839878839578886514730a80a803288838873883883472808808878874028888408881473880887883478887885147388388788374888748881478883882106297887886886029883986507148848818871888701888088571088088188788024613988188688465318818885388868824188846588884026518885885614883888826885688802868828839504276129881888761540888853888518886198827688876488884271888760888828788042788768882884288839754201396297888398139880163574888857428884887883578885788836886788816738887886388820139888014638888388168884021688816888281882088088502471888847163888887188824884718888042882882848817395402615788839886517887888826188865788880286882884028828808839540286882880288840880883975420688806138888688208808842808828852408884088840888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0663296.mids PN4.CrossLeaf.Archive.CrossStrict0663296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0663296.numeric) 182 74) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0663552.mids PN4.CrossLeaf.Archive.CrossStrict0663552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0663552.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0663808.mids PN4.CrossLeaf.Archive.CrossStrict0663808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0663808.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0664064.mids PN4.CrossLeaf.Archive.CrossStrict0664064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0664064.numeric) 0 222))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 913 87)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 490 8)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1522
namespace PN4.BankArchive.Chunk1523
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1640802; DFS class starts [664286, 148456, 7666]; lengths [192, 5, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-7680,-5120),(-2048,0),(-16384,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577355918133571787247665375472839097943616511688837193728
private noncomputable def shape : Shape := (BankGlue.unpackShape 393 0x295039416725088088054884885488488250880880588588725088850880882088088672508808805885882588058858872088088280881672882887886788788394167205888054884885882058880588588720880588820880588876205888058858820880588862088058882808816728828878876288862888039641752088088288528088288752808885288817887884157288878875885881588839641750288288088502888088752808828852888178878841750888508887528885881788788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0664064.mids PN4.CrossLeaf.Archive.CrossStrict0664064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0664064.numeric) 222 34) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0664320.mids PN4.CrossLeaf.Archive.CrossStrict0664320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0664320.numeric) 0 158))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 1000 5)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1523
namespace PN4.BankArchive.Chunk1524
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1641195; DFS class starts [664478, 148461, 7666]; lengths [95, 67, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839315688419290749361609572683576094718887785192261363643211776
private noncomputable def shape : Shape := (BankGlue.unpackShape 323 0x42950639714625088850999589625889942608996085999286098914628588828842869928839718818861739420699965099088820985883942089699939742088569909828588248846898739149993919906391754609998854888754699885883979861739546088888395488839754288885881739883982950639147598887488839963914708888742888488391980639147888488398639147888788398)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0664320.mids PN4.CrossLeaf.Archive.CrossStrict0664320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0664320.numeric) 158 95)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 1005 67)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1524
namespace PN4.BankArchive.Chunk1525
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1641518; DFS class starts [664573, 148528, 7666]; lengths [91, 127, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746356679792148340269954388246460900103826315098508539910447104
private noncomputable def shape : Shape := (BankGlue.unpackShape 435 0x629405739162475089997588947997099924887498962475899874589089991699976139524789847997992488489395294892848813952888395288861397993991398857163920799789074599997498939208870999396207898079949828709991639839939971639052892985288839529986395029880883958890573916428789842888642888489391699973916458884986488895739164288848864298848839169997396140888488148883919929450763918999761398999067139839899671398899507639199997639999067198996718899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0664320.mids PN4.CrossLeaf.Archive.CrossStrict0664320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0664320.numeric) 253 3) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0664576.mids PN4.CrossLeaf.Archive.CrossStrict0664576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0664576.numeric) 0 88))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 1072 127)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1525
namespace PN4.BankArchive.Chunk1526
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1641953; DFS class starts [664664, 148655, 7666]; lengths [378, 70, 0]. -/
def input : Box := [(8192,12288),(2560,5120),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038543964758376848543891902811288142111250240183842126335860736
private noncomputable def shape : Shape := (BankGlue.unpackShape 895 0x7629450139762410588588088108884103588568868853878838688038838810588588088241088818840168881588808188624158881884107588875888088108882488410888088397628418882848862888139762401588880884015387883878858815888015888188240880884015888158880188862048884017888188088208840880883976284188828188628880139674251088885103883880881088825885088824588854188848875248841088884288852848828839672848828872888139672405888588540138888088408882058885048880887524884088828852808883976284882886288850139476280882886288876888397468884881397462808828868846288883974288848801396472882888478883967888139674285888428887488839768868829450163974288828939839678891639724984982889396788903961758888916397588839839678885039167888839617888803961888639188398629405713962848883981398817396288839873988571396280888398198713962888398188051739688978817396888789517396888788173968887882945076999716898907618899718895071889718890789789)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0664576.mids PN4.CrossLeaf.Archive.CrossStrict0664576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0664576.numeric) 88 168) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0664832.mids PN4.CrossLeaf.Archive.CrossStrict0664832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0664832.numeric) 0 210))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 1199 70)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1526
namespace PN4.BankArchive.Chunk1527
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1642849; DFS class starts [665042, 148725, 7666]; lengths [746, 243, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038543964758376757198645773054744766338565696319862407885254656
private noncomputable def shape : Shape := (BankGlue.unpackShape 1977 0x173960295471602439598395970888439597883959701368886888048188824398398439839598042398395982395983959678882483984398395986023948598394598591788823983948803942882859839284881064283982398397598842839823983978826488864839848398602398439839828398203988048398488710623945702988807888507888078883954071283688828688281388872888071283882868828188728884071638838868813888718880716288828688128887188839254788788468885467018888789607888846708888607888862394883954884882395883954884883906245881588854178881078888410788881078888254884885418818841881886285882858810623974888397458858848823974888394758885882639839863978839803962788745885888285883928688471604539288398523978839706888839288394588588045398853928839845885398860394588528883948803948588398160439839528884398283984398053988398604288392882848804839881760395240788808840761888688788076888824884882395885394883980395248846888288395288860395284882882398539880539288398395887639025488854188188488285883905284882882886039285488839288390528888294571062839828398286880628398398288102868880286888710639848868806398868810688806888571023986398398286880392868828810286888028398871062839839868806398398688106288880688802954671403988039289398394808814088028983987193999617390259858828839028997390285982883908871398919946714588508883908814859839871989617395088839873908839817997882954671048880881881789861703988870398881789788461788788188617088878818839602945710468868828820886881887160488848860888188571062398398928688390688897160392888058886039883989294571888718895710888871888290457619999768985761999976188994578985768997993976029541763902848828839028488863928088392887396288839688173906281588828588628828839062882882883976288868841763902848883908863908839873968839817396028588802888396028880883976088868829451703988088739881706888878851703988039887398817390880887398802954167398878867888167390883987896398841673988868816739888639882954167888816788868841688816888602945712868888716888857139688819871398882945788857887882904578985718887894588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0664832.mids PN4.CrossLeaf.Archive.CrossStrict0664832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0664832.numeric) 210 46) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0665088.mids PN4.CrossLeaf.Archive.CrossStrict0665088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0665088.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0665344.mids PN4.CrossLeaf.Archive.CrossStrict0665344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0665344.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0665600.mids PN4.CrossLeaf.Archive.CrossStrict0665600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0665600.numeric) 0 188))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 1269 243)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1527
namespace PN4.BankArchive.Chunk1528
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1644826; DFS class starts [665788, 148968, 7666]; lengths [469, 136, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038543964758376848543891902811085318015213723479591658975162368
private noncomputable def shape : Shape := (BankGlue.unpackShape 1209 0x139760294517603924502988029885884507281881887880716886881887885048880488823948839458883904258856078888608882858828488390624884758885882488458886288288739062458884510788881078888588245888451886885886284882848839062488475888828488628828816739054280688828842888285883905284884882887390542888488548883905488886739024588854188848828588390285488883970528488828805888539147602888028886028880886788788746028880886886408884886391470880887887408884883914788874888294571062839839828803928688398102398688803988170639839868806888739068880398851703988398739088398167398839839788042956173904288848839049887390428888390887391981986173950888398397588817887882956391478887883978863918839842956170398887398817888617887881882956397888639886029457139062988689390688813993997163908839839688168985739168868813988716398839818829457108888718885718887188802945761399899761889957639898678992945768997885788839760294517390628418882848828688390628882883972868828813976028588802888602888839768885139746888688397881396748887883978829451739088398739881739088398398517398839813978839802945163970888398396881639788863988539617888861398882945167888816888513988188602945713908881887139888571398881739888294578818857888029457188978957888294588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0665600.mids PN4.CrossLeaf.Archive.CrossStrict0665600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0665600.numeric) 188 68) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0665856.mids PN4.CrossLeaf.Archive.CrossStrict0665856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0665856.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0666112.mids PN4.CrossLeaf.Archive.CrossStrict0666112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0666112.numeric) 0 145)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 1512 136)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1528
namespace PN4.BankArchive.Chunk1529
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1646036; DFS class starts [666257, 149104, 7666]; lengths [568, 225, 0]. -/
def input : Box := [(8192,12288),(0,5120),(4096,8192),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357083221620916553224325978397622824642733277114810785792
private noncomputable def shape : Shape := (BankGlue.unpackShape 1585 0x4167395402967513948288394808813983985143983983948814888573914888139839817883982967514398390883948088148839815483988539488875148398398188154888588290615739420880882088088394088288739839839572048848840880882088488788153976488883983957688886157390428828828839048828873983987539028488288398539028883981573908839878873950888395884029657188885882965718888588029651788398188518882965178878818851888395402976154888398188618882976158881886882907615394883983958815883986139888761539883981588861888402976888297880296718888297688839754290639578888657188888290639578883986157888397881894290882908688502946896789942978929768994029829802982983967529401673954888395883978863978839816739548883983978863978839801639752848885288839788396788816397502888858839788396788804296178888296139839839842961888296178881885029471688887163988818829471888716888804297882971888429829788752940639886188806391888613988804298298429829850294878929488029488298163975429061539742088088288428883978839574288842888788153974888398395748888615397402888088408883978839754088288850488881539748883983975488882906394157888588188391886391457888847888391488842906513983988188615398839818829061888618885294076139548883958813983986198198761395883981398816998067139839897188976139881881884290671888876888290618886883975429061539883988615788839818829063988618884290882908852940678996789906896892940880883967542901639754288885488839788396788816397548885883978839678882903916488868839617888188429061398839861398818829063988639885294017639888788716888801739888178880294188188294788875429063918886139888290688688429088290885294078980882904888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0666112.mids PN4.CrossLeaf.Archive.CrossStrict0666112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0666112.numeric) 145 111) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0666368.mids PN4.CrossLeaf.Archive.CrossStrict0666368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0666368.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0666624.mids PN4.CrossLeaf.Archive.CrossStrict0666624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0666624.numeric) 0 201)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 1648 225)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1529
namespace PN4.BankArchive.Chunk1530
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1647621; DFS class starts [666825, 149329, 7666]; lengths [312, 129, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357083221620916553224325978397622824642733277115079225344
private noncomputable def shape : Shape := (BankGlue.unpackShape 881 0x41763950294761504839888539881548885398816504888858865888716503983983985398863950888398165039888508886398398294716886881688871608886088816886880429678882967188188188429718882971888395042967188882961788788842967888296188840298298029688298639054297168888297160888688188429829788452978829852971888298395402982980297892984088029883976052941763988688739881673908839873988397884291688829168868829541788817688878848188052946188816888429829852948188482986052947887188842982984529885298805294884885298488163975042961739508883958873950888398173983983978829639178878813983982947168868816888618818840296178881882976888029618882968805294716886881887188829478885294788788294883975402961788398829618880296188829840298298029829850429689298294880429882983967052941639788398396881639883984296188829688295417398839813988418868805294718887882948829548887502946188868829418880429829829488052948829852988)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0666624.mids PN4.CrossLeaf.Archive.CrossStrict0666624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0666624.numeric) 201 55) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0666880.mids PN4.CrossLeaf.Archive.CrossStrict0666880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0666880.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0667136.mids PN4.CrossLeaf.Archive.CrossStrict0667136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0667136.numeric) 0 1)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 1873 129)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1530
namespace PN4.BankArchive.Chunk1531
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1648508; DFS class starts [667137, 149458, 7666]; lengths [649, 217, 0]. -/
def input : Box := [(8192,12288),(0,5120),(0,4096),(-5120,0),(-8192,-4096),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067125023703391423194319798654656992058219652135804928
private noncomputable def shape : Shape := (BankGlue.unpackShape 1731 0x613729045697929879698569792987969199456986985698698290546295982913980886290992917088088039884629789291398788629799297188139885468290886829018884682939862982978088702945693887985697987982954869848802546986984698698546388302888188638832808808843687886886388378882548848854683886838843886838837290457969879857969198791884569885698829054639812988639812939839841682983981692978839854688682918841886188188702945798857987982945885882054884885488488054682838868281884683886831888548848688137290547689612988139829876919862913988129398293984718816839868871698816298293986829845769862982939876886188188567829879291398876886188129882905429613907888078398398139704888048887390880398398296173908803983987398039881739058883905888739088390884162939780882973908839048882967398398739839088162973983908829739088390588829763983986398390885462939088291390883986291039880882913907888078884629139839813929088293986291739839878829173983987839872054379886879847938879688548848804537868288786887836888573883682886887699368188688543788836888437988783882054268836886882688683884329688688628388283885468868843886880453620880788820188807188188788601888017882881883672882808871882801888601888078885362088078188788201888701888018818860188802878188281883672882808872818821881088088678870880288854362882808868836288280788868288436818868836288287886883729045178298788781398851783987887813988451788817888517868878878188290541296398397883929812963978839788392968841296788783983929812973986839839297885412968829812963983982968841296883981629829788398720458858854884880547813888781688847818878168884578878857887882054281882818842818828188548848804513286808868088286808813682878868868287885162838823883788088286808816328883287887886288287885431888638813888431888136888688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0667136.mids PN4.CrossLeaf.Archive.CrossStrict0667136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0667136.numeric) 1 255) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0667392.mids PN4.CrossLeaf.Archive.CrossStrict0667392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0667392.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0667648.mids PN4.CrossLeaf.Archive.CrossStrict0667648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0667648.numeric) 0 138)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00072.records PN4.Certificate.Domain.DomainBlock00072.all_ok 2002 46) (Key.domain PN4.Certificate.Domain.DomainBlock00073.records PN4.Certificate.Domain.DomainBlock00073.all_ok 0 171))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1531
namespace PN4.BankArchive.Chunk1532
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1650239; DFS class starts [667786, 149675, 7666]; lengths [356, 65, 0]. -/
def input : Box := [(8192,12288),(0,5120),(0,4096),(-5120,0),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391969796077446541284121042208613893703945630833991680
private noncomputable def shape : Shape := (BankGlue.unpackShape 841 0x7163290547987984884588588052948842982984295882958835290478168887816888478188786818829408808788520479879848804783887938847887880428828842882883629054884884588588295047887818847887884088088605294882982948824058858805885885047887884884088088136290546798718818867929971882939847839878398456818868856798781887882950417639839863983929876886298293987163982958868298162939829398296398398416398397886788788761881298816298293986829804718815888718815888417887887188188620456988569885488488054368883697888483885438838848820543688688638832988468868854388688438868850436788781886878836781887188188687884368188836878868840378883688803788836888632905416888178884188788541881688848820458858854884880543883788848854884883290541739868839817398296887884178887818854168881786883984188178882054188188488548848805413788688788176883887884788783884531888388513888388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0667648.mids PN4.CrossLeaf.Archive.CrossStrict0667648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0667648.numeric) 138 118) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0667904.mids PN4.CrossLeaf.Archive.CrossStrict0667904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0667904.numeric) 0 238))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00073.records PN4.Certificate.Domain.DomainBlock00073.all_ok 171 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1532
namespace PN4.BankArchive.Chunk1533
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1651081; DFS class starts [668142, 149740, 7666]; lengths [588, 164, 0]. -/
def input : Box := [(8192,12288),(0,5120),(0,4096),(-5120,0),(-4096,0),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067125115048637552950660350331305019217948903225712640
private noncomputable def shape : Shape := (BankGlue.unpackShape 1503 0x673104295697939879698295698829458858829405697987985880588588104295698798295884295882958804295798829588429588298312904567929829739810883986799729188291088088567887398398679878398456829088687829856886878829045639839129881697839839856839188639839788456839868188568868810254698846986984563883078880886388378885687808868783882548848845683886838856886880254869848845682818868788568788687882548848845688688588731294057689629188129398293987691886139881398398567829878291887688681880576886398391887698681885687887868829405718813988781398857816888781880578398783985788810245688798568879845769863883288876986831888578683887868824588588456878878688568878802457988579884578681887818857868878688245885884578878857888132904562971048883981039839839088291703984880394883987390883908876291048883981293908829398296139088398139048883908856739488392948873929488129439883929876391881394883986392948813929839298456290781887882917088039887398039886729188291088871290882939829103988398567829188297398108886782918873983929820546288283886828788462882838868288546886884688688045632088708808807888327808870188801888708828088367288280887128882188108886788728828088567088328887328883280880886738832888731888318828845632808883287882886378883782888567887088388678878388329045129396788788392968817396882939688397885391678878868813978688397884516293982939839688167887829839853968188391688820542818868288428188168885486884868804516283882837888628828788167838873882838876886885617887881782887887168881688688456188138886188138885678818868788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0667904.mids PN4.CrossLeaf.Archive.CrossStrict0667904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0667904.numeric) 238 18) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0668160.mids PN4.CrossLeaf.Archive.CrossStrict0668160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0668160.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0668416.mids PN4.CrossLeaf.Archive.CrossStrict0668416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0668416.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0668672.mids PN4.CrossLeaf.Archive.CrossStrict0668672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0668672.numeric) 0 58))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00073.records PN4.Certificate.Domain.DomainBlock00073.all_ok 236 164)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1533
namespace PN4.BankArchive.Chunk1534
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1652584; DFS class starts [668730, 149904, 7666]; lengths [312, 69, 0]. -/
def input : Box := [(8192,12288),(0,5120),(0,4096),(-5120,0),(-4096,0),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391969887422692671040461593885261920863674881923899392
private noncomputable def shape : Shape := (BankGlue.unpackShape 761 0x76314290579885880295892958842905885882905885881402958929588029858840295882958802985883142950791688878688088290579398857888294057888578880588588142058858850796887880880528798288258858824058858805885884057988588058858863129405769188692918878698568788788057869398788568878829405718816988788578688788057839878857887881024588588456938878856978882548848845688856988024588588457869885788825488488458858813294507162983986839816293982953988296839876188139886129881293982980718818876886818805716883981639839839688783985768398639839878398205468788687884688845688688568868850437681886818868788768863883884637888378886788788407838868788078878832940517398398398781885178688398781880573981398878857839878820451888578885486884878804571688816888788571881887884568188788578688788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0668672.mids PN4.CrossLeaf.Archive.CrossStrict0668672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0668672.numeric) 58 198) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0668928.mids PN4.CrossLeaf.Archive.CrossStrict0668928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0668928.numeric) 0 114))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00073.records PN4.Certificate.Domain.DomainBlock00073.all_ok 400 69)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1534
namespace PN4.BankArchive.Chunk1535
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1653349; DFS class starts [669042, 149973, 7666]; lengths [103, 135, 0]. -/
def input : Box := [(8192,12288),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-16384,-12288),(-4736,-2368),(-4736,-2368)]
private def inputKey : Nat := 24764442495158534819018664666308730589869760953052361167420020702902755549184
private noncomputable def shape : Shape := (BankGlue.unpackShape 475 0x3104257969319987969319885796931991897969391895269799796931881982796931988796931881884526979979693188827969388796938825697903898796938856979318987969318880425796918879188579691997969188257969198796918857969138887969188245796987985697918879698457969188796918857969199796918810254793699869793884793887969388457936918869879369885796938879693882453698879856979879845793698879388569793987969805427969879693882796938879693884279698796938827969879693882458857988547969879698479879698)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0668928.mids PN4.CrossLeaf.Archive.CrossStrict0668928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0668928.numeric) 114 103)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00073.records PN4.Certificate.Domain.DomainBlock00073.all_ok 469 135)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1535
