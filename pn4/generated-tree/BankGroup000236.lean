import CrossFrames3409920
import CrossFrames3411968
import CrossFrames3414016
import CrossFrames3416064
import CrossFrames3418112
import CrossFrames3420160
import CrossFrames3422208
import CrossFrames3424256
import DomainBlock00321
import DomainBlock00322
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData042
namespace PN4.BankArchive.Chunk7552
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8225652; DFS class starts [3410747, 658538, 43598]; lengths [799, 120, 0]. -/
def input : Box := [(8192,12288),(2560,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323629831448844230126004883411642110195251051942218063872
private noncomputable def shape : Shape := (BankGlue.unpackShape 1837 0x3542901673452882088088520880882013898138980168881386888935428828842088820188808893574828828874288208808824808848088936724858848588248848827488588748889136754288028884028880213898138882885482884288028828857482884887428820880884288288936745885828858288758488582889290167352041881884188188041881881488821043688936889438938904389389488014386883868848814386788838768884889352048848808821047898488088017488881488893752088088206148888614888806188816488885208882048848808488936725188108885188108882588588725818858825888913765024881488828188021438938948814386883878848821488814888520880880214888168882818865208808802488148882848852882048880488893765288208818858288658288288942901367420158981589801589815898210536889953899053899589015386889589153864888958942018818808188201758988175898801589815898742058958908589205188951889058915898240880589589408801881589893672418810888481088824818848827481884887488488913674025891589825891880215389958915386889589152889288402188188288021589815898158928874205898158980251889158982589158984208858920589815088989376428820881884288288624884882488890291673210543678889376888943768889376888954368893788943788937889045389389538938954389389438938910543688627888288378867888432882768888378876888543688672888288378876188868843788761888168883788768868804588588543888488932107453898538985884758887588805488788488015748887488858814578878857888488973205164389886881463898688488516488848814689689488015648884885881564888468868858893205418884881458858848805148881881548848858893762104588588588088104884888210588881088862108881088821088808892913760124538938953893895438768883876888438768883876888254884885488488154238938823893884283882389388248858802514888148881546888488588152488488428828825885886021458858848814588588488415288288288152888288024158881588815488488588428188281889376021588815888128882018881088862088108882088899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3410688.mids PN4.CrossLeaf.Archive.CrossStrict3410688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3410688.numeric) 59 197) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3410944.mids PN4.CrossLeaf.Archive.CrossStrict3410944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3410944.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3411200.mids PN4.CrossLeaf.Archive.CrossStrict3411200.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3411200.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3411456.mids PN4.CrossLeaf.Archive.CrossStrict3411456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3411456.numeric) 0 90))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00321.records PN4.Certificate.Domain.DomainBlock00321.all_ok 1130 120)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7552
namespace PN4.BankArchive.Chunk7553
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8227489; DFS class starts [3411546, 658658, 43598]; lengths [182, 233, 0]. -/
def input : Box := [(8192,12288),(0,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607661491912084699801338090921923971100379102849778957095559168
private noncomputable def shape : Shape := (BankGlue.unpackShape 829 0x3152940765134889348891348728999349289953198931489489965819997561348893488913893896134870888934808891348893488956886188389076531729892889317028949992799709999531288299931278908929089963993997561389308893188961370888930728998931708892899538931899429076134709997095899934270889088720880859929991345895088993429920980989169399369997613450889705895895899345089970959999134589570888993458952989916399389399029761370258849589548849929098937204894990999913705288288528829802985899320759899079979991368789969929716370548849854882885809993570489997049999963704599945895899937099991376999973999295407136582885828993268889138938971356886488489935889138990716358298923599935889326888919971352886088299932889139994071362487884882488488932488891328993897136428828848289932889193990713627088970889209899326888919971360298488208949893288913993899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3411456.mids PN4.CrossLeaf.Archive.CrossStrict3411456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3411456.numeric) 90 166) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3411712.mids PN4.CrossLeaf.Archive.CrossStrict3411712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3411712.numeric) 0 16))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00321.records PN4.Certificate.Domain.DomainBlock00321.all_ok 1250 233)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7553
namespace PN4.BankArchive.Chunk7554
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8228318; DFS class starts [3411728, 658891, 43598]; lengths [195, 310, 0]. -/
def input : Box := [(8192,12288),(0,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053410887941685823865794828792405916960765859986295544128495616
private noncomputable def shape : Shape := (BankGlue.unpackShape 1009 0x7315429065317488824888931748629894929824878948789935819996547389873188938947138939931889713993289931999929067513298923893891360298298893260888608889531299298931208908920898935198188965713893893188971360899932699689931999593199940296317469960589994599509994725895892997269908999319992964137589589937589589971356999935609999913568999359993149999029671360528828498528488284985088088936025885995288294985289099931052886288856298962888205886598905885869993176896598976892989296713650498299028499299590899365909289991356996049999935299469999317899952904615238938923488934889328891288288613528872882889325888912588838946135488482889358891399389613578872882989328891358993892904613247897599940887089993248848891299961372608589809588208908599932788788913289938946134728928872589589288932788891938961372058985882098993728889199931529046739999673591899994765931999997639999029467315999999763152880882089999929476314858948999976315992959999929504671939999671259983899947613999997699904769996713999994761329993899976199999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3411712.mids PN4.CrossLeaf.Archive.CrossStrict3411712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3411712.numeric) 16 195)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00321.records PN4.Certificate.Domain.DomainBlock00321.all_ok 1483 310)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7554
namespace PN4.BankArchive.Chunk7555
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8229333; DFS class starts [3411923, 659201, 43598]; lengths [623, 67, 4]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(5120,7680),(-4096,-2048),(12288,14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756127470402263683776206009808336364872967069671651259998208
private noncomputable def shape : Shape := (BankGlue.unpackShape 1387 0x029764531205867888587688805867488885876888205867888587188806758888587188891302765438984310888938958438986548843898584886754138808818841308a08a028823883881388088541888413882881887541888413880881885841888276453893129829895831889548843188985468884631889389688765413883888413aa3285882881388388541888413883881885648886413883881884188893201675843898584887584885886758488878817645838985848845868887638985848801675488438885842888758488588763888688176548843888584388856886488876388868895312088088208808893120476888847688880746588884688847658888788204788847888071488887418888954312088088208808893128828894130265878886758488882658488865874888893206188861888061888615888893120880688688208808896453127088808827088808893172058468884588806584888584688820880882701588818808807188871588889531288288931278870888278878895431288288931889431207898087892088088931288288929764513025878858768882858893025878858178882818891302746508802918829858029886580885884568860888586887564188848864103883883088088138884138838885468884613883881886882704688880887564888406188868868858406888893021746583898688458389873898176584388858488584688873868838821078888173883883889531028880288893102476888847688882847888024884188828894531028882088088913062458885878828828658889302618896158888286889531808893102888028889645130788893028889130724885848882878893027887188872888953188931078880889453128828891302882889320880889531889310882889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3411712.mids PN4.CrossLeaf.Archive.CrossStrict3411712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3411712.numeric) 211 45) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3411968.mids PN4.CrossLeaf.Archive.CrossStrict3411968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3411968.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3412224.mids PN4.CrossLeaf.Archive.CrossStrict3412224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3412224.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3412480.mids PN4.CrossLeaf.Archive.CrossStrict3412480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3412480.numeric) 0 66))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00321.records PN4.Certificate.Domain.DomainBlock00321.all_ok 1793 67)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block42 PN4.Local.CapBoxData.ok42 590 4)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7555
namespace PN4.BankArchive.Chunk7556
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8230721; DFS class starts [3412546, 659268, 43602]; lengths [0, 1, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,6144),(5120,7680),(-4096,-2048),(14336,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323632824649870803765054708955665971339321774090810843136
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00321.records PN4.Certificate.Domain.DomainBlock00321.all_ok 1860 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7556
namespace PN4.BankArchive.Chunk7557
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8230726; DFS class starts [3412546, 659269, 43602]; lengths [750, 113, 94]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(5120,7680),(-4096,-3072),(14336,16384),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009361129931595269548439905042667485586651042111093533862551552
private noncomputable def shape : Shape := (BankGlue.unpackShape 1913 0x130527643152908a290488a50829802982941888931582985889431508808858088931588894631508808858088931588588963188938976410352882aa528824a8aa025388318885388388532aa2aa32aa2aa13058858a05885848803288588358858841035828858853a6883aa05288288523888328828813580880858805885838864130582885aa05885788a02588588528823887388813588088028858840135888288153883885828813588808824763129508a0885029829418882908893129085880829588963150882985088893108808897631295885889312988963188931889764103254a885a852882883aa02358858835885883521a8a2188188524a8a24881881305885488808588038835885884103288288365aa28865a28828802388388325886188825886588813088088038838846103288788375a8875a8802388832788788728881038837288878802883288288613088088083881388088254762913a9350880aa9291538936a893586889629315878858788953188929138938976293158858893129889631298893188947629135a0aa93504a84a80889291356a808893508889629135088893508889129358893295889762913588935889291389389629138981389857461a53a2aa3aa153aaa532868828688362aa28862aa2886135aa5488a532884883428884288815388388538838846153aaa5372888728883728a8728a815378878837a87a8532882883288288613588588583881583885887461a35a1a0288a5a0aa13aa3651a2881a80288588650aa0288a05885886135aa4a58835418884885408884881345a288842808883588458884163aa376a088088706a9a088637528a188588750a808858837528882887028880881637887883886388388932051764350880889389435889864358898438987634889389643898438981764350888938943088984635889389688763488938946389868851476305882989358896358893897638938968873648889348891476329508889329893658889763298938963898734688893488905176432085880880288258858832880884320888082880838864328828828842388887632884288838863883881764302882188802882588802883884028838288088640288388088408388876348842888388638885176435288128885281882108881088835885884358188528828838846358858288358858863883887634884288838488368846888174631528828828851280882881028882883128882588108886385883884631788872888382886388873688641288884883488468889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3412480.mids PN4.CrossLeaf.Archive.CrossStrict3412480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3412480.numeric) 66 190) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3412736.mids PN4.CrossLeaf.Archive.CrossStrict3412736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3412736.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3412992.mids PN4.CrossLeaf.Archive.CrossStrict3412992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3412992.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3413248.mids PN4.CrossLeaf.Archive.CrossStrict3413248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3413248.numeric) 0 48))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00321.records PN4.Certificate.Domain.DomainBlock00321.all_ok 1861 113)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block42 PN4.Local.CapBoxData.ok42 594 94)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7557
namespace PN4.BankArchive.Chunk7558
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8232639; DFS class starts [3413296, 659382, 43696]; lengths [115, 13, 0]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(5120,7680),(-3072,-2048),(14336,16384),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009361129931595292384751437481752623505813048901025846635028480
private noncomputable def shape : Shape := (BankGlue.unpackShape 255 0x315024763893896887884763158881883188863883887688824763188938938978847613883881886188388768882047638938938978847629389389389788047631881883883188873888476138881881388876888205417887888417888854178888417888805174688887881476888878851476888878814768888478889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3413248.mids PN4.CrossLeaf.Archive.CrossStrict3413248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3413248.numeric) 48 115)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00321.records PN4.Certificate.Domain.DomainBlock00321.all_ok 1974 13)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7558
namespace PN4.BankArchive.Chunk7559
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8232894; DFS class starts [3413411, 659395, 43696]; lengths [181, 17, 0]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(5120,7680),(-4096,-2048),(14336,16384),(1184,2368),(0,1184)]
private def inputKey : Nat := 31040410953507086142185463281600279662599990852934445707969688900684038037504
private noncomputable def shape : Shape := (BankGlue.unpackShape 395 0x13405267431889843898867410858808588138884081885887886247318891887887140838884088841088818828788562476129888588788741568963899586389915888415838858818828768982647291881887188886741630880898388188416388838918871888502688647888826488864788880268864788882648886478888943205617488878886178878885614788888614788888056174888788861748888856174388843898788188617438884887881889325068880880568868856886889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3413248.mids PN4.CrossLeaf.Archive.CrossStrict3413248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3413248.numeric) 163 93) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3413504.mids PN4.CrossLeaf.Archive.CrossStrict3413504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3413504.numeric) 0 88))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00321.records PN4.Certificate.Domain.DomainBlock00321.all_ok 1987 17)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7559
namespace PN4.BankArchive.Chunk7560
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8233289; DFS class starts [3413592, 659412, 43696]; lengths [185, 38, 0]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(5120,7680),(-4096,-2048),(14336,16384),(0,2368),(1184,2368)]
private def inputKey : Nat := 33132389798781539662681149710395733835007772295337138177234642024272171655168
private noncomputable def shape : Shape := (BankGlue.unpackShape 445 0x6431702546389389688463893893895647138808808873888408188846138808810888638885243678889389461758897588915885886188188241329896738998389416738887388967388881388802588548885284982848827051468884881468888514688881438988058858807516488881468888588751468884881468888588931752088088028828825880882750880888705885880889413025768887689957648888764888852768997641888882768997641898989320567898788576899789057887895768987689993152088088208808825088850880889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3413504.mids PN4.CrossLeaf.Archive.CrossStrict3413504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3413504.numeric) 88 168) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3413760.mids PN4.CrossLeaf.Archive.CrossStrict3413760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3413760.numeric) 0 17))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00321.records PN4.Certificate.Domain.DomainBlock00321.all_ok 2004 38)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7560
namespace PN4.BankArchive.Chunk7561
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8233734; DFS class starts [3413777, 659450, 43696]; lengths [788, 87, 35]. -/
def input : Box := [(10240,12288),(0,2560),(6144,8192),(5120,7680),(-4096,-2048),(14336,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323632824649870803765054708958141889196824397597770803200
private noncomputable def shape : Shape := (BankGlue.unpackShape 1819 0x76413025472960135889358891389389013893891389829061389389158886188188762901389882901888290688847296013588935889138938901389389183892901638938936889168838972960188188018882901888574610a53aaa3051a8a58288504a82880a28a1503aa3880a32882883508806a88508806a88615038838803aa2883058885808815388308808858388461503883880a32882883058788588580881538803883883580885808861580885838815885884716a0a23588588a630a2588a0a2588a3025881a828802588a2865888160a328a28a037a828a3288288360758882880788860758882880788871603a28a238838803288288288630588802882883088088160388288388638838825074296188829842968887294888042971688389188297882947888570461358288285883588582881583883886128838818841638883868861888401658388588368868816883880168881887401623883aa28388362888628588288128638883868801628886388812888401362888688368868813883880168881889302517430688896389843088908837488891743068889308894308893893748889517436058885886058188588580886388388436088865885886388837688876408884884688817436015888808860158881288801888368860888436886088838837488874688848825107438988788389107438988788389513704888874068888408883878817304888406888838408883878891302547629888847296888854761388818868876888471638886881688878825488488547608888847018888893025417888841788885147688884881478884882584885148881488894130526472908808878886471586088858388158858871888478882642971881887884886471603982888388138838871388884982564088886408888564701888088788864017887881887884889305261438988861473888838818926143898886147888818825618886188856148888614888891305268864888268864788882588586889305286882882858894613025740297888887429188885741586886788818887416708898386881888257887488857401888887410880888893072514888143898851438888143888852882882578878857188871888913052768997648889276899764888852878828768889302578878857689876898528828896130258858828588930728588828891305288288588930285885889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3413760.mids PN4.CrossLeaf.Archive.CrossStrict3413760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3413760.numeric) 17 239) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3414016.mids PN4.CrossLeaf.Archive.CrossStrict3414016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3414016.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3414272.mids PN4.CrossLeaf.Archive.CrossStrict3414272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3414272.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3414528.mids PN4.CrossLeaf.Archive.CrossStrict3414528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3414528.numeric) 0 37))))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00321.records PN4.Certificate.Domain.DomainBlock00321.all_ok 2042 6) (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 0 81))
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block42 PN4.Local.CapBoxData.ok42 688 35)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7561
namespace PN4.BankArchive.Chunk7562
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8235553; DFS class starts [3414565, 659537, 43731]; lengths [110, 30, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(5120,7680),(-2048,0),(12288,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323629831540190173140756398087442772483848143916306030592
private noncomputable def shape : Shape := (BankGlue.unpackShape 279 0x502974635188120880882889351881288288963188935889463581889358188963893892947631580885808893158858896318893188976318893893688902947631542088088820880882088508889315288088285889361758882881588288973618818893688929476310285882858802882889310588288088931608808860888976318893188931889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3414528.mids PN4.CrossLeaf.Archive.CrossStrict3414528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3414528.numeric) 37 110)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 81 30)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7562
namespace PN4.BankArchive.Chunk7563
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8235832; DFS class starts [3414675, 659567, 43731]; lengths [355, 73, 0]. -/
def input : Box := [(8192,12288),(2560,5120),(4096,8192),(5120,7680),(-4096,0),(12288,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323629831540189476242468944005469599493372710590504525824
private noncomputable def shape : Shape := (BankGlue.unpackShape 855 0x452901763542088088288421076888389088017888178882088088935248848842088088288964352882088088935828892435808895838935848897632584884588893258889362488828891763450288802138981388828850880288893452880288858088936542888402888088458288588973645808828842888936248882889029176342105738938937889538938905389389588105768887388853878838788058858820158881588801588815888934205688188518818801588815888208808896432107588875888088017888175888893270888088943205885880858893288976324108881884108888932418884889362488488248889291763401253893895387883878825885881258858828802588158881288893402588588528818802882889346021881788815888028588288602888088937640288808842888640888428889029571465389328895838963898643898438981465882886884638988174632088893288963898463892886887643898438984638988529714635889389688643898438981463893898438982914763088938963893897688874638938968843898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3414528.mids PN4.CrossLeaf.Archive.CrossStrict3414528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3414528.numeric) 147 109) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3414784.mids PN4.CrossLeaf.Archive.CrossStrict3414784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3414784.numeric) 0 246))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 111 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7563
namespace PN4.BankArchive.Chunk7564
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8236687; DFS class starts [3415030, 659640, 43731]; lengths [0, 1, 0]. -/
def input : Box := [(8192,12288),(0,5120),(4096,8192),(7680,10240),(-4096,0),(12288,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323629831540189476255761426787414794739115009670704553984
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 184 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7564
namespace PN4.BankArchive.Chunk7565
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8236688; DFS class starts [3415030, 659641, 43731]; lengths [166, 121, 0]. -/
def input : Box := [(8192,12288),(0,5120),(4096,8192),(5120,10240),(-4096,0),(12288,16384),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839318434693204155979995479066878667171721055182540134294773760
private noncomputable def shape : Shape := (BankGlue.unpackShape 573 0x314529067531488288913462989894328893895318893142988288975819831889675413893893894138932989318895318894138938919857887199389290671346508808858856996899436258808858893628899134528808928588943208958993298971369993893148999674135608890999360598598991305898930889413569909893295899135889328893179899529067435889843588987986473893897884880296473188931989378894799829647318891389873898438984295061735828892583895883788917883896173584989438938937889179990617342882889324884899372888917389938961743288938943289938937889193892950617488878818961478887881880614788878819861478884881889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3414784.mids PN4.CrossLeaf.Archive.CrossStrict3414784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3414784.numeric) 246 10) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3415040.mids PN4.CrossLeaf.Archive.CrossStrict3415040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3415040.numeric) 0 156))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 185 121)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7565
namespace PN4.BankArchive.Chunk7566
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8237261; DFS class starts [3415196, 659762, 43731]; lengths [147, 137, 0]. -/
def input : Box := [(8192,12288),(0,5120),(4096,8192),(5120,10240),(-4096,0),(12288,16384),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746359426066061746888340294629763472556659585088787310562009088
private noncomputable def shape : Shape := (BankGlue.unpackShape 567 0x316450297634518817999581989354984198198939929745318893168968893158858893489902973146725980898275999708886728892884627897098929799628828893418918892974136709289999630789893298913670889896389389399502974368898829743188988029743168868893894882974318898842950763591989997631989990763142989298999761349994399899295076488997689907643898997641988996429507164328892882459884883288912988714358689935889328899071463288923893996288288328891288871346088868893488914888295071468888871488880714688848887143898488842950671288999761498899076198997614399889929507689976899076899768999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3415040.mids PN4.CrossLeaf.Archive.CrossStrict3415040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3415040.numeric) 156 100) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3415296.mids PN4.CrossLeaf.Archive.CrossStrict3415296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3415296.numeric) 0 47))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 306 137)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7566
namespace PN4.BankArchive.Chunk7567
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8237829; DFS class starts [3415343, 659899, 43731]; lengths [0, 1, 0]. -/
def input : Box := [(12288,16384),(0,5120),(0,4096),(5120,10240),(-8192,0),(8192,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711026303944454376634266720252591095916807735725550235648
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 443 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7567
namespace PN4.BankArchive.Chunk7568
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8237831; DFS class starts [3415343, 659900, 43731]; lengths [304, 161, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(5120,10240),(-8192,0),(8192,12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546318707445482786828894529881307063780625415767460467994624
private noncomputable def shape : Shape := (BankGlue.unpackShape 929 0x47613540295867888296880295788768882978804295673188938973898673148808893188973488938929765318893108808895389318895618886108838918389429673895885838929706389838905838989350294765888588716883891884297882971888042931765888588768889291736588893588937688894291378893892913788938991354290882906888042965838982965873898842965888296389893529408806888029463188986138938938929463898618889316542908802982980429758688829758188842978829788542908829088042976899297699942982985629048848829408808860294715888871389882947887882904768997689948897631450297688829788029765188130889389584188856886138983892970638988018885029788298029746588884389829748884052971881882917365888935889736889389529718882917389838905297882971488389188529829188931452906888029658788829688529088029688298429506888061788389188618882950880618888931645029829802975838982978850298298029829845290880297689929852908802982986452908802971888297880529829852982984295088076899829580889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3415296.mids PN4.CrossLeaf.Archive.CrossStrict3415296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3415296.numeric) 47 209) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3415552.mids PN4.CrossLeaf.Archive.CrossStrict3415552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3415552.numeric) 0 95))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 444 161)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7568
namespace PN4.BankArchive.Chunk7569
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8238762; DFS class starts [3415647, 660061, 43731]; lengths [657, 191, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(0,4736),(0,2368)]
private def inputKey : Nat := 33132357879178824454257783808404585986199956382361421742650330320049746767872
private noncomputable def shape : Shape := (BankGlue.unpackShape 1695 0x613029546730154828842882838088548848283881584885848893150488804828880548848858895371488488180889307148288488148848817887889760315284882408808840358858688803588587888528488248841388813888931582848858288903154882848852882848893158858890615328893248848893584828895138938913288934889316588588658889403167425895388925038989503481886487884883889452889528708889475288958972589563888952889674258958925389953818894589528897458952889458952889931764288285894288285896482858948589764288288428828864858948890761324503898029389850297888029389854031788788761881881688838788031788788761881881688838788403128788812876888728883818803178878871286882881288288381889324501888188501888188541380788881038788884138078888103878888913254884688854603888860388884603818888601388888932548848854188188418818891632458788587885470388887038888470388887038888935248848824884768997689993624588588548841887885428828842882889731625885488488258858488624885488488285889163248858488935288288936248858858488929540376188588168889318890731688688931688893188940317628886887688688931788890317628886288876886889317887889930542913760485888580880568868858893760888058889291370658148885886880568868858893706888058889294130764815898485896485894858976488488488930768868878891307612488588588548812888645881588845885887628886488893706888068889295413078889389130788893894130788893891307888938993105429653481889341881088088951991992967531889031889389538901389389389593992946314078880758997880478975899487899139996017352882989359997359289935899173588935889378893199952946038938918860389882946031488893890986013893891880389805429613584889389318892961375885889378891992941630487898938963893891630788788996308899542931889291638983892941638993891638983899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3415552.mids PN4.CrossLeaf.Archive.CrossStrict3415552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3415552.numeric) 95 161) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3415808.mids PN4.CrossLeaf.Archive.CrossStrict3415808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3415808.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3416064.mids PN4.CrossLeaf.Archive.CrossStrict3416064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3416064.numeric) 0 240)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 605 191)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7569
namespace PN4.BankArchive.Chunk7570
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8240457; DFS class starts [3416304, 660252, 43731]; lengths [137, 123, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746359426066061655543094164873422920880011557929058059740540928
private noncomputable def shape : Shape := (BankGlue.unpackShape 519 0x316052947561838938916038980883068889581887153890638938968835806888915888294710634858993589936889306488498589910399830989710362488588588936288893064588896889138930989529470389887018888294701389389389088701389389188188054297658188968929765839999429763158999963999297699954297688829768982947608896897601898990652947135889389138987130588893891389842971306888930889138939929713068889308891938952947613999997163899389929471968997163999638999654297138988297138988429713893891882971389389188529471888718884297168989291768997899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3416064.mids PN4.CrossLeaf.Archive.CrossStrict3416064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3416064.numeric) 240 16) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3416320.mids PN4.CrossLeaf.Archive.CrossStrict3416320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3416320.numeric) 0 121))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 796 123)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7570
namespace PN4.BankArchive.Chunk7571
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8240976; DFS class starts [3416441, 660375, 43731]; lengths [453, 197, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(5120,10240),(-4096,0),(12288,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711032290255162277809194590714564083509453533961760305152
private noncomputable def shape : Shape := (BankGlue.unpackShape 1299 0x761340295760415389328078889358288913582889358891435889389348894051389389132889389318890318891389840613588935889138938916389389368896013893891881389088706412350880889350743888488788074188841888788932588510888103888891328588932858894132588568860888932588588913285889328896142389358892838934288894132889328891389389401623588935878893285889362858858891628389389368891063288938962883890638938938929507631889318891468883897389188071628389488368891428389288348897168838914883890295476130889038983188963893897638983894760138938913898130889088130889068887613898389188295740688884887406888088408889304295137604588880488806488488893760888088917306428884588864888930468884889370688808892951476389838978873893891746389884389874389848842951378893891307888938929517389878817488878893140529674580188838941389389389439982964130758887889703898038987138908813898431899389295607888860413898188188048880529647888829647389188788488295688648884052961378893891498829617438984389837889148892951638996891608886880295618886148888295688688913460295741358893893188918874103688938930889103898389194992957018888701488389188188052976188992976194989952976888297618889602957438988741888829578878805297892976888529829893406529713893891882971348893891882957699971648888188629571888713898829578817888602957188871888295880295789788295889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3416320.mids PN4.CrossLeaf.Archive.CrossStrict3416320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3416320.numeric) 121 135) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3416576.mids PN4.CrossLeaf.Archive.CrossStrict3416576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3416576.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3416832.mids PN4.CrossLeaf.Archive.CrossStrict3416832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3416832.numeric) 0 62)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 919 197)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7571
namespace PN4.BankArchive.Chunk7572
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8242280; DFS class starts [3416894, 660572, 43731]; lengths [758, 250, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(0,5120),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052210959122231236364162078241946023273553446592512
private noncomputable def shape : Shape := (BankGlue.unpackShape 2015 0x54136704295838852938829845298298529829805248848188428388283885428828842882887042588588258858388425885885288288024583885884583885838842588588528828860742958188295818842951881688829518816888745298298295884529829829588704529188291788829518838945298298295880452918829138938952918829138938945291882913898295188138983670294588588429829588204588588548884058880588588720458858848588405888058858820458858845885884058858805885886704295882958842985298298042958829581894298529829870429588295818942958852982980429581892951891894295882958831670529488294885294882948850428828824884880248848828488705248848824884885428828842882880542882884283882885428828842882886705294882948854298298429829850248848824884880248848828488705248848824884885428828828488520488488408808802488488248848861702945818858829548848804295868829588294588588705294884298298542982984298802945868858854298298429881702945838958829548848804295188389295838929451881389858188705294884298298542982984298298029541891894189189542918829829488431607452982985298298542882838842882887452988529885428828848870452838828388528388283884528828852882880542388388238838842388388238838854283882884288288670429588295884298298024588588458858842885887024588588458858824884882045885885488804588588485881607452938929389529389293894529168882938952968389296838974529829852982985294868829486887045291389389293188929531889318894529389293892953893890452913688938929316888929531688893168889294513898389513898389607429588295189842958829518938974298295884295885298298704295838929518938942958829588029451891389951389938942958829588361705429829842982985429829848805428828842882885284884887029548848854298848802548848854884885288288170542882884288288542882884288288054238838828388423883882838852488488428828870254884884588588248848802548848845885882548885488488617029543898438982954884880294568389683895688688295468884887029548848854298842988029546888468885429884298817029453893895389389295488438980429531889316888929538931889294513898389518838907295438984389829543893894389389742958858852948829488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3416832.mids PN4.CrossLeaf.Archive.CrossStrict3416832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3416832.numeric) 62 194) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3417088.mids PN4.CrossLeaf.Archive.CrossStrict3417088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3417088.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3417344.mids PN4.CrossLeaf.Archive.CrossStrict3417344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3417344.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3417600.mids PN4.CrossLeaf.Archive.CrossStrict3417600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3417600.numeric) 0 52))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1116 250)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7572
namespace PN4.BankArchive.Chunk7573
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8244296; DFS class starts [3417652, 660822, 43731]; lengths [628, 8, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(4096,8192),(0,5120),(-8192,-4096),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052119615269898054931779299775616260831838870724608
private noncomputable def shape : Shape := (BankGlue.unpackShape 1271 0x51364270588588058858870880882705188858805885887058858805885887420588588088205838858850880882405885880581885884058858805885886427058188588058138885818870588588058858872051881388851881880581885818820518816888518818805188168885818874205813888581880588588205138881387888518818805188138885188138884250188188013848881388850880138881388820513888138688388518813888501881880138881388836247088088705888508884788758858824708808870588588508808847887588588627408805885884088058858847887088088247058858805885887058858805818958847088088750880885088088136470258882882058858805888702588588258858820588588058858874205885880588820538838858805885882405388388583880538838853883884058858805885886702451388838189513988381884518838851388813898425388388588251883885188388204513888381885138698838168884518838851883884051881388858188051388813888518818874205138788831881798853883878805188138885188388205138788388318817888538188381880513888138788851388813888204513688648878838813688678878838851368862887883868813688678878288386884513868881386878838851386883881386883884051382888138268888513868881386888051386888138682888513868881386888362740880884088088478870880882740880884088058887480884808862704588588485880458858848588470880887088058882740588588058858840588588051891895887408805885884058880588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3417600.mids PN4.CrossLeaf.Archive.CrossStrict3417600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3417600.numeric) 52 204) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3417856.mids PN4.CrossLeaf.Archive.CrossStrict3417856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3417856.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3418112.mids PN4.CrossLeaf.Archive.CrossStrict3418112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3418112.numeric) 0 168)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1366 8)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7573
namespace PN4.BankArchive.Chunk7574
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8245567; DFS class starts [3418280, 660830, 43731]; lengths [666, 13, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(4096,8192),(0,5120),(-4096,0),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052210960516027811272330976423643420561089960632320
private noncomputable def shape : Shape := (BankGlue.unpackShape 1357 0x5136705241888418818824388848852488488248848825041888488041888488045885885488488742053883885885018880885028188288028828825401881880188804188188488450880880581885886702541881884188188451881885188188254884188854188188418880245188168885868854188841688818824581885884581885887025418884138881884518813888518818852418884188188241888413888188205413888188413868838813888451881388851881880451388813868885188138885418818841388818836725408808804884884508808850880882540880880488488458850880887254088088408808845088850880882540880884088088450888508808867204518918958854884880458858854884882045885885488488045885884588588720541891894885488488450880885018980882045189189518918954188188488045885885488488136750248848824884880248848824884880524884882488488524884882488488720548848845885880458858845885882054388388438838854884880458858854884886702541881884388854138881884188825418884885418884188802541688868846838868854169881884138881882541888468885418884188870254138881884138788813888541388818841388818825418884381881885413888188413888188024513868788388136886878838851386883881386883885413868881388841386888138688824513868881386888513888138885413888138884138688813888367205488488488048848820458858858804884882704588588488045885884858874088088408808867205488488458858804588588488204588588548848804588588488270548848845885880451891895189854884887045885884588588045885884588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3418112.mids PN4.CrossLeaf.Archive.CrossStrict3418112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3418112.numeric) 168 88) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3418368.mids PN4.CrossLeaf.Archive.CrossStrict3418368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3418368.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3418624.mids PN4.CrossLeaf.Archive.CrossStrict3418624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3418624.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3418880.mids PN4.CrossLeaf.Archive.CrossStrict3418880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3418880.numeric) 0 66))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1374 13)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7574
namespace PN4.BankArchive.Chunk7575
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8246925; DFS class starts [3418946, 660843, 43731]; lengths [559, 30, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,8192),(0,5120),(-8192,-4096),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052119615269898054931779299700058397105924815745024
private noncomputable def shape : Shape := (BankGlue.unpackShape 1177 0x2516370458858845885880542882884885488488074588529885482982948874588588529829873045885288845885880429588295884588588304258858852882885428828842882880429588295885429829842982986304729828875885887488548880745885884588588748858837042885288845885880428852882884288528887045885884858804529885298298458858863107458858854884887488588074829848588748848810745885882945885887488548848807485884858874884881370458858848588054288288428828845885887045298298295884588298029451883895188389294588588370428828848802488488428828870429829848804295885884588851367450880880528828858804258882588588548848874028858805288288588420588588588205885880588588670425885885288288458858804258858825885885482884887402588588588052882818852882880425818858188251881885188188425885885288288364278878820788588578887420888258858824588588485886042788788728828874858824888742088588025885885882045885884884088058883167042882884880428828848288740288802588828804258858825885884288258886204887880488872480884882048848848816704258858825885884588588042588588258858842882887042588588258851883884588528828804251388838188513888138882513888138885138881388842588588258858860274884887488488748828870248848842882880245885884882488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3418880.mids PN4.CrossLeaf.Archive.CrossStrict3418880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3418880.numeric) 66 190) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3419136.mids PN4.CrossLeaf.Archive.CrossStrict3419136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3419136.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3419392.mids PN4.CrossLeaf.Archive.CrossStrict3419392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3419392.numeric) 0 113)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1387 30)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7575
namespace PN4.BankArchive.Chunk7576
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8248102; DFS class starts [3419505, 660873, 43731]; lengths [581, 30, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,8192),(0,5120),(-4096,0),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052210960516027811272330976348085556835175905652736
private noncomputable def shape : Shape := (BankGlue.unpackShape 1221 0x526137054829848854884885024884884880288807295488829548848875298298529829837054829848854884880524884882885488288075482984885488488754888548881370542882884885488488504288288428828804288288488702954884885294882980295488488529488298370542882884885488488502488488248848802848828807542982984885429829848875488488548848813607524884882488488524884882488488572882887288288705428828824884885248848828802548848854884882548848854888607524884882488488254884885488488752882885288288075248841888248841888254188841888541881884188875248848828488524884882488488637025488854888528828820548885880588870254888548885288288025885882588588325704888048880788788570488804888078878807254884885488488254884885488488752882882548885882613705488488488052884885880729588295488872982958837045885884880548848858807458858854882987488588137045885884588588052848828488548828807294588588295488488729488295883074288288528828874885288807458858852982987488588136072488588528828872488588258887024588588458858824884880254884885488488258858860725488488548848825488488548848872488588258858870245885885418884188824588854884880245188188588451881885882548848854884883607248882588827887882074884887880748848878860724884882588488728828802748854884887488588724884882588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3419392.mids PN4.CrossLeaf.Archive.CrossStrict3419392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3419392.numeric) 113 143) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3419648.mids PN4.CrossLeaf.Archive.CrossStrict3419648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3419648.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3419904.mids PN4.CrossLeaf.Archive.CrossStrict3419904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3419904.numeric) 0 182)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1417 30)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7576
namespace PN4.BankArchive.Chunk7577
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8249325; DFS class starts [3420086, 660903, 43731]; lengths [721, 163, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(0,5120),(-8192,0),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899558712873338161070445280994779761220749573434138624
private noncomputable def shape : Shape := (BankGlue.unpackShape 1767 0x541763520488488408808802488488428828804295818852982968188429588295883204583885388388548848840583885880538838851881880542917888291788842913893892913788938945291882913898295188168886329548848802948588294883254088088048848840588588508808802954884188188295488488673254808804888458858802945885884298298329488290488873254088088048848840588588508808829405818958805189138995883254808804888458858829045885884886713502488488248848802488488488045298296882958842958829588352048848840880880248848828802945885885298298132905885880295884298588329458808802948829817352043888488403881880788788024388843883882488418880452971888291738987885297882968188429578816888295688688325048848804884880458858854884880295488478878842958829588732504788788488048848854088078880488488029457881788957887885294188829488325408808804888540880880488802945885882958488413670524884884288288548848805298298529887052438838843818838188423883818823868838188542882838842882880524884882488488524884884288288670452916888296838952968188296838952948829488045298298529829852982987045291368893892931688892951368893893168889294513898138938951389389318890452917888291788852917888291738988529418818829418818836702548884885288288295887205488488548848804588588548848825088088508808867042958829588458858802948848588702945138991389951389913899429588295188188029458858829548848863710542882884288288528828805248848828488528828810529848858805298298588710294568188683895868829458858802945885885298488105429882948854882980294885883170524388388438188388423883818823883885428388288248848805248848824884885284884887025488488548848852488488248848802548885488488528828817042951368893893168889295638913898316888929451683898318895681886878805429718882978842971888297389854298298294788870295413899189438938952948842982980295488488529488298)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3419904.mids PN4.CrossLeaf.Archive.CrossStrict3419904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3419904.numeric) 182 74) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3420160.mids PN4.CrossLeaf.Archive.CrossStrict3420160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3420160.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3420416.mids PN4.CrossLeaf.Archive.CrossStrict3420416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3420416.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3420672.mids PN4.CrossLeaf.Archive.CrossStrict3420672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3420672.numeric) 0 135))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1447 163)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7577
namespace PN4.BankArchive.Chunk7578
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8251092; DFS class starts [3420807, 661066, 43731]; lengths [938, 8, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(4096,8192),(0,5120),(-8192,0),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899558712873338161070445285946615476225996587354054656
private noncomputable def shape : Shape := (BankGlue.unpackShape 1891 0x4513762405885885088088408808824058858805818858845808850880886248588488245885808845885887624058188588058188588450880880581885882450188188013878881388850178881788801387688838813878884501888013888138885018818801387888138788862048858804885882540880880418818848854808840880883762485884882458858848588624888248886724088088480882488872405885880588588408805885882408808848088136725408808804884884588508808825488088584887240518838858805188381885188388405885880588588254088088048848845885886720451688816888516888168388845188688518868840518818858188051881388851881882045885885488488045885884887204513688687883881368868788386885137887688688387881368867887288838788451386888138688388513868838813868838840513868881386888513868881386888051387888138768888513868881386888204517888138885178881388845188188518818840518818858188051881885188188367248088488258887240885884858825884886720485884884088088204888488724058189588051891895884088058858820458858848845880885176320458858854884880458885882054884688845885880548848854884883240581885818805818858840588588058858820541788878841738887881768887884578817888578817888054788788417888178885478884178881788863204885880882058848805885883204588588584880588588205488418885488488058488584887632458858845880882045885884880488488324508808850880884588088204581895885488488045885885488488632488820880883204885880882048848804888137602548848854884885248882882054188188438188388541888438880458188581885488488620588588058882054884885488488058488588760245681886818856886885418884188188245688688588548841888204513788768868838788136886788788387885138788388136886878838845138688388138688388516888168880451387888138788851738888138788845138788813878885178881388862045885884588805848848820451788817888578871888451881885880451881885884581885883762048858804888204588588548884088088620880882048858808876204588588588048848820451891895189189548848804588588458858862048880882045885885880488588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3420672.mids PN4.CrossLeaf.Archive.CrossStrict3420672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3420672.numeric) 135 121) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3420928.mids PN4.CrossLeaf.Archive.CrossStrict3420928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3420928.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3421184.mids PN4.CrossLeaf.Archive.CrossStrict3421184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3421184.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3421440.mids PN4.CrossLeaf.Archive.CrossStrict3421440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3421440.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3421696.mids PN4.CrossLeaf.Archive.CrossStrict3421696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3421696.numeric) 0 49)))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1610 8)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7578
namespace PN4.BankArchive.Chunk7579
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8252983; DFS class starts [3421745, 661074, 43731]; lengths [885, 67, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,8192),(0,5120),(-8192,0),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899558712873338161070445285946539918362270673299075072
private noncomputable def shape : Shape := (BankGlue.unpackShape 1903 0x2541673502848828804882880529488294885298298352908802988052984885887305248848824884885248848828488054298291882948188529488294883520488488048880284882880529488429829852984886735028828802888054884885883529829802988732504888088548088088042958852982985488488325088088508808802958852988671350428828828804888054298829854882983502882880288805298858813502982980880458885883502988088058881735024884882488488042882884288288054298298294688854298298294883502488488248848802884880452982985298854884887350248848824884880284882880529488294885298488352048880880288288052982985298846137504888088508808870295488488295880529829858873058858805888358805888137054288288428828854884885028848804884887029541881884188688295488488029548848829488730258858828588054298298488548883528808805298488588671305288858802958829588305888058881305888029488298308808817305428828828488548848802945688688588294588830548848854888042958829842982987305288288528880548848854884883058858805488858854167320485885880488588024588588485882588488320588808820588808873204588588548848840880588802458188518818845818858188245885884588588320488588048882054884884880584885886732048885882048880883288288732548808854888204858858804885883208882048880881763025885882588588024588848825884883205488488548848805488488588024518818858845818858824588588458858863208808820880883205885880882045888488048848876320588808802588828832054888588058882054884885880588588632088828832088820880884136702588488258882088088702458858845885882485884882058858805888670254884884588588258848802588488288702451881388851881388845188138885138881388824588588458858802458858854884882488488637208882887024888288288372048880882088872045885884880488488205888088167305288288288042588588588428858830288588024884884887302548848854884882588588024518816888518818845138881388851881884258858825885883025885882588802458858845888428828876302888025888288320588808802548848858825884886328802888320888025888288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3421696.mids PN4.CrossLeaf.Archive.CrossStrict3421696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3421696.numeric) 49 207) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3421952.mids PN4.CrossLeaf.Archive.CrossStrict3421952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3421952.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3422208.mids PN4.CrossLeaf.Archive.CrossStrict3422208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3422208.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3422464.mids PN4.CrossLeaf.Archive.CrossStrict3422464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3422464.numeric) 0 166))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1618 67)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7579
namespace PN4.BankArchive.Chunk7580
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8254889; DFS class starts [3422630, 661141, 43731]; lengths [704, 198, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(0,5120),(-8192,0),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797442540160677847673569784167611566813425652752384
private noncomputable def shape : Shape := (BankGlue.unpackShape 1803 0x453617024588588458858842882858820458858845885884058388588058388588720458858848840588805885882045885884588588405888058858871294088088294088088120548848845885884508808850880882058858840885886170452982978688529829678884529829829588054296188829638984291389389293188945291882913898295389138987402958829802958852982980294581895818942958829588714058298588058298588429088290881452908802968829852908802968829829405888058858831760245885884588583884285882858802945885882948588602543883884838845388388538838842588588528828802458858845885882458858845885886720458858848840588805888205488488548880458858848588729408808820588588048848817604295781389878389529318892931889452978829788295788788054298298429798296894529829852982986045291378893892913788938952931688892931788892945138981389851389838905294613898861888294163898816389885429188291882941881886702945818953893894295882958802945138991389951389913899294588588702945885882948802945885882945885885631704258858852882885428828842882885204884884083880880248843888428828875204884884088088024884882848825048848804884885408808804884881729045868858854884880452968829318892956886389829543891884138981887052948842982985429829829488029543896884389688529488294883174290885298298250488488048884058858850880887529488290882504884880885488088172954880488842950880688850298298029829875429829804884885290488488294088088136702458858845885884528828852882880254884388845388388538838854288288248848870529488294885298488024588588548848825488488548848867042953893892956881688829458389588042953168889316888929513893891389389294513898138985188188704529829852982982945885880452961888296188852968829688429518818829588367025488488458858825884880254884884588588258854888729058848820488588058858867029453891895884295885298298029451891389951891894295885298298704295882984298588042958829588429588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3422464.mids PN4.CrossLeaf.Archive.CrossStrict3422464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3422464.numeric) 166 90) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3422720.mids PN4.CrossLeaf.Archive.CrossStrict3422720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3422720.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3422976.mids PN4.CrossLeaf.Archive.CrossStrict3422976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3422976.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3423232.mids PN4.CrossLeaf.Archive.CrossStrict3423232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3423232.numeric) 0 102))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1685 198)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7580
namespace PN4.BankArchive.Chunk7581
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8256692; DFS class starts [3423334, 661339, 43731]; lengths [452, 79, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(0,5120),(-8192,0),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797442540160677847673569784167611566813425921191936
private noncomputable def shape : Shape := (BankGlue.unpackShape 1061 0x45731640288588052888588408802985886402888028858842985298298160429829588429858840880588588604588588485884088058858813640258858828588052882885288288420880882508880588588604295882958845298298529829840529829858805298298529829836204858848840885088824088588408858860429852982984588588042985298845885887316042882884858804298298488602488488488029848816042958829588482980458829848298604298298488048298488136042858852888428858802488458858842882886029458858188294588588029458858829488360248848828488205888048886042958858845885880294885885173654028880288288048848854298298408808860295488488529488298542908829802982983650428828842882880428828848852408808840880880284882886052948829488529488294885029488294880294882983675042882884880488488520488488048848802882887542982982908852048880488820880886705429829848854884880542982984885488298750488488048885029488298048848817360458858845885880429858848860294588588294880294882958836054288828854882880528828852884886029458858829588029458858829488367024884884880258858858870298298025885885886705488488588054884885887058858804588588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3423232.mids PN4.CrossLeaf.Archive.CrossStrict3423232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3423232.numeric) 102 154) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3423488.mids PN4.CrossLeaf.Archive.CrossStrict3423488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3423488.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3423744.mids PN4.CrossLeaf.Archive.CrossStrict3423744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3423744.numeric) 0 42)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1883 79)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7581
namespace PN4.BankArchive.Chunk7582
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8257754; DFS class starts [3423786, 661418, 43731]; lengths [819, 5, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(4096,8192),(0,5120),(-8192,-4096),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797351196308344666241187005701281804371711345319936
private noncomputable def shape : Shape := (BankGlue.unpackShape 1647 0x053167420588808820588588058858824058858805838858840880588588742088820888245808858088458858862745885884588588748588485882748588485887488488167425088078885088088205688386885838850880138883882450188388013868881388850386883880138688388138688845088013888138885018838801386888138887425808858825808858088245088088508806888458088508808867420885882508808850880882405885880588588408850880887420888258858824588588408858813762405885880588588408805885882405888058884088088624051883885880538838858840588588058858824058858805885884088580887642051783888178388857887880518817888581882051387983881387883885381883818805138881388851388813888240587985880581885884508808850880886240513788768868838813788768868838788513878881387883880513688678878838688136886788788386885138788388138788388405138788813878885138788813878880513862888813867888851386888138788824501688813888013868981388850168881688801638888138884501888013888188501881880168881388836274088088408808874884808827488408808874884886724058858805885884088058882405885880518918958840880588588724088088485882405885880588588408808853176420885880258885884288208886420588808820588588058882408808848088764288258858824884886245885884858824858848817640285885880258858852882884208808820880886420583885880588588025188188581882588588420588858088205885880588876420885885208882884288258858862408805888458808824088588458858831764208808802882884288208808862045885884884088058882408805888408808872648848848688260488848864884881760425885882588588428828588402882880258858828860245188138885138881388845188138885138881388842588588258858802458188581884588581882458858845885887620488488408808824808848862045885884880488488204884880488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3423744.mids PN4.CrossLeaf.Archive.CrossStrict3423744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3423744.numeric) 42 214) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3424000.mids PN4.CrossLeaf.Archive.CrossStrict3424000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3424000.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3424256.mids PN4.CrossLeaf.Archive.CrossStrict3424256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3424256.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3424512.mids PN4.CrossLeaf.Archive.CrossStrict3424512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3424512.numeric) 0 93))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1962 5)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7582
namespace PN4.BankArchive.Chunk7583
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 8259401; DFS class starts [3424605, 661423, 43731]; lengths [843, 3, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(4096,8192),(0,5120),(-4096,0),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797442541554474422581738682349308964100962435227648
private noncomputable def shape : Shape := (BankGlue.unpackShape 1691 0x05316742058858850880882508808850880882405838858850880884058858805885887240885884088588245808858845880886275408808840880885408808840880887458850888458850888275488488548848875488854888167024568838688586884568813888568818854238838828388243888418818820543868868841386883881688854188188413888188045388138885688138885418818841388818872450880885088088405885885088088205488488548848850488488048848862754088088048848854088018980488488754088088408808854088088048848872548808854884882540880880885488488136720458858845885884058858805885882045188388581884588588045885884588588720458884884088088250488488048848854884088867204513888138788851881388845188138885818805413888188413888188541388818841388818820451368867888388136886788788388513868838813868838845138688813868885138881388804513868881386888513888138688845138688813868885138881388872045885884588588054884885488488245061888188016888188056886885884508801881880588588362704884880458858848874088088408808827048880488588748848867205488488548848805488488548882054189841898548848804588588548848872058858854880882405888088508848851367504288288248848802488488288205488488548848805488488588724588588548848825408808804888048858867052488488248848852488488288025418884188845818858825488488548848875240880880488802882882054884885488488045885884858836275048880885048880885708808870880882754880885088088750888508886750248848828802488828820548848858805488858827504888088504884880887508808850880881376024588848824884882048848804888602548848845885882588588204588858804885887602458858854884882488588024588858825885886024518818858845188188588245885884588588024588588458858824588845888367204888088205888088720880882088088670258858825888025885882588872058880882048848804888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3424512.mids PN4.CrossLeaf.Archive.CrossStrict3424512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3424512.numeric) 93 163) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3424768.mids PN4.CrossLeaf.Archive.CrossStrict3424768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3424768.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3425024.mids PN4.CrossLeaf.Archive.CrossStrict3425024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3425024.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3425280.mids PN4.CrossLeaf.Archive.CrossStrict3425280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3425280.numeric) 0 168))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00322.records PN4.Certificate.Domain.DomainBlock00322.all_ok 1967 3)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk7583
