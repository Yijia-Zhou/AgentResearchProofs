import CrossFrames3067904
import CrossFrames3069952
import CrossFrames3072000
import CrossFrames3074048
import CrossFrames3076096
import CrossFrames3078144
import CrossFrames3080192
import DomainBlock00287
import DomainBlock00288
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData034
import PN4.LocalCapData035
namespace PN4.BankArchive.Chunk6752
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7388409; DFS class starts [3069778, 588647, 35830]; lengths [186, 15, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(5120,7680),(-2048,0),(0,2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754950495867992234233916618574891444997705722852368013346816
private noncomputable def shape : Shape := (BankGlue.unpackShape 401 0x27610354288288482885427887882038788806788884288288354888548848830548288488588054288288482885488810354888542882884883588588035488854888538881603485288845885288835884858805348948938853888630485888048588488503888088671035482884885427889206788889428928935488854884880354884885428928948853848838810534884828938488538488388054838848854888170534884289289382895388850348948938803888705348848838853888504898088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3069696.mids PN4.CrossLeaf.Archive.CrossStrict3069696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3069696.numeric) 82 174) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3069952.mids PN4.CrossLeaf.Archive.CrossStrict3069952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3069952.numeric) 0 12))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 871 15)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6752
namespace PN4.BankArchive.Chunk6753
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7388810; DFS class starts [3069964, 588662, 35830]; lengths [250, 20, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,7680),(-4096,0),(2048,4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755146658290378420564577376021431248803165349695096065376256
private noncomputable def shape : Shape := (BankGlue.unpackShape 539 0x40276154388308808848388548388815483888548881648588868871654388308808848388548388865483888548881648588588648882761384883881886188876154808885881588861881880267153042882884828804278878826578888657888842882883048880488853409809840980983488488153480884802888388534884809838875130880488830980981388851384883881886715304288288488042788926588894289289308804888534098098409809834884881543883088088483885483809848875130880488830980981388851480984881882671503848838838853808881503888853888751088885188867150382898088503888815038888508887510888851888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3069952.mids PN4.CrossLeaf.Archive.CrossStrict3069952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3069952.numeric) 12 244) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3070208.mids PN4.CrossLeaf.Archive.CrossStrict3070208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3070208.numeric) 0 6))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 886 20)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6753
namespace PN4.BankArchive.Chunk6754
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7389351; DFS class starts [3070214, 588682, 35830]; lengths [280, 64, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(7680,10240),(-4096,-2048),(0,2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754950495867946561610865032887397551868937885297817784696832
private noncomputable def shape : Shape := (BankGlue.unpackShape 687 0x027146530788807888308808853088088388653072481386883884816886882882748088874818880724816886884816588868828488724808848018882883072486884868828872888072486884868828872888530726488964889288278878807264889648588928872888307888072888846538098388538886530928809728883098092885309809288309809841658858868816530880883808853098098388653883885388871463502898088953088938965302748168888927488899302748889289953027689892899302898946358895389389653209899320989953209899309894163895886881653088930889530989389653893895389827416038880588860880886103528885788838803588588388105388858805388884168886105888088108858871640389803528989389405888053898588640389805389389588458850389884168868816308895886588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3070208.mids PN4.CrossLeaf.Archive.CrossStrict3070208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3070208.numeric) 6 250) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3070464.mids PN4.CrossLeaf.Archive.CrossStrict3070464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3070464.numeric) 0 30))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 906 64)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6754
namespace PN4.BankArchive.Chunk6755
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7390045; DFS class starts [3070494, 588746, 35830]; lengths [397, 62, 18]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,10240),(-2048,-1024),(0,1024),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359658714923996494983134964806460739286966221506039682973696
private noncomputable def shape : Shape := (BankGlue.unpackShape 953 0x3027413608858865088850888368865885881365028880288850288886502748a87a8287880287882885027887488828808836509885098865092880985098841388388136588588560888688368865888741635885088853808886385885388816350728888078885072a48a4828872888072888728885307888072488882883808863509885091890985380983884158881653878838853888538688688274013883881880136886588838688168838840880138838818874106888068880163858853888638858816886884188106888068880274165073888388078885038880886509809850988165037a2887a48a32748887a8728a4880372488a28872488a837288872888503724868948a2887248a48a48288328788728880378878838865093288728880938850932888098415688858816507388978870888509885670988709886887416503893890738988503893890886538978850988165037a2899372a928990372a9289937289895032748a899327889903788938965093289909389509328990984156888588156703898809867088885673898709886882740168868818806153288838853888153888588618818840880168868868874016886881880165389389538986538985886188188408801688688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3070464.mids PN4.CrossLeaf.Archive.CrossStrict3070464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3070464.numeric) 30 226) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3070720.mids PN4.CrossLeaf.Archive.CrossStrict3070720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3070720.numeric) 0 171))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 970 62)
private noncomputable def capPart : Key.Checked := (Key.append (Key.cap PN4.Local.CapBoxData.block34 PN4.Local.CapBoxData.ok34 1014 10) (Key.cap PN4.Local.CapBoxData.block35 PN4.Local.CapBoxData.ok35 0 8))
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6755
namespace PN4.BankArchive.Chunk6756
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7390999; DFS class starts [3070891, 588808, 35848]; lengths [422, 140, 84]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,8960),(-1024,0),(0,1024),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359658714924019331294660757751619733869608492403051053727744
private noncomputable def shape : Shape := (BankGlue.unpackShape 1291 0x027631540238aa2388387880a238aa402388738a8287880238aa2388385a8540928809281388940980928815a402aa275a887a5880a2aa54092178891a90921a9a40928189092158891a9135042388638a92638896a9428828638890428828848850426a9aa42678886a78826a9a0426896a926a9a42882868835409809288094885409281890926189916a994098092881634502888088502738897a928738890287892884507a92878807288978850a27a9a027a9a27887a853409894092889348098409809836450988509288098548948864509288098509278971899092885409894809871635402a7a4882738a8738880a2a3088a402738a8738882788802a5a6882538a8568885a40a27a58875a88a53042638a96788926a96a9426888263889689042aaa426a867a882aa30468965288894880462a896a9462888628886354091288909123888940980912889540912a7889092a1a9409218980921a91588953409809168994092189809216a99168993094880948688164350728898088507a97288807288978835072aa9723888907288978850a7a907a972a588288534098940972888934809840980986435098850978809835091890985092178991789909728885438098934884809827063154288288488548848815428078882038a80a8428828058885428828188482883154888588154288288488548886135885488838588318815888016348588458852878985384893883648886485885489861384883885188870613542882884885420788808820a80a8428820688883548848854188218884828815348842882883848853848838861358854888385881538885880163485884588572889853848938863488485885384898613848838815888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3070720.mids PN4.CrossLeaf.Archive.CrossStrict3070720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3070720.numeric) 171 85) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3070976.mids PN4.CrossLeaf.Archive.CrossStrict3070976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3070976.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3071232.mids PN4.CrossLeaf.Archive.CrossStrict3071232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3071232.numeric) 0 81)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 1032 140)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block35 PN4.Local.CapBoxData.ok35 8 84)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6756
namespace PN4.BankArchive.Chunk6757
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7392290; DFS class starts [3071313, 588948, 35932]; lengths [266, 178, 99]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(8960,10240),(-1024,0),(0,1024),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359658714924019331294667403993010706467231363558088711880704
private noncomputable def shape : Shape := (BankGlue.unpackShape 1085 0x027615a40a32aa2aaa5409321a9a21a9a093aa40932178891a927189871a9809321a9a1a951403aa326a9a26a788a0a3aa409321688916a8921688916a89093261a996a961a9914036a96a93628886288803aa36a86a843096880980936288865888614503aa37a87a8073aa973288288850a3aa03aa37a2887a288450937288872888093885093271a997a972aa909372888728885140937288872888940938891409388093678886884098093887615a40a32a99a540932a99093a9409321a9990932a9915403a932a99a4036a99362898903a936a89540932168899909321a99940932899093628989164503a937a89073a9973289985a03a932a995409372898994093890936289896450937289890973898509327a99909327889954093899409809389270615432078880a820a80a832aa2aa43287882878832058880a820a80a854328828832108881a82018881a84328883288288514328088288326896a926896a9438832882881438838834884886154388388483885483884885148388388188064153883885388815327897a927897a93288788532882883885143889489148848864188153888588514898188706154320a89932a9943278899320a8995432899321a899432899328991543268899326a99943893895438932899483896154389389483895483894881548389854888061453893895327a99932899453898532899389514389948914884886145885389848588514898188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3071232.mids PN4.CrossLeaf.Archive.CrossStrict3071232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3071232.numeric) 81 175) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3071488.mids PN4.CrossLeaf.Archive.CrossStrict3071488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3071488.numeric) 0 91))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 1172 178)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block35 PN4.Local.CapBoxData.ok35 92 99)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6757
namespace PN4.BankArchive.Chunk6758
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7393375; DFS class starts [3071579, 589126, 36031]; lengths [444, 62, 13]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,10240),(-2048,0),(1024,2048),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359756796135212424459997782614868560351702824859716481466368
private noncomputable def shape : Shape := (BankGlue.unpackShape 1037 0x34027654188138088388148885148888548618888765148380884838814888514888854861888827650481888858868876514888858868802675130428828848840285788828802568885a82858834809840980928813088048883848851348088480789838480981388857130880488838098138838871888675130478852888488405278888288052aa6288852888348098409809288130880488838488514388308807898483809814888571308804888380981388388718882675013848838838801888501388888570188808886750138488388188018885103888885701888088840276541881037888388388481885481088885486188868876541881037889389098481885481088885486188868827648501888854888688765480188848854888648880267514032578885a857a87883285887528888035a628885a62888352688a68856a884309809830952888095688814038880388388438838851407388980375288897588938843883098098148885710463889638894868843886388814809848871888675140325a8993258899032a99325a899409389093289914038980389389438938951407389980375a89938947098809389148088488571043896389948688438938914809848871888267501438838848388188018885014888808857018880887886750143893894838918801888501488880885701888088788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3071488.mids PN4.CrossLeaf.Archive.CrossStrict3071488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3071488.numeric) 91 165) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3071744.mids PN4.CrossLeaf.Archive.CrossStrict3071744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3071744.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3072000.mids PN4.CrossLeaf.Archive.CrossStrict3072000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3072000.numeric) 0 23)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 1350 62)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block35 PN4.Local.CapBoxData.ok35 191 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6758
namespace PN4.BankArchive.Chunk6759
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7394412; DFS class starts [3072023, 589188, 36044]; lengths [63, 40, 0]. -/
def input : Box := [(0,2048),(1280,2560),(12288,14336),(7680,10240),(-2048,0),(0,2048),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359756794638634747833153194374295291650229373025509305237504
private noncomputable def shape : Shape := (BankGlue.unpackShape 205 0x5430921748098891748098890921748098488917486098848893092170963888093889176098098096889092170965888096889176095880986098509889340921788917889092167588889167588889409271688981768889092167509888588916758885889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3072000.mids PN4.CrossLeaf.Archive.CrossStrict3072000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3072000.numeric) 23 63)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 1412 40)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6759
namespace PN4.BankArchive.Chunk6760
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7394617; DFS class starts [3072086, 589228, 36044]; lengths [183, 83, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(7680,10240),(-2048,0),(0,2048),(1184,2368),(0,1184)]
private def inputKey : Nat := 31040410953507086140812326324942643092764847201647218131645758904979798638592
private noncomputable def shape : Shape := (BankGlue.unpackShape 531 0x153042675148380984838814888485198896751483809848388148884851988926597130980983881938896597130980983809819388942670518888488788675018888488788265907188889659701888894026754109881093880984818848519889675410988109389098481098848519889267485018888488759886754801888488488758880625971609388964899194895971609489963098991948992659701888088965970188808893046278878896257188885718888946288862588588840627588875888962888062571888857188889625885788885340921688916889092615989916598994092167888916889092615989916598993409809628884092880962888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3072000.mids PN4.CrossLeaf.Archive.CrossStrict3072000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3072000.numeric) 86 170) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3072256.mids PN4.CrossLeaf.Archive.CrossStrict3072256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3072256.numeric) 0 13))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 1452 83)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6760
namespace PN4.BankArchive.Chunk6761
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7395148; DFS class starts [3072269, 589311, 36044]; lengths [145, 75, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(7680,10240),(-2048,0),(0,2048),(0,2368),(1184,2368)]
private def inputKey : Nat := 33132389798781539661308012753738097265172628644049910600910712028567932256256
private noncomputable def shape : Shape := (BankGlue.unpackShape 439 0x1645307248158884815888972488488807248158884815885889724884808883072889728880728897288853072415968959688914596899459688992704159889489971059688688048968890724596178981989415967899596889972405988940596885989930725648188868856148888688972568885688828807256481789848868856481789819868897256488885648888288543097288809728889430980983096880928864530972888097288830980985309271098991709899092714899971489993092880927887885430980928894380983098098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3072256.mids PN4.CrossLeaf.Archive.CrossStrict3072256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3072256.numeric) 13 145)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 1535 75)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6761
namespace PN4.BankArchive.Chunk6762
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7395587; DFS class starts [3072414, 589386, 36044]; lengths [240, 205, 0]. -/
def input : Box := [(0,2048),(0,2560),(14336,16384),(7680,10240),(-2048,0),(0,2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754950495867992234233929911057673390230730397025400357142528
private noncomputable def shape : Shape := (BankGlue.unpackShape 889 0x7165420371463895389863258899532899238994638986358895389841588816538985289865888937140688806588588688408860888481068880889920371635240788803788938992048538984889953204868948899320488899653240980989932480989953248098993209899164532899328995320789899320889954328999438938964538938953209899328995438994838993760135248892899532899389138958801538938953898158886105483894885880548389858801548985489818899430276514828948818851888548688892765188886889920367513208899324889913893895143893894838918857138938914888718889367501389881885188857088889954032671548289854888485198899923675188887889920365971389289198993659708889993042678899265788899428926889965423091748889992309176098098609889994230918999230916788899952430918990931689999309248899164530274818899278899302892899520371459689945989993716489598598999302756188889927588899543092899943098930989645320989932899523091789999320989954309899438930989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3072256.mids PN4.CrossLeaf.Archive.CrossStrict3072256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3072256.numeric) 158 98) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3072512.mids PN4.CrossLeaf.Archive.CrossStrict3072512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3072512.numeric) 0 142))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 1610 205)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6762
namespace PN4.BankArchive.Chunk6763
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7396476; DFS class starts [3072654, 589591, 36044]; lengths [277, 65, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(7680,10240),(-2048,0),(0,2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754950495867992234233929911057673390192951465162443329652736
private noncomputable def shape : Shape := (BankGlue.unpackShape 683 0x27610354270488887048888207613888388618887880671881887188868842788788260788886078888542704888870488882076158885886188878807618818861888788427887882607888860788883548288488548288488035428821078888107888848288542818821078888107888842882188188354888548848810534288260889608894268968826059889605988934884868853488488388053482884288288348848853883886104532888388532708897088927088970489893288728884588538838804538885328828838843883881504388948904838885043889388048887610542370188889923067188878868899234860888995348289932899054238992318899234889953488938910523486899932899532899389502348899389023899861045328993895327899932899548389488504389238994880482894881504389948904838985048948904888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3072512.mids PN4.CrossLeaf.Archive.CrossStrict3072512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3072512.numeric) 142 114) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3072768.mids PN4.CrossLeaf.Archive.CrossStrict3072768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3072768.numeric) 0 163))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 1815 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6763
namespace PN4.BankArchive.Chunk6764
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7397159; DFS class starts [3072931, 589656, 36044]; lengths [310, 54, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(7680,10240),(-4096,0),(2048,4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755146658290378420564590668504213193998411092005171381682176
private noncomputable def shape : Shape := (BankGlue.unpackShape 727 0x4027615438830788807288884838845885309809885148388488188614858848851888761543893028989483894588538981548389854888614853898488518882761485088848508885188864818887614588508884858815888614888588026751340726886882882878806257188885718888288625885882884027688876588882788788062571888857188882858826578888657888834098092884092880928813408808840880688834809848098514308808830728898072889788438830980981483884838857130488488048848834884881483884838871388818867153402768889289026571888889268899304884889534209892098993482899514308893028989438932899148389488571304882899309891438938948389713898188267150348848288388038885034884883880388851048388804888188751038880881885188867150324889938903898502389980885104888048881887510389808818851888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3072768.mids PN4.CrossLeaf.Archive.CrossStrict3072768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3072768.numeric) 163 93) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3073024.mids PN4.CrossLeaf.Archive.CrossStrict3073024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3073024.numeric) 0 217))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 1880 54)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6764
namespace PN4.BankArchive.Chunk6765
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7397886; DFS class starts [3073241, 589710, 36044]; lengths [184, 94, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,10240),(-4096,0),(0,4096),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839317257718669838857830124797474946413521779535280285123887104
private noncomputable def shape : Shape := (BankGlue.unpackShape 555 0x530427615438830980984838854838889619588976154098309809848098548388488961954888926591730980989738098388965917093889709848994267105888588188967150888588158889265971088818896591788788940276154388093884838854830980984889641985198198976154389309894838954389309894889619485889276154808885488896485889761548088854888964851888902659713098094893098489194899659713098930989193899265971038880881889659710888188930426718889671588858892657188198788965718819878894267889678892657888965788894026751888896751888892678896788902657138881987889657138981987889265788896578889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3073024.mids PN4.CrossLeaf.Archive.CrossStrict3073024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3073024.numeric) 217 39) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3073280.mids PN4.CrossLeaf.Archive.CrossStrict3073280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3073280.numeric) 0 145))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 1934 94)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6765
namespace PN4.BankArchive.Chunk6766
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7398441; DFS class starts [3073425, 589804, 36044]; lengths [126, 86, 0]. -/
def input : Box := [(0,4096),(2560,5120),(12288,16384),(5120,10240),(-4096,0),(0,4096),(0,4736),(0,2368)]
private def inputKey : Nat := 33132357879178824453080809274178809066975443319192340191402563376386892906496
private noncomputable def shape : Shape := (BankGlue.unpackShape 423 0x635409217486388848891764809848848890921763098098509838863098098509889176095885098865480988509889409217688891768889092167538888788916758887889540921746886098098486889176480984858848688909217609358858809588609388509809891760953898509809865480984885098894209716488891890971688980921675098853888758889167509888788953409216788991678899092617598899615989940926175888991678899092615978899615989934092880926896894209809809265889689)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3073280.mids PN4.CrossLeaf.Archive.CrossStrict3073280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3073280.numeric) 145 111) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3073536.mids PN4.CrossLeaf.Archive.CrossStrict3073536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3073536.numeric) 0 15))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00287.records PN4.Certificate.Domain.DomainBlock00287.all_ok 2028 20) (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 0 66))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6766
namespace PN4.BankArchive.Chunk6767
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7398864; DFS class starts [3073551, 589890, 36044]; lengths [179, 143, 0]. -/
def input : Box := [(0,4096),(0,5120),(12288,16384),(5120,10240),(-4096,0),(0,4096),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746358249091527429766174940360359751798460310162103401770401792
private noncomputable def shape : Shape := (BankGlue.unpackShape 643 0x1643502741881568985889741881568985889274818897481688890271889714888927897188950274188156898588974188153898588927486889748168889027486889748688927897895302715964388995964894899715964388994596889927164088959864895989716459895986489598902741596388959688997145963899945968899274610880885989976415985989591489893027651483888188519889751648896886188892761888976188890276514838848818851988976514838948818851988927651888588976518885889534092768997689994092768997689993409288092868940928809268968964350927897890928852097488909718992098098530921764898991759899092716489598991764895989930927189918920971688990971899534092889409288934098092884209809809288)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3073536.mids PN4.CrossLeaf.Archive.CrossStrict3073536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3073536.numeric) 15 179)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 66 143)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6767
namespace PN4.BankArchive.Chunk6768
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7399507; DFS class starts [3073730, 590033, 36044]; lengths [720, 60, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,16384),(5120,10240),(-4096,0),(0,4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545534057755938040112454925186993805808676663124138645278720
private noncomputable def shape : Shape := (BankGlue.unpackShape 1559 0x27631042578885761888876888527638883887603818880388861088808826886738888425885885287882884052878828852888052738887168881882878852882881045276888704868884882788768885276308893896038988760138838818803188188806148883886882763898867038888788425885885278876888288405278871888287885288288052738938971608886881088827688876888527887882883105428689286788942882885482884885042882868948288048288488105428788267889670388889428828845288852888504287882678896788948288042882884828863140528885880528768892885288840588805288288588140528885880527088970688892878952888405288858805287892885288831054894884859850489489048881405288880598598405888590288867130542761088818818876188188188267013883881881038880887018880188867103888058881058880881078887884276888761888826718887886718818878854278878826788867888428828688054270648188488688480887610888188486882760135888388188015885888061488388188688670153898588188105888058880715888188788427618888761888688267108881887588867108881887884527887882885267888608882688688350427188817888217688688788167887887884288278868804278818826788816888428828805427188817888217608886887688816708887886884271888788261788878816888542882788188248848813405287892885288850276188897618889288027897892884052878928852888052706489889761088818892789768895288288354028880278918828840880288845028882885027188917898288028828871350426788967889260788896018889428828804288288288504267889678892607598889607188889428828804288268982488488350428826896894828804288288288504268868826188961889428828802488488288135042889489048288488540288894088028883504288948904888540288894288088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3073536.mids PN4.CrossLeaf.Archive.CrossStrict3073536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3073536.numeric) 194 62) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3073792.mids PN4.CrossLeaf.Archive.CrossStrict3073792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3073792.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3074048.mids PN4.CrossLeaf.Archive.CrossStrict3074048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3074048.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3074304.mids PN4.CrossLeaf.Archive.CrossStrict3074304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3074304.numeric) 0 146))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 209 60)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6768
namespace PN4.BankArchive.Chunk6769
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7401066; DFS class starts [3074450, 590093, 36044]; lengths [768, 71, 0]. -/
def input : Box := [(0,8192),(0,5120),(8192,16384),(5120,10240),(-4096,0),(4096,8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545926382600710414167573014988237359765578308850117343461376
private noncomputable def shape : Shape := (BankGlue.unpackShape 1677 0x206713540267888761888827886788802673888867153888818878826886718888420880688820880688854026718888761888688276888761888802673895887886751388388851888788267389886751888884206888068868820678886880678886883542098098092868842098098209809854209688096788820967888096718988240968809688409809813540288802882884288280885402882880278976889288428820880883452882885092882884250988588520980982098871350428828848824884885402882880288288248848835428809824884885420988209809824884881354098098288542880982883548298288542882882886731042588588528828854288288248848820458858854884880458858845885881054287882688688248848825488488458858820458856888548848850486884884088088130428858858288420885880528882883204885880588824088058884588588713205888508882508848850888325088850888254880885488813208858824885883208858825885880671354027618886887615888868827618888761888802671538885881887886715388858818875888267188886718887884207886880788788206788868806788868854207615888868876188880761588886887618888026751388388188518887588867513893891885188875888267518885887886715888878824068868806788868840688806788868835420978809809267888168894209809820980985420978809788209671898809618984209809820980981354208808802789768892884288208808854208808802768897688927898428820880883542882098098428828854288209809842882887135042882868942882882088088504288288248848824884883540980928842882885428820980982488813540980982885428809828835428809848854828828867135024688688468868824884882048848804884885204788678884880478867888488240880884088088325048848848088504884884882504868848840880885408808848813542880288824884885428820880882488488325488854888254888548887135028828828852088088288352088088288520880882881352882885288835288852888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3074304.mids PN4.CrossLeaf.Archive.CrossStrict3074304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3074304.numeric) 146 110) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3074560.mids PN4.CrossLeaf.Archive.CrossStrict3074560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3074560.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3074816.mids PN4.CrossLeaf.Archive.CrossStrict3074816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3074816.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3075072.mids PN4.CrossLeaf.Archive.CrossStrict3075072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3075072.numeric) 0 146))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 269 71)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6769
namespace PN4.BankArchive.Chunk6770
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7402746; DFS class starts [3075218, 590164, 36044]; lengths [404, 231, 0]. -/
def input : Box := [(0,8192),(5120,10240),(8192,16384),(0,5120),(-8192,0),(0,8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611367685362666211011995056761689825759729883836723218104320
private noncomputable def shape : Shape := (BankGlue.unpackShape 1269 0x425091463728828872888372882887288288673209809820980983209858820988375098288528828872098588209858890913467288288278878876209858825888620988258884672588828872882887625809858820985886258858820985889509164375888728883752882885288872588588528828834758858875288288528828847588588752882885288288909134678878867288288758828874628828862588588258858864828842882588895209163740925985880959291894209588509809850927887698820980987409258858809259199591894209588509882095885098098347509288092885092882098098709521894892798189509278878820980987409528828850923883798820979809845209809820980985092878820980989091673452098098209809859209189098452098098209809859209189098345209809828852091890982098098452098098288520980982098098347520980982098098520980982098098752091890918920980985209189091892098098745209809820980985209189091892098098452098098209809850921891892098098920913746209588509809820958850988620951991895091890982095189189509809864250980985882509809850980984250980985882509809850980987462095885098098209588509809862509189091895091890982095818950980986420958809588209588095884209588509882509809850980989091374625885885288288265098098509809865098850988642588588250980985098845288288520980982098872645098098095884509885098098645880985480984886240980958845880982458850980985480984889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3075072.mids PN4.CrossLeaf.Archive.CrossStrict3075072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3075072.numeric) 146 110) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3075328.mids PN4.CrossLeaf.Archive.CrossStrict3075328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3075328.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3075584.mids PN4.CrossLeaf.Archive.CrossStrict3075584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3075584.numeric) 0 38)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 340 231)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6770
namespace PN4.BankArchive.Chunk6771
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7404015; DFS class starts [3075622, 590395, 36044]; lengths [374, 142, 0]. -/
def input : Box := [(0,8192),(5120,10240),(8192,16384),(0,5120),(-8192,0),(0,8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194735589812107897792050441668071097531685395427376595424264192
private noncomputable def shape : Shape := (BankGlue.unpackShape 1031 0x45209134675885887588588675098288528887588588467588588758858867528828850982887509828850988909134657887885788788657288098728828857098098709886475885887509828850982887450988509809845885098892091634728828872588828847288288720985882098588347887588288478875882889091364788758858845887588588647588288752888288748588485889520961374509288092885092618986880926888450928828850926886880928874509288209809850921896882096880984509288280985092868820980989371450929828859092989154098092884098098971542098098942882098098915409288092884288092889091635472098098092887209688096880926886887420980982098098420980980928875409288209688096884209809820980985409288092688688420980982098098375409288940980928854092880928840980987540928892409809809850942882884098098920961374258858852098098209809842588588520980982098098742095885098820958850980984209588588250980985098098913745288852882884588509828874528828852882884258882588588909163745288288520980982885428820980984288288724588509885488488245885098854884883754288288482885428809828875248848824888524884882889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3075584.mids PN4.CrossLeaf.Archive.CrossStrict3075584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3075584.numeric) 38 218) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3075840.mids PN4.CrossLeaf.Archive.CrossStrict3075840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3075840.numeric) 0 156))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 571 142)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6771
namespace PN4.BankArchive.Chunk6772
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7405046; DFS class starts [3075996, 590537, 36044]; lengths [491, 170, 0]. -/
def input : Box := [(0,8192),(5120,10240),(8192,16384),(0,5120),(-8192,0),(0,8192),(-4736,4736),(0,4736)]
private def inputKey : Nat := 37316251728574008817572557823079608740072793840708301562455239870947958734848
private noncomputable def shape : Shape := (BankGlue.unpackShape 1321 0x6425091764388325888288342885288288428828588634858848834858848288909173648288428825888642882588842882588836288248886248882488895091674388358858843883588874358858835288288528828834858848588909173648288482886482884828836828864882889520971634528828850928820980984258858850982098098345098288509288092884509828850928809288913654298948098540980980986458288095984098095889091763452882885209809820980984528828852098098209809835420980980927881894209880928845209809828850928809288635428894809845288859098354098098409809854098098428809892097136245885884588588245885098845885098862409809588409809824095880958845880958891362488488209858862098098209809890917364288528828854288098248848862458809848588245885098854884883654888509828862588588524888288945209173645885098845885886485884858836485880986480984858890917364588509885480984886458850988458850988354688688486886485885488892091376248848828826886887642882098828862882889091763485884828834884883528828862888950927613540980928840980984509828850928809288931509488094889154098098409809893165094880985098098916095488850980989176354092880928840980928854092880928842880928835094880948850948809288635094880985409809848098350980985098098920973162458858854884885098288961240980984588098912488588931620985880989162098098288909176354288098248882548848854888350982885288288356098098688652882885889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3075840.mids PN4.CrossLeaf.Archive.CrossStrict3075840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3075840.numeric) 156 100) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3076096.mids PN4.CrossLeaf.Archive.CrossStrict3076096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3076096.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3076352.mids PN4.CrossLeaf.Archive.CrossStrict3076352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3076352.numeric) 0 135)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 713 170)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6772
namespace PN4.BankArchive.Chunk6773
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7406369; DFS class starts [3076487, 590707, 36044]; lengths [385, 188, 0]. -/
def input : Box := [(0,8192),(5120,10240),(8192,16384),(5120,10240),(-8192,0),(0,8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611367685362666211012021641727253716150221368456873850716160
private noncomputable def shape : Shape := (BankGlue.unpackShape 1145 0x42509163475882887582882588098745809850980984588509809834709828875098288258809847509809858288750980928809582889091364725885882588588725809858098258098580984725885882588588725809858825098098588674509828809258858845288209882509809809588472580985882580985809872509809850980982509809850980989509163742882098098428820985887409809288428809834750982885887509828850982887409809288420980982098588909137642882098098428825885886428820988428825885886724098098480982458809848098724098098485882458809848588920951637450928820980985920980984258098098092588588740958288092598598409588092883742509809850980982095688850918909842095880958809258858874092588588209588095884092588588092588588916372450980980951891894095880958824509809809588409588095887209548848809548848820954884880945885883742095885098098209588095882450980980958840958809588724509809809588094588588245098098095880945885889509163740925885880959288450982098850928809288709248858809428825888374509288209809850928820980984509288209809850928820980987092458858854888092458858854888909163720948588095882409809809588720958809588209488095883724509880958850980982450988095885480984882709588095887509809850980989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3076352.mids PN4.CrossLeaf.Archive.CrossStrict3076352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3076352.numeric) 135 121) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3076608.mids PN4.CrossLeaf.Archive.CrossStrict3076608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3076608.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3076864.mids PN4.CrossLeaf.Archive.CrossStrict3076864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3076864.numeric) 0 8)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 883 188)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6773
namespace PN4.BankArchive.Chunk6774
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7407514; DFS class starts [3076872, 590895, 36044]; lengths [390, 201, 0]. -/
def input : Box := [(0,8192),(5120,10240),(8192,16384),(5120,10240),(-8192,0),(0,8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194735589812107897792050468253036661422075886911996746056876032
private noncomputable def shape : Shape := (BankGlue.unpackShape 1181 0x45209134670980987588588675098288509828875098288509828864709809870928809288740985098280984098509828890913647509809850988750982885098288745098850982884509885098288674095885098209884509828825098850988745098288520980982884528885288288920916347258882588872098588209588588472580985882580980987209588509809820958809588347288288725885882098874258858852882884209882098588909163742882588588428825888724588588485882458858848588374588288482887248588588248848895209136745209809820980985209798091892098098450928820980985092882098098754209809894209809820980985409288209788098428820980986742095880958825098098509809840925885882095880958875420980989240980984098098542098098209788098240980984098098909163754092882098098240980980948854092880928824098098409809872509488094885094880985092488488209488098375240989094892409809809850924884882480980987250948909850980985209488098209809892096137420958850980982095885098098240958850980984509809850980987209458858854098098094882409588509809845098098509809893175420988209882094884882458858854884889175209488094880924888254098098094885488098909163725409809848850984882458850988548848827509809854098098488750988509809837254884885882548885882750980985488875885889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3076864.mids PN4.CrossLeaf.Archive.CrossStrict3076864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3076864.numeric) 8 248) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3077120.mids PN4.CrossLeaf.Archive.CrossStrict3077120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3077120.numeric) 0 142))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 1071 201)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6774
namespace PN4.BankArchive.Chunk6775
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7408695; DFS class starts [3077262, 591096, 36044]; lengths [572, 205, 0]. -/
def input : Box := [(0,8192),(5120,10240),(8192,16384),(5120,10240),(-8192,0),(0,8192),(-4736,4736),(0,4736)]
private def inputKey : Nat := 37316251728574008817572557823079608740099378806272191952946724491098591346688
private noncomputable def shape : Shape := (BankGlue.unpackShape 1553 0x64209561734828842882588834884828897134288209809842880928891348288480989173642588825809858842588825809858864258858825809858842580985882509809858098364828842882588864288258884288258889509176348288482883458852882884288209858864838843883588288909173648288248848862480984882485884883648828846882688892095176342098098095884092880928834092880952882884092588809258858836409809840980958864098098409809588917362409588095884098095882450980980958840980958862094588588094882095488488409588095883620948840980982095884098098620948840980982095884588098950917634528828850928809288409288095883450928820988509288092884209588509809850928820980983645288859098450982885098098642098588592884509828850982889091736240980984588588245885098098548848862409809854884882450988509885488488362485885882548885882648588485886485885889425097316428809848509889164098092884288209858893146886098288941688916098288909617342588825809809842580980982580980983248848842882588891732488488248098488328824888950917634588509828842882588588345885098845885288864388358828834858848588909176324884882485884883288248886328828838895209736140958850928809288915409809288428809891640925885880952882885409809288248098480989316094858850948909891640928809588540989248848890917635409288092884209880928854092880928824098098480983509488248809852094880982488488635409809842880985428809842882883509489098542889248889209761324580980958845880982450980980958845098098509809893124858854888912548809854888963120980989120948848588931258889125885889091763245885885488825480984885488832588588258858863258858825488858832882889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3077120.mids PN4.CrossLeaf.Archive.CrossStrict3077120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3077120.numeric) 142 114) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3077376.mids PN4.CrossLeaf.Archive.CrossStrict3077376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3077376.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3077632.mids PN4.CrossLeaf.Archive.CrossStrict3077632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3077632.numeric) 0 202)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 1272 205)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6775
namespace PN4.BankArchive.Chunk6776
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7410254; DFS class starts [3077834, 591301, 36044]; lengths [826, 123, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,12288),(0,5120),(-8192,-4096),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052119615269898054931784251611329824904981262647296
private noncomputable def shape : Shape := (BankGlue.unpackShape 1897 0x5136742509388093880953888209538838188095388388425083880188138885081880188188205188188538188138880518818853881887425018813888018813888051881885188188205188188518813888501881880188188204518813888518818845138881388851388813868838845018818801881880518818851881388876420953188169883188188509138488388091388809253189198318816988531881488488318814888205413888138884138881388845138838813879838851388388138688388450138881388801881388850138698813888013888138688388642051798817987885138788388163883883878805179881798851388813883880521388813879838821387983881387983882513878838813698788387885138788388137887883880245188178885188108884518818851788817888254138881388388413288788388130880878838088451881388851388813878838836742509809858820958850980984209588588209588095887420958858820958850980982094588588458809588764209518918950980980925189138895189189209458189518918945098098095886420958189095880925189138895189189209458189518918940958809588136720945188188513888138884509809850918809188204518818851881884513888138885138688388138688388405885188188051888513888188720541881884188188451388813888513878838813878838854081880188188408808188205413888138884188108884513828838813288268883885136882688838813268882086888388054188188488451881885138881388807695241098810988418818824188188488624517988188510938838810988451888513888188254108881088841881885418818848867254138698388138798388413883881388388451388818851388388138882451639838788386981638838838688513690886908836887881368868088386884513883881388851378878838788138838872541378878838288137887983868841783883881780838838788451388818851386883881388824513208880828838088102882388838088510388328828830880881028823688838808388451388813888513808838810838883672450980980958845885098098209458858845880958827094588588094588518918974588509809809458858870926451891895138891895418913889418913889465885886518985189860924513889189513889138894588518918909245189189513889138894588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3077632.mids PN4.CrossLeaf.Archive.CrossStrict3077632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3077632.numeric) 202 54) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3077888.mids PN4.CrossLeaf.Archive.CrossStrict3077888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3077888.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3078144.mids PN4.CrossLeaf.Archive.CrossStrict3078144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3078144.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3078400.mids PN4.CrossLeaf.Archive.CrossStrict3078400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3078400.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3078656.mids PN4.CrossLeaf.Archive.CrossStrict3078656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3078656.numeric) 0 4)))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 1477 123)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6776
namespace PN4.BankArchive.Chunk6777
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7412152; DFS class starts [3078660, 591424, 36044]; lengths [894, 47, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,12288),(0,5120),(-8192,-4096),(8192,12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611760016193657947722158318092833772460323427689702528929792
private noncomputable def shape : Shape := (BankGlue.unpackShape 1881 0x136472503888038188381880588588250388388038188381688850880188188725038838188038188381698805388388538838188250381883818803188168883188168288688503818818803818838188742501883880138883817888058188581882501388838188013878838831788817848878850188188013888138884250138881388801368868288388134884688687883848850188188013888138882501388813858838801368862882883828813687882658878588687883824888501388813888013888138268883886472503188188381880318816986983169881697984885013888188013888138882501386983881386883880316888168488694883168488688164884858868488501388813888013869838813868838872503188148883188179880316988169799699316979869817969588697985031881488813883880318817988318816982882501369878838788136986858836986880316878868816798759858869788316798258488488682881679952882488488692587985885013688788388138688388013688682883878813688628825888368868874250138688388138788388013788782883878813794887948588378878488501388813888013888138788388250136886883881379878838688013782887868837887868817369869935828856882688837828876982586886885013883881388388013788688388137887828838788542013858838813858838801388813888201385883881538838288385880138881388824013268588488258486884883288258881345828852882788854828842788827868878834828854882487884880132586885868852688820878808832588825808868813527887882748688648848874886885276886887882746886886084880848876886488088325878688584885278882748868878688401382883881328824888388013288268883828813258788825878858838258883462705885885088088708808872058858808825088081885808867205838858388058858825088018818805885887250880188188058858825088018813888508808846725018880188138880588588250188188013888138688850880818872501881880138881388850880882508188013888138248888508808188267501388813888013888138698850138881388801386988136986928838875018813888013868881378878288388501881388801382888132882587888388760518818851881885088018813888650188188013888138885088018813888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3078656.mids PN4.CrossLeaf.Archive.CrossStrict3078656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3078656.numeric) 4 252) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3078912.mids PN4.CrossLeaf.Archive.CrossStrict3078912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3078912.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3079168.mids PN4.CrossLeaf.Archive.CrossStrict3079168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3079168.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3079424.mids PN4.CrossLeaf.Archive.CrossStrict3079424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3079424.numeric) 0 130))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 1600 47)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6777
namespace PN4.BankArchive.Chunk6778
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7414035; DFS class starts [3079554, 591471, 36044]; lengths [433, 10, 0]. -/
def input : Box := [(4096,8192),(0,2560),(8192,12288),(0,2560),(-8192,-4096),(12288,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152341038430321777263115614119477258495314769138044391424
private noncomputable def shape : Shape := (BankGlue.unpackShape 885 0x672450138883818801388838179885031881698831881698801386983883188179979845018818801881885038188381880188381882450138688831881688801386983881386828838805138682883868813868288386885316888168248886883168881682788868845018813888018813888501388838168880138881386888724051387883881387883885318817948883188179488850137887828838788317888178248887880137887826888387883178688817826886887828845018813888018813888501388813878838801388813878838824051368826878868838288132688826488788688382688851368788648288748824888382688813628878862784884887248882481888382687886880513682886208788827808878838268881362882788826780887088084886088788368826878885316288728828868816274884858848788274858845885808874884882648878868831627888728828868816274858843880887488488724588588488240838808385884808862788827848878840513888138288851382488881382688838805138288388138268883885132882687888382881326888267887886883826888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3079424.mids PN4.CrossLeaf.Archive.CrossStrict3079424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3079424.numeric) 130 126) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3079680.mids PN4.CrossLeaf.Archive.CrossStrict3079680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3079680.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3079936.mids PN4.CrossLeaf.Archive.CrossStrict3079936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3079936.numeric) 0 51)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 1647 10)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6778
namespace PN4.BankArchive.Chunk6779
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7414921; DFS class starts [3079987, 591481, 36044]; lengths [286, 114, 0]. -/
def input : Box := [(4096,8192),(0,2560),(8192,12288),(2560,5120),(-8192,-4096),(12288,16384),(-4736,0),(-4736,-2368)]
private def inputKey : Nat := 24764442496132673519699092556671090731796926229099956760909093594552437067776
private noncomputable def shape : Shape := (BankGlue.unpackShape 799 0x6245013698697993869813697986979836986979801379879938698137969879699379879698503169798698179692886979931697928869798179692489869792990137969879690883698697983179699697997969159994501388813869838801388813879698388503188179698288136987969838798013879838813796987969288387969824501738832882488837887828817934828842882688837948879482880173828832488824888738838288713849938813482688842882685895893288428826888051738932088820868968837928879208881739298320868808802882688837820888729920888571392983298298132468868588486882645880984588588468868088324888246886958848688731599819299132659845885886489488265089905884598964858940880883268488488265489845880994688688450138788388137887828838788017838838817388382488838788051378878288387881738838288387885137828878268488837887828817382983248882408808848837887824888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3079936.mids PN4.CrossLeaf.Archive.CrossStrict3079936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3079936.numeric) 51 205) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3080192.mids PN4.CrossLeaf.Archive.CrossStrict3080192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3080192.numeric) 0 81))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 1657 114)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6779
namespace PN4.BankArchive.Chunk6780
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7415721; DFS class starts [3080273, 591595, 36044]; lengths [241, 49, 0]. -/
def input : Box := [(4096,8192),(0,2560),(8192,12288),(2560,5120),(-8192,-4096),(12288,16384),(-4736,-2368),(-2368,0)]
private def inputKey : Nat := 28948400185707456726933220832966306083687891770709635397361613053460054298624
private noncomputable def shape : Shape := (BankGlue.unpackShape 579 0x240516394993288482883698692881639489324888482883698692488853168482886848861488814288278088788482788816399342882788842798827908879836828869428827898051367992088869078827888368288679920888163993208788088028827885883682886298208885316288247887808848788682488861979912740880880488458859947808878088247887908848798613288799382881327589408808874884887250848808808588205985498498048849832788488275880858874880884051369869838698136886883885136886924888386981369288692488838688051368288692788836886828813682886288208883868851368248886298248788836886924888136824888692048878848836886824888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3080192.mids PN4.CrossLeaf.Archive.CrossStrict3080192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3080192.numeric) 81 175) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3080448.mids PN4.CrossLeaf.Archive.CrossStrict3080448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3080448.numeric) 0 66))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 1771 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6780
namespace PN4.BankArchive.Chunk6781
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7416302; DFS class starts [3080514, 591644, 36044]; lengths [173, 0, 0]. -/
def input : Box := [(4096,6144),(0,2560),(8192,10240),(2560,5120),(-8192,-4096),(12288,16384),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610289044284205582096602911197425411012480115814062846224912384
private noncomputable def shape : Shape := (BankGlue.unpackShape 345 0x451326480887808868488206884688687884808688326888208486884881326480878874880848864887882068788648788748848806884688688326488788688206886488788084885132608784880788748858808678878802687888267488588758858867887883208687880880268882678878878813206788788675884887488488068867887880267887886882675885887588488678878832068867887880868802688826788788688)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3080448.mids PN4.CrossLeaf.Archive.CrossStrict3080448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3080448.numeric) 66 173)
private noncomputable def domainPart : Key.Checked := Key.empty
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6781
namespace PN4.BankArchive.Chunk6782
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7416647; DFS class starts [3080687, 591644, 36044]; lengths [904, 36, 0]. -/
def input : Box := [(6144,8192),(0,2560),(8192,10240),(2560,5120),(-8192,-4096),(12288,16384),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610289044284205582096602911197425411012480115814062846359132160
private noncomputable def shape : Shape := (BankGlue.unpackShape 1879 0x4513427688685887868826758858875885808388768868588427685886588580887688688276580885088087886508808683885088081384883887658858860858808588324788768868848788247688685887658858865808858088478876886881372468865890858946886808862408808589480882408589058953818894808188742608808589688260589538890589578188960858908589642085890882058956818890858924058951889051889513288248088838288940858908518893264878874884808864887882746886085890858964088085894085890589158984786887688608808851326745808808588548088048848388745808850880838850488488048843812888138288867480884588085887458858804885488488276045885885488438788387985048841881880488478138887188138886054884188188543881884681388868138880548841881885415838881884132580888208587880883820888132085888082587888382887640858808588058488548848188604858854884188188058488548841288812888326748848088748588058858488648788748848827604884588588508488048848188605848854884880584885488418818874685880858688608584880858488136274508808805885880458858845388188538818874088085880488458858872045885884538838853818838188408588085882045188188518818845381268888138268883885138268883881382688838804858841588851881887260548848854781886879188479188796918804578878851887884571881382883887188138288388571881380883887198138082883886048588458851881880458858845188781885188781886204518818851881884561881382883886188138082883885618813808838861881380883880458858845188188518816888204510828881082888510888108288845132087868808788207887688684880878832088820878881320688768868808788027888276886848878688326888208687880885132086878808688026888267887858868832088808268881302688826788788688026888267887858968788320868880288268788804588588451238888123808883885123888812380888388362748588048848874884882740880858804884188158887488084882670588458858804588588451881885188188704588588451881885188188045881588841538838288588153883828858867048848588048845885887048848588048841588815888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3080448.mids PN4.CrossLeaf.Archive.CrossStrict3080448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3080448.numeric) 239 17) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3080704.mids PN4.CrossLeaf.Archive.CrossStrict3080704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3080704.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3080960.mids PN4.CrossLeaf.Archive.CrossStrict3080960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3080960.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3081216.mids PN4.CrossLeaf.Archive.CrossStrict3081216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3081216.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3081472.mids PN4.CrossLeaf.Archive.CrossStrict3081472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3081472.numeric) 0 119)))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00288.records PN4.Certificate.Domain.DomainBlock00288.all_ok 1820 36)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6782
namespace PN4.BankArchive.Chunk6783
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7418526; DFS class starts [3081591, 591680, 36044]; lengths [187, 0, 0]. -/
def input : Box := [(4096,8192),(0,2560),(10240,12288),(2560,5120),(-8192,-4096),(12288,16384),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610289044284205582096602911197425413488397973316686353319088128
private noncomputable def shape : Shape := (BankGlue.unpackShape 373 0x4051328824888388132688820848883828851324878882478876886884883288248788813246886878848824786887086886808848788324888247887868848805132086888208788838208881320868882086880883288208885132647887887488488687882740868808588608588085848874886883248688827488086884881326748808488748808488648878827068488648848588604884858804884588588708488608808832648878868827468868860880848878688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3081472.mids PN4.CrossLeaf.Archive.CrossStrict3081472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3081472.numeric) 119 137) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3081728.mids PN4.CrossLeaf.Archive.CrossStrict3081728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3081728.numeric) 0 50))
private noncomputable def domainPart : Key.Checked := Key.empty
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6783
