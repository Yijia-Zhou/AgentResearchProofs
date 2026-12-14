import CrossFrames5097472
import CrossFrames5099520
import CrossFrames5101568
import CrossFrames5103616
import DomainBlock00518
import DomainBlock00519
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData061
import PN4.LocalCapData062
namespace PN4.BankArchive.Chunk11456
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12444272; DFS class starts [5097942, 1061044, 63261]; lengths [124, 121, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(8192,12288),(8192,12288),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209600159052334914958508260016640234505478315533496841530261504
private noncomputable def shape : Shape := (BankGlue.unpackShape 489 0x709294593689853608898368980245361097948298790948896109798098936179094829879094889610979870980989536109792948588097945885889610979298097889361790929488790948588961097929809788945360721998219987828896078199788936702199828802199828896078219987889563072199199219919927198188188072199821998278889360721991992199199721988218889607199219987828892453601798818896018889360179879818896018889536017929879488179889601888936017929879817988960188895436018889689360278888960889436078889689360278888906898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5097728.mids PN4.CrossLeaf.Archive.CrossStrict5097728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5097728.numeric) 214 42) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5097984.mids PN4.CrossLeaf.Archive.CrossStrict5097984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5097984.numeric) 0 82))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 180 121)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11456
namespace PN4.BankArchive.Chunk11457
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12444761; DFS class starts [5098066, 1061165, 63261]; lengths [79, 93, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,2560),(8192,12288),(8192,12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194735982142939254909745110662484480432147938561592943299280896
private noncomputable def shape : Shape := (BankGlue.unpackShape 343 0x6709245317968991893179689918953179098918931796899189543796888379098098437968883790987980945231670980987809891609889360978809860988231670980987809891098936709809810989098253109678889109893160978809891098953096178891890983096781891890968870954293882936898294388368980945236189983609898236189918936189985236109899189360989689236109899189360989689)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5097984.mids PN4.CrossLeaf.Archive.CrossStrict5097984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5097984.numeric) 82 79)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 301 93)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11457
namespace PN4.BankArchive.Chunk11458
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12445104; DFS class starts [5098145, 1061258, 63261]; lengths [86, 86, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(2560,5120),(8192,12288),(8192,12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194735982142939254909745123954967262377343184303892023499309056
private noncomputable def shape : Shape := (BankGlue.unpackShape 343 0x1706294537908893790889537906888937906888996294588583892954884880629453067189129897818967888930761898612989189786889530671298912989729829867829878893076129891996129891298976886298892954360788899360781998994360788899360781998996294530889308895308893078889295488438938976094295885298298095482984298298609452938929309892953893098909452982985298298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5097984.mids PN4.CrossLeaf.Archive.CrossStrict5097984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5097984.numeric) 161 86)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 394 86)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11458
namespace PN4.BankArchive.Chunk11459
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12445450; DFS class starts [5098231, 1061344, 63261]; lengths [66, 111, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(8192,12288),(0,4736),(-4736,-2368)]
private def inputKey : Nat := 24764442498080980643528894457587023945760936957230643103133037250597970001920
private noncomputable def shape : Shape := (BankGlue.unpackShape 353 0x60254379160929594889609295999791096298909638989437910962954899960954298999791096529899096589895437906219919921991992615895889168968979062199199219982688688943790621991992199199261589589198168968879062199199199268889254379016298963989168968907916888798943790162989652989961889790168888945307926188818879288079883790261888188288079889092945360999830799889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5097984.mids PN4.CrossLeaf.Archive.CrossStrict5097984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5097984.numeric) 247 9) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5098240.mids PN4.CrossLeaf.Archive.CrossStrict5098240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5098240.numeric) 0 57))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 480 111)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11459
namespace PN4.BankArchive.Chunk11460
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12445812; DFS class starts [5098297, 1061455, 63261]; lengths [116, 117, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(0,1280),(12288,14336),(8192,10240),(0,1184),(-2368,-1184)]
private def inputKey : Nat := 26856453262471087455373162075248247196832080539814193890973002791798664347648
private noncomputable def shape : Shape := (BankGlue.unpackShape 465 0x024579361092958909548948890199162989688793610929794880979394899019916329899688579310962999096458879890199163899688793109629794899609479999019916329899688547932601991890199198061998688026199868828879320619919961888061998688026199868828847932061991996188806199868802619986882688879302619919961998261881981880261991996882688823547906129889689790162989689188479061298398968979016298963989188450791888079188850791888079188835407926888807828884780288878026888845088858088)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5098240.mids PN4.CrossLeaf.Archive.CrossStrict5098240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5098240.numeric) 57 116)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 591 117)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11460
namespace PN4.BankArchive.Chunk11461
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12446279; DFS class starts [5098413, 1061572, 63261]; lengths [256, 217, 132]. -/
def input : Box := [(0,1024),(0,1280),(0,1024),(0,1280),(12288,14336),(8192,10240),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548407957303201873725750814539060092685085387516780528695001088
private noncomputable def shape : Shape := (BankGlue.unpackShape 1209 0x5436710524aa479a79aa254379883a84aa54388308884378a83a809543288832888432189788288321a97809828801a912a543a8aa543218909828832a098288432a0982a0983a2a0980179524aa46a96a9a91729548848388254368983a84aa548388436a883a8754298298432988329885428823883884326898288326a9609882880167529483892934798a95294308893a9293a97952948389294368993a991672935889329584889729829358896735848893548848098973588935848893671052a4a79aa254a3a8a543883884a3a8095432888328884321a97809828832189828810a2a54aaa095342a09821a9098428828834a2a09842a0982a09810792a54a6a9a729548843888254a3a8a543883884a3a8097529388342982984885324884882883421a968821898428828801672953488934aa952934aa9a792953488934aa991673295889329580a897298329588967358893548840988973588935889436710a24aa437088a078883a0a809342179a97809821a975885aa4218909821a90980a1a342a095189189a421a9098092a588710929436788883679a9809432968829832958829810a24aa436a58806a883a0a80934261a996588821a960980994218968821a90980176293479aa9963a929346a9a9917632904888932989632904aa893290488896734809893094889734889348098937106a962a43a0a8929435689908896094321a9579a921a90989094352989589960a1a43a092a589910a2a43a0a89094321a965a958921a9098901762934a9996a2934a99917632948993298963294a99329489976340989934899634098993409899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5098240.mids PN4.CrossLeaf.Archive.CrossStrict5098240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5098240.numeric) 173 83) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5098496.mids PN4.CrossLeaf.Archive.CrossStrict5098496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5098496.numeric) 0 173))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 708 217)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 797 132)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11461
namespace PN4.BankArchive.Chunk11462
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12447488; DFS class starts [5098669, 1061789, 63393]; lengths [408, 152, 35]. -/
def input : Box := [(0,1024),(0,1280),(1024,2048),(0,1280),(12288,14336),(8192,10240),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548407957303201873725750814539060093923044316268092282174980096
private noncomputable def shape : Shape := (BankGlue.unpackShape 1189 0x54326075148792889147923888792a8951423588882a3889142a31888a971548848858488154808840288803a885483884388309880751991995148689914623888962a89971588588514888148848806715848891548848218889719915848896718815885887188188062715488488915483884308883028888971891588927199158488971991892673588831588887818867818878832067154792887984792a8792a895142a38823a88914aa97199514689891462a8962a899671538848858348881540888403a88028885348883409884887158858815848858348880671582889152488824888971991584889671881588588718818802671583488891534888340a808889719915834888967189158897818926718813883887818867888432067147925aa588792a538889142a53a0883a088a9719914652a82a8962a5889967140278888032888834878848814023a83883288803a28832888340980980987148848814058880328888346886884880671428828891245188851881884889719912488896718812048888348887188188026713479879088891340528828858802a8288480889719913458860889488967189132488889719918926731888310888878318886781887883206714579a99914a9971991462a589999671405898943589891403a2a8328889430958909897140889438891402388889430988906714258989914251889899179428899671848914894388917887848902761345899489919961345a99408899143589899671489914388997199148992673188831048984898718831888678188788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5098496.mids PN4.CrossLeaf.Archive.CrossStrict5098496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5098496.numeric) 173 83) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5098752.mids PN4.CrossLeaf.Archive.CrossStrict5098752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5098752.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5099008.mids PN4.CrossLeaf.Archive.CrossStrict5099008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5099008.numeric) 0 69)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 925 152)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 929 35)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11462
namespace PN4.BankArchive.Chunk11463
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12448677; DFS class starts [5099077, 1061941, 63428]; lengths [371, 40, 17]. -/
def input : Box := [(1024,2048),(0,1280),(0,2048),(0,1280),(12288,14336),(8192,10240),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548407957303201873725750814539060093923025426802160803661235200
private noncomputable def shape : Shape := (BankGlue.unpackShape 855 0x23540671253883488858388352882885881253488834aa0a85488348883548288248848858088712958835888125488348885838853488832888671288812388838871881288806712358488588358883528828858812354884aa580883580488883524888248848858088172982358488588588732988358288588671288812388838812798878840671234079880588804888304888832488048880881230a48a048a8304588a80883240188801a8804858880288871293883298812340689806a9804888304888832488088088671288812388838871881288806712340a89489348983428894891234a90a8340a890489834201a88058989402888971293883298812340a890489834898324894890489867128881238883288871881288854061783298978817888618880167832989788678881884016783298978867887881688801763898632989389768868816888354026718815885887818861881882678888026718810883887818867881882688840267188103888388781886188188267888802671881048983489871881886781881882678888540268888026888840268888026788888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5099008.mids PN4.CrossLeaf.Archive.CrossStrict5099008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5099008.numeric) 69 187) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5099264.mids PN4.CrossLeaf.Archive.CrossStrict5099264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5099264.numeric) 0 184))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1077 40)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 964 17)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11463
namespace PN4.BankArchive.Chunk11464
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12449532; DFS class starts [5099448, 1061981, 63445]; lengths [128, 109, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(0,1280),(12288,14336),(8192,10240),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771282655318002435757979183474301066853218805370419097177702400
private noncomputable def shape : Shape := (BankGlue.unpackShape 473 0x07925463019917929588795864889019917929878896301991792958879586298901991792987889463179092964889790964398990199179298788963109792964899790964398990199179298788954632075885819978588078199788027819978828896320719919978188078880278199828894632071991997818807819978802781997882788896320719919978188019918802719919978828897295436888388436898309882534601792987981889601298798188946018889061889834601792987981889601792987981889406188980618898543602888883602888883460288886028888488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5099264.mids PN4.CrossLeaf.Archive.CrossStrict5099264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5099264.numeric) 184 72) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5099520.mids PN4.CrossLeaf.Archive.CrossStrict5099520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5099520.numeric) 0 56))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1117 109)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11464
namespace PN4.BankArchive.Chunk11465
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12450005; DFS class starts [5099576, 1062090, 63445]; lengths [68, 64, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(0,1280),(12288,14336),(8192,10240),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850566863304605733597608797223189816553616884467148062212096
private noncomputable def shape : Shape := (BankGlue.unpackShape 263 0x67093245179098917909895179891790989457809878098578098790982458858845885880932541096889109688941096889109688954091688909168894091688909168892541098910989410989109895409809840980987092934588588588092354618991689941609899160989954884883546098860988460989609885488488)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5099520.mids PN4.CrossLeaf.Archive.CrossStrict5099520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5099520.numeric) 56 68)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1226 64)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11465
namespace PN4.BankArchive.Chunk11466
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12450268; DFS class starts [5099644, 1062154, 63445]; lengths [52, 54, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(1280,2560),(12288,14336),(8192,10240),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850566863304605733597615443464580789151239755616688162226176
private noncomputable def shape : Shape := (BankGlue.unpackShape 211 0x0176293547902988079298847902988790298899629354067298298298298067298298298298407298629829829802978688298929354602988960889460298896029889991672934889293054884885889729389293588967342982989329458858897329893295889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5099520.mids PN4.CrossLeaf.Archive.CrossStrict5099520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5099520.numeric) 124 52)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1290 54)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11466
namespace PN4.BankArchive.Chunk11467
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12450479; DFS class starts [5099696, 1062208, 63445]; lengths [319, 267, 22]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(12288,14336),(10240,12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850763025726991920625174488263790518111432226359941254889472
private noncomputable def shape : Shape := (BankGlue.unpackShape 1215 0x3710652479310962958896095793988901991689688947932065199819968806888026888899962543790612988968979018889954378028888992954388996095423791898378098899095294899160524371605a2a794a925a379a79853478890788837888092953489886095324798978489218948932798828809532948929832988610a2a5a34a90489809532a4098921a9098321a9409892189098105a2a46a9952a346a8904898236a9068983688809534218989428893218982880176529379489929379899653a92934a995329468999329689991763298935298896329508889352982989763588986350988935889943072651479288991794899199615889199265142a3188899142388899514623888999148996152489889158892765134898388188518886510348983883489810388838851048983881887618818861588588188072615388891996189826153489834898915348988961588918927618886138881887868899253407612530888858853288881298588612530a8830489885304898885320489808883288812530489888588532888876188188612888188940176886329898786887889954302761888618818878688278880278888990524631790929588790956398981097938909788994630271991997882781887880728821998288999254360179298798188906188989954360288898996095324109688994091688994210989098990953241689994609889428899017652934790889999652934072986298298782989995293460788899999176295389952989629534899929538997635489995389963542989993548999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5099520.mids PN4.CrossLeaf.Archive.CrossStrict5099520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5099520.numeric) 176 80) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5099776.mids PN4.CrossLeaf.Archive.CrossStrict5099776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5099776.numeric) 0 239))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1344 267)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 981 22)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11467
namespace PN4.BankArchive.Chunk11468
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12451694; DFS class starts [5100015, 1062475, 63467]; lengths [0, 1, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(14336,16384),(8192,12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850763022733882239994550189952919819032498181969216951828480
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1611 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11468
namespace PN4.BankArchive.Chunk11469
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12451695; DFS class starts [5100015, 1062476, 63467]; lengths [353, 136, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(0,2560),(12288,16384),(8192,12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850763022733882239297651902498840321777364488572462614724608
private noncomputable def shape : Shape := (BankGlue.unpackShape 977 0x45306721547923188838879320888288479231888388793201998820888915488482889215423016788891688678880678189189688310880980189823016788891688688061891896883108809801898423016788891688678880168891883108809801898230167888916886788801688918831088098018989154218388821838884218388821838889271991546230888388962308888946230199883889623088838899179548848896271453883885388388345885884881543021888883021888884302188888302188888354098098409809854884881748845885887488354884884882715488488358881543883884388388534888348881784887858806721354884884889148892135402688880288840268888026888854884889145885889721991992154883488891588967218818821305888834888188271881881883076215479320888088999154899921991996215423017868891788788071891891883180980189899915421838889992154623088889999145899972615438899543889915489954899165898654899589621543021888889954309889914589954899215438899543889914894890762154899915899219919962154302888899915489992154388999148997621589589188218886215388935898188214895891889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5099776.mids PN4.CrossLeaf.Archive.CrossStrict5099776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5099776.numeric) 239 17) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5100032.mids PN4.CrossLeaf.Archive.CrossStrict5100032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5100032.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5100288.mids PN4.CrossLeaf.Archive.CrossStrict5100288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5100288.numeric) 0 80)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1612 136)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11469
namespace PN4.BankArchive.Chunk11470
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12452672; DFS class starts [5100368, 1062612, 63467]; lengths [243, 50, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(8192,12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850763022733882239297651902498840321739585556709505587234816
private noncomputable def shape : Shape := (BankGlue.unpackShape 585 0x245306712345885808848834588588832485884882881235406788880678888406788880678888054884888354884808805888324588580884588588248848817293588823548848858835888729388324885882886712388832888123488883288812798788783880167298298782986783897881678886883067125348989534898953248988912534067888894899534898953248948928891729589253489895489975329889532489889671258983288812358983883258988172982388878328880176298862982986783589978816788868894530267138838813488834888718818816788867887882678188188186880627887882886883026715895891548995388971881489589167888678489788267818878818688067288288278886889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5100288.mids PN4.CrossLeaf.Archive.CrossStrict5100288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5100288.numeric) 80 176) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5100544.mids PN4.CrossLeaf.Archive.CrossStrict5100544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5100544.numeric) 0 67))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1748 50)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11470
namespace PN4.BankArchive.Chunk11471
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12453257; DFS class starts [5100611, 1062662, 63467]; lengths [56, 89, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(8192,12288),(2368,4736),(-2368,0)]
private def inputKey : Nat := 28948400188629917412874086106498029816875208153544174702418328479441690312704
private noncomputable def shape : Shape := (BankGlue.unpackShape 289 0x0245631097929586890979295890199179298788936179092997909529999610979298097858999456302719919919927198188188027199199781992788893602719919919927198148991798798960721999219919927818889924536017929879298129889061788896893601792987958917987989061788896899453602788889068983062788188962889068989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5100544.mids PN4.CrossLeaf.Archive.CrossStrict5100544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5100544.numeric) 67 56)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1798 89)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11471
namespace PN4.BankArchive.Chunk11472
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12453546; DFS class starts [5100667, 1062751, 63467]; lengths [40, 66, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,2560),(12288,16384),(8192,12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194735982142939346254991240418825032108795965721322194389188608
private noncomputable def shape : Shape := (BankGlue.unpackShape 211 0x7609452317909891098937909189098231790989179893790918979098909542936098989429367989896094523109678878891098930961788918909189231096783887889109893096718918918909688909452316098991893609890982316098991893609890989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5100544.mids PN4.CrossLeaf.Archive.CrossStrict5100544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5100544.numeric) 123 40)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1887 66)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11472
namespace PN4.BankArchive.Chunk11473
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12453757; DFS class starts [5100707, 1062817, 63467]; lengths [40, 78, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(2560,5120),(12288,16384),(8192,12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194735982142939346254991253711307814053991211463621274589216768
private noncomputable def shape : Shape := (BankGlue.unpackShape 235 0x1076295430791997989943790199899962945307612989298629189298678298788930761298919962918929189768862988992945306298968993067199199968999762945389389929548948962945306888930788899294583899097645298298954298942989645293098929309899452982989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5100544.mids PN4.CrossLeaf.Archive.CrossStrict5100544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5100544.numeric) 163 40)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 1953 78)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11473
namespace PN4.BankArchive.Chunk11474
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12453992; DFS class starts [5100747, 1062895, 63467]; lengths [476, 373, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,5120),(8192,16384),(12288,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374467784118627652575225998069565565614013067258180419584
private noncomputable def shape : Shape := (BankGlue.unpackShape 1697 0x43176052437916092989609897910986098837910965298996095899791096896098098437960288802888790688879302658919919962882880628819968892543790618896897908837906188968979018889543790887983790688879890952943798837988960524317602548885882588588092986054288231888824888254888548880548288288258858867095488809548288488709588095488871065488896298860980981605482982982980548882986095880983176052479388948995248948990952989650243157889589178889437888924308889438899502463889948924894899675092388489950924388948997095298950924894899170652948999652989589065294899529489965298952989670958909538997098095894376201891881880219982886210588588098108809821088098188706128891996886012588891880128892883706251489991892199199621589589188218886052148991899251489489918802514899918921589589188076215899189199621548999158991258989762188828862188188218889254370612882881886188806125888588128886188188076886188188786883067125898528891523489889523888917589528897589528896718812885891782887880716886881658986886788188954307618886188188768868807868878830762188828862188188218887688628880768862888788905243617909588790989617909878098936179095298979095899610979589097889436701998218889670880199893670199198019921888960719919978188995243610798808896018889361079589798079889601888943607888968936078889068989670954231796899189379688798231796899189379109897989095423167809878891609889367189109891788967881892316097880989109893609781891098909688970954293882936898909542361899189361899689236109899189361098996899170652943790889379068889996429589529894529895298960529437068880618918968893076189199612989189768868899429530788899529307888990529436788993067889689994529389952938996709452989529890945293098995293098997094529895298909452989529899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5100544.mids PN4.CrossLeaf.Archive.CrossStrict5100544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5100544.numeric) 203 53) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5100800.mids PN4.CrossLeaf.Archive.CrossStrict5100800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5100800.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5101056.mids PN4.CrossLeaf.Archive.CrossStrict5101056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5101056.numeric) 0 167)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 2031 17) (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 0 356))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11474
namespace PN4.BankArchive.Chunk11475
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12455690; DFS class starts [5101223, 1063268, 63467]; lengths [745, 230, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(0,5120),(8192,12288),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797716577292863691603393712293389002114843908521984
private noncomputable def shape : Shape := (BankGlue.unpackShape 1949 0x53617024531796897968879188379168968879188537912689860980987910980983791209886098879019985431881883187981884318818813883798824531888379885318088837908884538838853883880245316027888288028886097880986107888098108809831627808882088867098098098610788878098108809853126078488788079886088860927848880927888016278882889168867888312607848878807988068886092788809278880126788868891268886788854136888360988688136880883609809809841368868836098868813268880883609809809825431088608880688831028880628888018884310688860888018883102888062888801888453188831881885318883188870924536888378885378098837809884536888378885309883780988092543609809868830961898098436098098098309678880984536189868836098809853096880983091890981079254361809896088936120988098960199894361809896188936120988098960199895438836898436898138838872548388438838845885882543883689843689836088984583885838870924583885388388458858809254388368884368883609898543883884388368886071245379883798853079888379088845388388538838891254360189808806888306178891896880688843067818918968806888306781891891880788845361888688318688688530189808830189808891724588588458858824538830888538838845885887425885882588588425388388583882538838858807199125438836088984368983608898548848388917248848824588588488742882882458858845888376102547931881887931288098019989547938837918879892543798837908889453889538890954237888388237809883889109245388953889458958909542388823888961025431678288288678288788716886886188188312708860888068887096886098288012786888912788878688954136888368868813288088326098880989254310880688801888301288786881880188894531888953188890952436788098098309688098436098809830980989102543618896188936128809896019989954618891868992453689895360889894538895890952436888360988843883889706152437988379884388388991996142589589258958945288952889142589825898458958960125430786887880788830718918978807888945318808895301898088991425308889589253889589425388953889523888901245368989530689889453889538899142589589258984258958952889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5101056.mids PN4.CrossLeaf.Archive.CrossStrict5101056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5101056.numeric) 167 89) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5101312.mids PN4.CrossLeaf.Archive.CrossStrict5101312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5101312.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5101568.mids PN4.CrossLeaf.Archive.CrossStrict5101568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5101568.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5101824.mids PN4.CrossLeaf.Archive.CrossStrict5101824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5101824.numeric) 0 144))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 356 230)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11475
namespace PN4.BankArchive.Chunk11476
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12457639; DFS class starts [5101968, 1063498, 63467]; lengths [275, 121, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(0,5120),(12288,16384),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797807922538993447943945388941416161844094998429696
private noncomputable def shape : Shape := (BankGlue.unpackShape 791 0x53016724537912098809288079199791883791209880928879019989453187981883187981889245312067848879867888067888809267848878867888012678886889126888628883120674895897986788806788868809267848978867888012678879868891268886788894513028880883096880981320888088309288098927945631209880980219988936120988098960199899794561838891689638899916724530188883079188889453883889245301288268881880188830126888267888818801888945318883188892745388388945360889830689889745889458896724530988378098894530988309889245309678880983096788809894530968809830968809897245388368989458892453609888360988894538838890671245307988830798889453883889912453067818927888688078883012788891880786888945031898830189808899719912453068988306898894583889967124588948942588891245388388945889245388388945889172489489245889489724894892458894899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5101824.mids PN4.CrossLeaf.Archive.CrossStrict5101824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5101824.numeric) 144 112) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5102080.mids PN4.CrossLeaf.Archive.CrossStrict5102080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5102080.numeric) 0 163))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 586 121)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11476
namespace PN4.BankArchive.Chunk11477
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12458440; DFS class starts [5102243, 1063619, 63467]; lengths [204, 52, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(8192,10240),(8192,12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755931304986996179233320472482651762329365041113350310739968
private noncomputable def shape : Shape := (BankGlue.unpackShape 511 0x5364170582885828805882887509809858098710524831888488243883168881884832888253883488858388095288288102587488958825885880958288147058858809807528826388989725885882984709858870958288095881067458852982984588582984758897582989674858298482987485884886097485884880974888316740258858825888025348168884818834818818853488838825308883885388840288288025738897895882588588740258882880256388968958825885884098092986740928809258858840980925888740980925888409809298106742982958842982987429829896748298298748298298609748880974888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5102080.mids PN4.CrossLeaf.Archive.CrossStrict5102080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5102080.numeric) 163 93) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5102336.mids PN4.CrossLeaf.Archive.CrossStrict5102336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5102336.numeric) 0 111))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 707 52)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11477
namespace PN4.BankArchive.Chunk11478
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12458954; DFS class starts [5102447, 1063671, 63467]; lengths [700, 194, 31]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(10240,12288),(8192,10240),(0,1184),(0,2368)]
private def inputKey : Nat := 33132357877717616406768068569333147204471860343998546682283363695483764621312
private noncomputable def shape : Shape := (BankGlue.unpackShape 1849 0x7104253461788818867105888588108881078985878840189801678889618883467108881881788867102588828809810288809817028880987098840168891880167298878991678886885342688826708880880688840880688834267888688267088088078880768886880468826788868824888253647105288248a8582880958810582885880958871052a48aa523088882a3088809528832189828810527388982a738895288237898809582881407582889758858807526388982a63889975288236898858298470980987095832888095880167458298529829308894588529829847588975298298991674858329894858847887588867485884887488836714025aa548a48a253883885880a2a5aa4095288288093251a9a5098098215889588104257897895882a57a97a9425888235aa58853883884092880932588588288104725689689588972a56a96a997425888253a83a8538838842982958870945883528828858840958809329880167429358892935aa942982935889742982935889991674298329894829874829848298674830989488748885302467581898758886751891238889581897581895819967481894818948718982674858188485884788758886748188848788062745881588948189748882478871898488267488848867888320764158891523a838823a88941891568968996418917588994819967418815088088358884818874818848188076148288948189618919967184881887188802674189135888948189748189481996748189488748882674888788678882453048678884880488830468867188818848688048688853067415888125888588418812888147887288874888674818848871888061788818868830671428823058888388438832888124838848848328881748238882987483884886712888188718818801673898788678881884530488883024868888088530267488848867888268880268888302674818848874888678882688802688880945231098983098823109898309885231096889189309189098321096889091892109890981042573481098848088973418810986894801998957348889732488808892573140968909629896480989019914888973109468962989609488901991689895732048688488048880248888973206488868801998026888288924537898370889853706488989078983706188968990789845838853078888370288888094523888238838852317899830988231789983709898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5102336.mids PN4.CrossLeaf.Archive.CrossStrict5102336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5102336.numeric) 111 145) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5102592.mids PN4.CrossLeaf.Archive.CrossStrict5102592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5102592.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5102848.mids PN4.CrossLeaf.Archive.CrossStrict5102848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5102848.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5103104.mids PN4.CrossLeaf.Archive.CrossStrict5103104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5103104.numeric) 0 43))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 759 194)
private noncomputable def capPart : Key.Checked := (Key.append (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 1003 21) (Key.cap PN4.Local.CapBoxData.block62 PN4.Local.CapBoxData.ok62 0 10))
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11478
namespace PN4.BankArchive.Chunk11479
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12460803; DFS class starts [5103147, 1063865, 63498]; lengths [110, 50, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(10240,12288),(8192,10240),(1184,2368),(0,2368)]
private def inputKey : Nat := 33132357878204693187823600255641042464083513171350473163699749580451816161280
private noncomputable def shape : Shape := (BankGlue.unpackShape 319 0x1074256348109884818896341881098810988956348889634828808892563109487588940980978910948809896310947897298909748891097890989563024878882488802488889632047897199978807888027888899724536898360889853601488889689360178978918896088945838853608888360288888294588538838870945288238838852368983688823618998368880945298298529829388)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5103104.mids PN4.CrossLeaf.Archive.CrossStrict5103104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5103104.numeric) 43 110)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 953 50)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11479
namespace PN4.BankArchive.Chunk11480
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12461122; DFS class starts [5103257, 1063915, 63498]; lengths [50, 36, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(1280,2560),(10240,12288),(8192,10240),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755735145557811018082515482334864409096133774490072611045376
private noncomputable def shape : Shape := (BankGlue.unpackShape 171 0x016745293088929304868889295306729882986889302968829894295838929530889370889974529829389295368993608899991672945883588929488729485882948867345885829893548848897548834889588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5103104.mids PN4.CrossLeaf.Archive.CrossStrict5103104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5103104.numeric) 153 50)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 1003 36)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11480
namespace PN4.BankArchive.Chunk11481
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12461293; DFS class starts [5103307, 1063951, 63498]; lengths [656, 193, 13]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(10240,12288),(10240,12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755931307980197205110074527134074138056326245233325703708672
private noncomputable def shape : Shape := (BankGlue.unpackShape 1723 0x3176042534167887886788816702588828802888702888098670980987098810468867887894868840980968831764808848088648088867485888788107688878809853246886708887884788768880482688824888327648886887688802788882531760425a38854838885a2a3a088425388858825a3a853a83880425689858852a6a926a96894258882536898858860425789858825a7a957a984258882537898857888094298295886709452888532189098288328880945885328888709458853288880948588107642958852930889298429852982986429852982989764298329894832989648298298096734889389788317650428823888248880288850482884880885604828828809860888675094880985098857098098788107654829885488856488987658885880976888532760415889512348888912889418815885880418915889481880641891588948199614884884887061488918961881880618919918802764189158894818964818948876189868827618886887688832765048880885088856088868876088088068880726588868825688882768888245304688671888188486880188830178878878808853076124858848848358881248884881624888298648887618818812888017688688688188307615888188156888588768880178888453024888808830288885302761888688718882788802888302788880880425631487894881098896314888188956328889638892563170948299970989109789098963157098978957898109889563207488878807888027888896327888088924536088983689853601789889068983601888984538885360888836898602457348168981098897314888188957310962989609488901991689897315098098509881098894573288897388957320648886880199802688889732088808892543708898370129888907898437898370188898453888537088883788809295483884886709542310989830988321098909189210989098423189838823109891893098809542388823189837888428823883887094523888288523189836888238838809542982984298298107629453068889308895302978829893076888892945389853608899389629548378994838997629348588929348896293588929809673548848893588973588935889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5103104.mids PN4.CrossLeaf.Archive.CrossStrict5103104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5103104.numeric) 203 53) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5103360.mids PN4.CrossLeaf.Archive.CrossStrict5103360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5103360.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5103616.mids PN4.CrossLeaf.Archive.CrossStrict5103616.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5103616.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5103872.mids PN4.CrossLeaf.Archive.CrossStrict5103872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5103872.numeric) 0 91))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 1039 193)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block62 PN4.Local.CapBoxData.ok62 10 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11481
namespace PN4.BankArchive.Chunk11482
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12463016; DFS class starts [5103963, 1064144, 63511]; lengths [430, 92, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(0,2560),(8192,12288),(8192,12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755931304987041851159487063198848103398244927581221518589952
private noncomputable def shape : Shape := (BankGlue.unpackShape 1043 0x45367401288918802158891891258882882408801891881088098704288215889189248188188240880199804888067418921588918924818918974821898248886712882881882788188376120485884858804888420988092882041891891488810880982610488488480981098488160888609880672148588918921488918972148891892199867128828818827188818853067214532488808823480880883885230168891868806788883180980882301788918688016889188318098088914588521888218889214587895723888972388899148588927145868956328889623088889919917485889967214583885302888830288884583885309883098814858845885882145885884588588148848827145885884588588148588485881748887488806721458388530888302888891485889214588588914889271458858891997148891996721488488188218818827188188188376021452318808818823788885231078880978801898108830988231788788078881838891458852188828892145388853028888308884588530988388148588485882014568985623888962889914588588485881048588809488260145789857238889728899145885885488801991488588106485889688609488098076214538885302888838891485889214588588914889261458858891991658899672134888388188218818827188188188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5103872.mids PN4.CrossLeaf.Archive.CrossStrict5103872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5103872.numeric) 91 165) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5104128.mids PN4.CrossLeaf.Archive.CrossStrict5104128.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5104128.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5104384.mids PN4.CrossLeaf.Archive.CrossStrict5104384.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5104384.numeric) 0 9)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 1232 92)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11482
namespace PN4.BankArchive.Chunk11483
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12464059; DFS class starts [5104393, 1064236, 63511]; lengths [363, 15, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(0,2560),(8192,12288),(8192,12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755931304987041851159487063198848103360465995718264491100160
private noncomputable def shape : Shape := (BankGlue.unpackShape 755 0x25430671458825888485884188128858817482882987488488671288818871881880671881881788867888306712453883883506888068885884588538838845288288325885882881245883588848588248388483881724588583884858829488754828824888529829867123488882388812882881728829872888016729829872988673898788678818843067142882388848288124888488172488829874888671288818817887880176886886788817888301762345885078880884858843588835888234858858834888625488388548882958867325488488548882588852388828873548828858829867123888328881288388172882987880176298298688678878817886885430671288288188271888188126888678880678828868830267148848818871881881678886788826718887881868806728882886884301276886887886728882788812788876888076188818818830276148834888188168868817688876888276881881868806728828827888688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5104384.mids PN4.CrossLeaf.Archive.CrossStrict5104384.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5104384.numeric) 9 247) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5104640.mids PN4.CrossLeaf.Archive.CrossStrict5104640.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5104640.numeric) 0 116))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 1324 15)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11483
namespace PN4.BankArchive.Chunk11484
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12464814; DFS class starts [5104756, 1064251, 63511]; lengths [119, 118, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(8192,12288),(8192,12288),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607661099587240292808267451980239407561629373594456274484871168
private noncomputable def shape : Shape := (BankGlue.unpackShape 473 0x02453714609890929864809899710968909689973160929896409809991096890989537109629489960942992999971096298909688973109629588960952982989019916298968894573246880688188186880268882889732160989688186882068881889573206199199168968910980968802619919961998268889732061991991689688109860988026199199199268889254370618892989071889830716298962989976188990716888984370129868918890718898370129689629891298689907168889789453702888907898370218888907898530721888972889078983702188828890728898)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5104640.mids PN4.CrossLeaf.Archive.CrossStrict5104640.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5104640.numeric) 116 119)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 1339 118)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11484
namespace PN4.BankArchive.Chunk11485
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12465287; DFS class starts [5104875, 1064369, 63511]; lengths [50, 62, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,2560),(8192,12288),(8192,12288),(0,2368),(0,4736)]
private def inputKey : Nat := 37316251727599899848384553468801082204966545066649569053298679789860910284800
private noncomputable def shape : Shape := (BankGlue.unpackShape 223 0x7095243160980989109893109678889109894360978809809830967189878809842316098098910989309678880968823109678878891098930967189818909688092453170989918931709899189531709899109893170989910989543709890983097890984370989789370989098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5104640.mids PN4.CrossLeaf.Archive.CrossStrict5104640.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5104640.numeric) 235 21) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5104896.mids PN4.CrossLeaf.Archive.CrossStrict5104896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5104896.numeric) 0 29))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 1457 62)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11485
namespace PN4.BankArchive.Chunk11486
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12465510; DFS class starts [5104925, 1064431, 63511]; lengths [151, 145, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,2560),(8192,12288),(8192,12288),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053410495616841416872724189850721353422016131451548801897086976
private noncomputable def shape : Shape := (BankGlue.unpackShape 591 0x107245361094588758894098097899610958809896317094899709891097890989563109729485889097458858891097298909788963109729498909748588910972989097899453620199188078889602199828896327019981981789788021991992188895630219919927188198188021997882188896320719919971881980719919918802199788278889972543601298588188960188893601729897588912988906178889843601298789188960188893601729897891789890617888968954360288896893602788889068984360218888960889360278882889068982954930689884379909837069989088709524361899836109899189436098983609896892436189918931609899189436189968936098968909295436898368984368983678998)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5104896.mids PN4.CrossLeaf.Archive.CrossStrict5104896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5104896.numeric) 29 151)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 1519 145)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11486
namespace PN4.BankArchive.Chunk11487
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12466101; DFS class starts [5105076, 1064576, 63511]; lengths [82, 94, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(2560,5120),(8192,12288),(8192,12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546318707445756823961053789048381293880999501368043486855168
private noncomputable def shape : Shape := (BankGlue.unpackShape 351 0x106729543067129892981298967888930671298929829788672988298943067129892982978867882989306729189298729829867298829892945307688989370298899530762988978993706298889972954360199899360199899436029889930629896899967295430889308894306888930688892945838958389729548843893892945885886097452938929309892953098930989452982938952982938909745298298295884529829829588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5104896.mids PN4.CrossLeaf.Archive.CrossStrict5104896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5104896.numeric) 180 76) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5105152.mids PN4.CrossLeaf.Archive.CrossStrict5105152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5105152.numeric) 0 6))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 1664 94)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11487
