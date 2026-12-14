import CrossFrames2037760
import CrossFrames2039808
import CrossFrames2041856
import CrossFrames2043904
import CrossFrames2045952
import CrossFrames2048000
import DomainBlock00170
import DomainBlock00171
import DomainBlock00172
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData026
namespace PN4.BankArchive.Chunk4352
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4828586; DFS class starts [2038214, 349221, 26878]; lengths [688, 65, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(5120,7680),(-4096,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693255770109739036205607601074466753599258624
private noncomputable def shape : Shape := (BankGlue.unpackShape 1505 0x40257312888128688286881384883868873128488812848088482883188481288857134688628828846088088625885808820880588836488482886482858840982809814683883688608809846883688680987314028882088068884098280981402868828802688657888588268865885884098092868841380883881302888028689288309809825738188481887348848018884838857140388838068884088380884188138838874138088388310888102868880288841881388388205312876886882878812768868876580880886488488278876588868832178881764888488768881276488848876408808804888408860880982768887648098488480985328788172808808872880883728188128887128068880288801288818805317265880886548848805888264884886485884809872688658488588628488284881726508840880880584885886540880884038788803818838805488438788381884588588642588580882580885088073889842098098209809588762584885488409809825809850980948864285882588580984280982098098317264088088048886405888058388588045885884882408860888406898065889688726488098640980980948842809826886098098172640583885880538838281885838804588583884588588640537887188488378874818885387887388805318812875888287883128788288172864888284887286882885380188837880718887880453871888378876188985381286892883618896128789288945388387885380883860889402689658892688658858820658896588806573818897381889965788738895897264098095880948840965885886095189138890958189409286882096880965885895731028688802888102688658488488284880628588288288130488804688286884883048880486888731026886488488688062882886881064285882858824884858864882880462888628588288648883104828848804888104288628828848688048688488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2038016.mids PN4.CrossLeaf.Archive.CrossStrict2038016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2038016.numeric) 198 58) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2038272.mids PN4.CrossLeaf.Archive.CrossStrict2038272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2038272.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2038528.mids PN4.CrossLeaf.Archive.CrossStrict2038528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2038528.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2038784.mids PN4.CrossLeaf.Archive.CrossStrict2038784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2038784.numeric) 0 118))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00170.records PN4.Certificate.Domain.DomainBlock00170.all_ok 1061 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4352
namespace PN4.BankArchive.Chunk4353
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4830091; DFS class starts [2038902, 349286, 26878]; lengths [193, 124, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(5120,7680),(-4096,0),(-4096,0),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839316865393825066483774993415393740058570433846236689702338560
private noncomputable def shape : Shape := (BankGlue.unpackShape 633 0x024537281882819872188109848841981983712888198712864889628894819853218817897882178978817609899768909931286789962878891627897098996287098098945731094828809488140928809286894098092868931948098419098190987316409828098964809891640980928896409809891934868948609895312768997609899726896098962809891726098960948588997260999609489909648993167209809489996720980982809891672094890954899996720958909548994098994257308804888038887380689808857031488814828848838488048381884887031689816488968963889048381884882530287888027887188188788367889670288808895301768968976898768918801762889648897628896897168981689863017288878878807128489288148948971881889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2038784.mids PN4.CrossLeaf.Archive.CrossStrict2038784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2038784.numeric) 118 138) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2039040.mids PN4.CrossLeaf.Archive.CrossStrict2039040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2039040.numeric) 0 55))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00170.records PN4.Certificate.Domain.DomainBlock00170.all_ok 1126 124)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4353
namespace PN4.BankArchive.Chunk4354
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4830726; DFS class starts [2039095, 349410, 26878]; lengths [250, 139, 0]. -/
def input : Box := [(0,2048),(0,2560),(8192,12288),(7680,10240),(-4096,-2048),(-4096,0),(0,4736),(0,2368)]
private def inputKey : Nat := 33132357879178824452688484429360763085690763004574065284279512211566909997056
private noncomputable def shape : Shape := (BankGlue.unpackShape 777 0x625713429688296088088934688296889143893688943893688971432908893290688894389329098941389389132908893298957146305888058883028880295888635088028788288502988029748882983025885874888285880295788748188829588463098098309809863509809850980983092880929841638838868388163058885808830980986309809830980987413026886858828688029678858862982983092880929813026578885878865748188874818885748388874838188826588588657887885878802965748168888748108888574818887481689882965788788578878830926886588588092965885884130880883881302689689286880296896829830928809298257129409389309992943893098941909819329897164389329098994638993629899419689196389957140932868929689093269965889296598940932882983092868909296894190938819093288689714609358858896309285890952982989463098509889630958809589941965889196395889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2039040.mids PN4.CrossLeaf.Archive.CrossStrict2039040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2039040.numeric) 55 201) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2039296.mids PN4.CrossLeaf.Archive.CrossStrict2039296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2039296.numeric) 0 49))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00170.records PN4.Certificate.Domain.DomainBlock00170.all_ok 1250 139)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4354
namespace PN4.BankArchive.Chunk4355
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4831505; DFS class starts [2039345, 349549, 26878]; lengths [51, 25, 0]. -/
def input : Box := [(0,2048),(0,2560),(8192,10240),(7680,10240),(-2048,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693952681689675897648095759442036540280160256
private noncomputable def shape : Shape := (BankGlue.unpackShape 151 0x5132976508804888058488488648588409809893729658098098296488488913729640588588052982938958804588588488294068980658896588893729409688609588098294098096889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2039296.mids PN4.CrossLeaf.Archive.CrossStrict2039296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2039296.numeric) 49 51)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00170.records PN4.Certificate.Domain.DomainBlock00170.all_ok 1389 25)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4355
namespace PN4.BankArchive.Chunk4356
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4831657; DFS class starts [2039396, 349574, 26878]; lengths [306, 115, 0]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(7680,10240),(-2048,0),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023219860178811821256424884438113746052407739039744
private noncomputable def shape : Shape := (BankGlue.unpackShape 841 0x1736520488840688806888204738883829188482884076581881388868481887688801568388368862878828788358688586828856881038880388820548843829838298548848805431881689831881588847318814828848848198312858828812588509878928587884508807388885018880381883886504296882968581884298298042967584818848875188148298488481882956178881297882981672908848298297038984809867298488297389488429706888488290568816878868858188029546587889568916298968947142909829580984298295884198192981295097897093899295098738909829540880581888407188880129788295881886435028880287892885029880297486889298352088068882073889807658188198971888502968789298029765848188194858892970688884309285880929588320958809578870388880929507898701988873652098409809824098098409809189209584880954884886509294880942918929109890929548848189634528809852809820980984509809850980929834092882098095884092980929588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2039296.mids PN4.CrossLeaf.Archive.CrossStrict2039296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2039296.numeric) 100 156) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2039552.mids PN4.CrossLeaf.Archive.CrossStrict2039552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2039552.numeric) 0 150))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00170.records PN4.Certificate.Domain.DomainBlock00170.all_ok 1414 115)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4356
namespace PN4.BankArchive.Chunk4357
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4832501; DFS class starts [2039702, 349689, 26878]; lengths [467, 93, 7]. -/
def input : Box := [(0,2048),(0,1280),(10240,12288),(7680,8960),(-2048,0),(-2048,0),(0,2368),(0,1184)]
private def inputKey : Nat := 31040410953507078708527709204726431683624479083167003990783707849795034955776
private noncomputable def shape : Shape := (BankGlue.unpackShape 1133 0x204657382918848388738294818848388538729887382968938865328178882917588588788321881788788291764888488748885328188291689832861889629178989465738887388857887388865328829018883280882907188885382983860889046571438688328588258856886883482884828588418813868838688743188128883128088288120880658858868828098418831881280888573148288814828098482884388381987364818896418812809828894386893689619896531275885887568804888458858088278875848848588127568804888458858088756088088046886388846886884658809856880689688725848856884688098248588468856880983172648088088046588865888468865888248088408806896887248688409860980982488480981724065888688605885880884065387a8a5388387886538878858860a53828aa0358689528188a538838689420880675889968820689688065738897a99658789589724098609884096588860958809189428098209809658885312678996709899286789912670989976094989927689876099964899631728098972809828489172098094899720980948924994899465704188138884884801888740880381888480388857038488808870368864889688480689865013728887285848828488378872858848813878838788037128688288128887126884688658882848688148286884828873188128828838188503128881728887883818860371888712888188387889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2039552.mids PN4.CrossLeaf.Archive.CrossStrict2039552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2039552.numeric) 150 106) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2039808.mids PN4.CrossLeaf.Archive.CrossStrict2039808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2039808.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2040064.mids PN4.CrossLeaf.Archive.CrossStrict2040064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2040064.numeric) 0 105)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00170.records PN4.Certificate.Domain.DomainBlock00170.all_ok 1529 93)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block26 PN4.Local.CapBoxData.ok26 254 7)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4357
namespace PN4.BankArchive.Chunk4358
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4833634; DFS class starts [2040169, 349782, 26885]; lengths [284, 246, 20]. -/
def input : Box := [(0,2048),(0,1280),(10240,12288),(8960,10240),(-2048,0),(-2048,0),(0,2368),(0,1184)]
private def inputKey : Nat := 31040410953507078708527709204726431683631125324557976588406579004832693108736
private noncomputable def shape : Shape := (BankGlue.unpackShape 1099 0x40296574165838929088658829815629088290882906389389638985629829829368894168881658293892909865882938974129038938929389129036548878875888936588788929309688941088812903893892938957142909829096389942909829096894198192909874612909829896129093892909389946198961929892965704188158298588481884801888740188801293892938918848018885704812988804888704688612988199486884806898290651752960348894838903488934889290346584828788287886528828a281389894368893658088088942956088098063899638982956038980938903675828899936889756293098929309892930946886889429568389368895629389293892930968897129403657aaa572848a482887a48a936570488887a850788870688889036a5213898aa93650a28aa50281a886a99294309658815889930965109891a91586899914290367588999367588878892903657a9a9936570288887a957889942930968892930965881899512976093999929763095889964098093899617290934599999729309489942909399996501756298298294389389429588568829389756882948389458858298175829848875884880712943658889635808893088929436889365888914293892936889429389293688971429389296884298293891482984829850176293899648298972963899296897168981880671293489929389142989489967138981889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2040064.mids PN4.CrossLeaf.Archive.CrossStrict2040064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2040064.numeric) 105 151) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2040320.mids PN4.CrossLeaf.Archive.CrossStrict2040320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2040320.numeric) 0 133))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00170.records PN4.Certificate.Domain.DomainBlock00170.all_ok 1622 246)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block26 PN4.Local.CapBoxData.ok26 261 20)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4358
namespace PN4.BankArchive.Chunk4359
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4834733; DFS class starts [2040453, 350028, 26905]; lengths [39, 42, 0]. -/
def input : Box := [(0,2048),(1280,2560),(10240,12288),(7680,10240),(-2048,0),(-2048,0),(0,2368),(0,1184)]
private def inputKey : Nat := 31040410953507078708527709204726431683631125223145928570148587178564184457216
private noncomputable def shape : Shape := (BankGlue.unpackShape 161 0x34209658858809651788917889518917889260951891388909581890965109891738098098951098916380989940929651709889174888951788917098890962951097889109748889295109891609899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2040320.mids PN4.CrossLeaf.Archive.CrossStrict2040320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2040320.numeric) 133 39)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00170.records PN4.Certificate.Domain.DomainBlock00170.all_ok 1868 42)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4359
namespace PN4.BankArchive.Chunk4360
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4834894; DFS class starts [2040492, 350070, 26905]; lengths [123, 75, 0]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(7680,10240),(-2048,0),(-2048,0),(0,2368),(1184,2368)]
private def inputKey : Nat := 33132389798781539661111850331351910237613583743425657704602386542071623204864
private noncomputable def shape : Shape := (BankGlue.unpackShape 395 0x14302658896574818897481889926588588657888588029675481689848188992965788788578878830265738291889738294899965713482868942868925886588934884828688973418894128889992657887388958965701388388188488704894899570388889029657416582989658829812965909892965838938997412909389293899992965704188129588298488480887041889489957048198809894309268865885880929658858830926588589651891789958909296517889710989951899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2040320.mids PN4.CrossLeaf.Archive.CrossStrict2040320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2040320.numeric) 172 84) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2040576.mids PN4.CrossLeaf.Archive.CrossStrict2040576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2040576.numeric) 0 39))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00170.records PN4.Certificate.Domain.DomainBlock00170.all_ok 1910 75)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4360
namespace PN4.BankArchive.Chunk4361
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4835289; DFS class starts [2040615, 350145, 26905]; lengths [21, 86, 0]. -/
def input : Box := [(0,2048),(0,2560),(8192,12288),(7680,10240),(-2048,0),(-4096,0),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839316865393825066484471904995330603976938670784567026181488640
private noncomputable def shape : Shape := (BankGlue.unpackShape 213 0x251329760989993297609890948993612970948992970989995173209699096459098990962945098099999732609488909645889909629458858993094628896299909462989629589961730924599954098990942950989997309452989909452999934095999459999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2040576.mids PN4.CrossLeaf.Archive.CrossStrict2040576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2040576.numeric) 39 21)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00170.records PN4.Certificate.Domain.DomainBlock00170.all_ok 1985 63) (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 0 23))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4361
namespace PN4.BankArchive.Chunk4362
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4835502; DFS class starts [2040636, 350231, 26905]; lengths [407, 122, 0]. -/
def input : Box := [(2048,4096),(0,2560),(8192,12288),(7680,10240),(-4096,0),(-4096,0),(0,4736),(0,2368)]
private def inputKey : Nat := 33132357879178824452688484429406435011857353720767930435301896055931292108800
private noncomputable def shape : Shape := (BankGlue.unpackShape 1057 0x4625701483894838948188480188874018880138938918848018885701468865838838846886388388418813888401888016886881887401388388188013628828862982983288688138838840188801388388188257041881389848804818887046896389948689480689857014388368968943883689689418816898041881388388481887046188961385883889468961889406898061889689625710329688938903296889389103294889483890368893897310296488488688029486884889013482989348893188950176532884883428828842982983248848588429588582984638838865388328829832882958873658288284886584884298588463883883688658829871465888368858865838838814388368868848388701364258858788258850788807388884285882588580689846295808829580886295071888807188488829507888067889834628588288625885882858846295882958862958188295881364828848846886298834688688468865888014328688629829836285882858962958829589432886883628828862958829814388368868843883868825073291889132989389731889318890367129881889976389963899501736284889642982989364829894689629897362889648298934689689468968971638893689689164889388067132489458994295899345899458991348948934894899673148981489814893889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2040576.mids PN4.CrossLeaf.Archive.CrossStrict2040576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2040576.numeric) 60 196) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2040832.mids PN4.CrossLeaf.Archive.CrossStrict2040832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2040832.numeric) 0 211))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 23 122)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4362
namespace PN4.BankArchive.Chunk4363
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4836559; DFS class starts [2041043, 350353, 26905]; lengths [104, 86, 0]. -/
def input : Box := [(0,4096),(2560,5120),(8192,12288),(5120,10240),(-4096,0),(-4096,0),(0,4736),(0,2368)]
private def inputKey : Nat := 33132357879178824452688484429406435011857353517943834398785912403394274803712
private noncomputable def shape : Shape := (BankGlue.unpackShape 379 0x3460925718987189857148388918971483889189095271898170980989273888173809889620951738838891738098388909517309809838098917309809830980989095213878891370988097889237881788916378870988994096257148891897148389948857109891488971480989148895271098948817098098927148894887109891488960925173688938991730989309899517093880938891709348848809388909251709809891736899389951097388891670938809899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2040832.mids PN4.CrossLeaf.Archive.CrossStrict2040832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2040832.numeric) 211 45) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2041088.mids PN4.CrossLeaf.Archive.CrossStrict2041088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2041088.numeric) 0 59))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 145 86)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4363
namespace PN4.BankArchive.Chunk4364
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4836938; DFS class starts [2041147, 350439, 26905]; lengths [213, 163, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,12288),(5120,10240),(-4096,0),(-4096,0),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746357856766682657392119822270558503292667693511130409152299008
private noncomputable def shape : Shape := (BankGlue.unpackShape 751 0x1340625748188974838895746881689688974188138838899625789857481889748188990625731288812848689688973128881489489957134689629894609896258858098936488488648285884828098973140989409894109809899962571388388973188489957134884806888380488897134894893088048989940625748138938997481389895746881638896889741881309809838899625748897488957480188897480889529748019889297480889062571346892968993648848899741329893899957146309858098963509809288509909994630985883098098635809850980983092880929897413092880968930980968899962570148389483891889740188899570146886388388468863883884188138889740138838818899295701948398481889934609258857897890952978929860925718997189951738899173889909529199946092588578978909527897488928789096257109899714899957109899714899925719999517098999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2041088.mids PN4.CrossLeaf.Archive.CrossStrict2041088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2041088.numeric) 59 197) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2041344.mids PN4.CrossLeaf.Archive.CrossStrict2041344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2041344.numeric) 0 16))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 231 163)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4364
namespace PN4.BankArchive.Chunk4365
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4837693; DFS class starts [2041360, 350602, 26905]; lengths [661, 117, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,10240),(-4096,0),(-8192,-4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754362005607678319200665312217755452645143472058391624433664
private noncomputable def shape : Shape := (BankGlue.unpackShape 1555 0x3540267388871588814888671888715888148882673888713888388678871883880261587885881538837887883788587886158388588153883788788583882637887887380880188863858805818828840267148583884838814888713485884858088348848588148385884838867158483885848814884887134858848580883488485881483858848388276481884088380886488481887648588013888864884808802615738838873488480883488480887358858488358858488137580884588580987508804288288488548098409809837584885848875840980985488480986157388388732882488934884828957887382893848813758288528809857289488720488894098209893758288582885788724889482892671580388838810488838813788075884887887380883808867508801888518810888013788587883788788738838850426738838873581885818834884886738987318893188926538813883885138838813784887848837887886538913893895138938913278899328994267388873088088388678873893892635885883058188805818886358893058889402675148848814838848388418815838858871453883808853883028880288843858853883098098413883881358858098385886751389814838948389438915883897143588953893088943895389389431889135889389276348804888043883188188388648388480388876358890348188938964838948038980265173808848388738838817340880880488488438088308808873488480984388380981573048880488488438098309809873042882868942882880426896892689689428828843098098309288092887534880983409809809488543883809843098098309809865137889738938917320889943893289973289943893891537208894828997230488899430989230989953782899723488994389238992653788078880713883881488388738838801753883848834885848873588588348858837188188718818865307888907318893188937889053188913788973893893587889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2041344.mids PN4.CrossLeaf.Archive.CrossStrict2041344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2041344.numeric) 16 240) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2041600.mids PN4.CrossLeaf.Archive.CrossStrict2041600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2041600.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2041856.mids PN4.CrossLeaf.Archive.CrossStrict2041856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2041856.numeric) 0 165)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 394 117)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4365
namespace PN4.BankArchive.Chunk4366
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4839248; DFS class starts [2042021, 350719, 26905]; lengths [361, 293, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,10240),(-4096,0),(-8192,-4096),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839316473068980294109719888617872459305607976243828327727513600
private noncomputable def shape : Shape := (BankGlue.unpackShape 1307 0x30425671348858488384881938897316480989648891640980958896409809891936894689609895617328858289973828938891736098964098209899973268968964828993486894689689521365878996578970989936788965788784889136258889652892789993628896258899231709658899765889609891765094890948899765098094889640980989132709689909789276509809899932768960989768909827658098964858899425760381881880319899064889689703188148689488381880148388388188570638838198386880689689703188168948838188013848838818825031678897886158878893188168983017868978817887880176598946896997689488178878850312882886218892993828903127888788127868997289289318812896890452671358488548848098348588485884319819819388967135848893289931948899271640938588093582985829896430980983095880958994196388919630980989716430989325809899964328992358899919436899362999952615378970989370989709288953788784883709848870984809996153289923098995238992378899921675309488094288288309909429999976350990948850949809498963409598095984099991265709389970934899999276530989309899634588580999994256703488488388038838807997398970146388963889468936896993188188041689816388938848188506738938973199997638993897013648899348893188904389138938938925063158788788158788788199361889618819801736584999658488936996485899736588965889364889649891378876894883788788506325889921999326899901237689699993278899312897889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2041856.mids PN4.CrossLeaf.Archive.CrossStrict2041856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2041856.numeric) 165 91) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2042112.mids PN4.CrossLeaf.Archive.CrossStrict2042112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2042112.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2042368.mids PN4.CrossLeaf.Archive.CrossStrict2042368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2042368.numeric) 0 14)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 511 293)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4366
namespace PN4.BankArchive.Chunk4367
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4840555; DFS class starts [2042382, 351012, 26905]; lengths [219, 122, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,10240),(-4096,0),(-8192,-4096),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746357464441837885018064704180757264690546506150075503994748928
private noncomputable def shape : Shape := (BankGlue.unpackShape 681 0x634052687488968748892764884819897648848198952768887688827688876888502671889719388967188971989267887108889678870889026714858388483889719348848588967148583885848897193488485889276148881048880889761488810388808894052687488968748892764818848198976483894831989952768887688827684888768488850267584889719385889675838997193899267388873088088967887389902674158881583809858388971943858853883098099967415888158389583899719438953893899276438805818880418813888388976348890438913898389934092570689897048198895706898970481988909257031986199938997019388138889570319868938897019388188940925764808899740880198895706893899740880399890925706319948893968997019438938919895706319899368999701934999319999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2042368.mids PN4.CrossLeaf.Archive.CrossStrict2042368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2042368.numeric) 14 219)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 804 122)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4367
namespace PN4.BankArchive.Chunk4368
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4841236; DFS class starts [2042601, 351134, 26905]; lengths [149, 136, 0]. -/
def input : Box := [(0,4096),(2560,5120),(12288,16384),(5120,10240),(-4096,0),(-8192,-4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544749408066393292002218745584506697970431235409090420162560
private noncomputable def shape : Shape := (BankGlue.unpackShape 569 0x73642095678878871688918950968788091768889520916878890961891890921768868891768388688909245173880989170980989513788098913788098945173888917388895138289913098098965240967887388809638813889409687880963891389940927168098916889716838991688909216738838809388916378893788990924517309809809891709809895109388910938894517389389917098098951093899109389963409257887885878852097688809688092176888917688894092578876888578876888509268718996878909271688916899176809868993409257189971899578918909251738899170989951789917098994092571098997189957189971899092517099991709899517098991709899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2042368.mids PN4.CrossLeaf.Archive.CrossStrict2042368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2042368.numeric) 233 23) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2042624.mids PN4.CrossLeaf.Archive.CrossStrict2042624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2042624.numeric) 0 126))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 926 136)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4368
namespace PN4.BankArchive.Chunk4369
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4841810; DFS class starts [2042750, 351270, 26905]; lengths [356, 50, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,7680),(-4096,-2048),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452405021329603519022847292292293695869403271282688
private noncomputable def shape : Shape := (BankGlue.unpackShape 811 0x0527134608808865808805888460588805888650880288288052882788788582883468865880984609809865809809588416388388683881630880588830980986385883809871346588088658088058884658088028986508802898025889582893468865882884658828965828920989146388388635885808830980984688638588382892713406288288688062588588258858862882884062885886288288062574888748885748887488852788788274838887488862588588258858834098096884096880962885884130880883809813068968806288968588309809688714306886880268896828930625888258886288288026574888788578874888962588925889436886098098360980986209890928914308808830689688026899682894388309862890985274103888038881306888068883088068884188103888038887140688830688806888406888308806888418810688806888271403888306888062882886884038883068880688841881038880388871403888036886289289388403888038688388418810388803888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2042624.mids PN4.CrossLeaf.Archive.CrossStrict2042624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2042624.numeric) 126 130) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2042880.mids PN4.CrossLeaf.Archive.CrossStrict2042880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2042880.numeric) 0 226))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 1062 50)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4369
namespace PN4.BankArchive.Chunk4370
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4842623; DFS class starts [2043106, 351320, 26905]; lengths [310, 66, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(5120,7680),(-2048,0),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023219860178798528773647891040804077126389180940288
private noncomputable def shape : Shape := (BankGlue.unpackShape 751 0x2137654088088402882880288288054884288288548848288645808850880288288409588095887654028828802688688288402738688688738688688278878802318856881688688318856881688688238108883858018880542381883818823818838188423871888381789823815878983815878958845288238838852882380883808864508802878928850288288027386889738688927887884095828809528823887883765480984098098094858864588580984098098765409809840928809288540980980942882886458098509809288409588095828813756028828802882880642882882488488264884886886548088408802888409809588756240880889204388388488926406588387887880358188568816888583880438188381588848388965408802898402892890271388899278894092588920958893756248882886428820988209809864588582884098580987652488942098920989254809840980989645828952892098942098920989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2042880.mids PN4.CrossLeaf.Archive.CrossStrict2042880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2042880.numeric) 226 30) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2043136.mids PN4.CrossLeaf.Archive.CrossStrict2043136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2043136.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2043392.mids PN4.CrossLeaf.Archive.CrossStrict2043392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2043392.numeric) 0 24)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 1112 66)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4370
namespace PN4.BankArchive.Chunk4371
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4843374; DFS class starts [2043416, 351386, 26905]; lengths [821, 199, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(5120,7680),(-2048,0),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445606047206357573674269668019254899989378530033664
private noncomputable def shape : Shape := (BankGlue.unpackShape 2039 0x21376402538838788538788387882588588052381883818823817888318817887882583878853883818804258388583878825388386895388386188942588588258858388406258858896288288062538838853887388996258858825895897406523718887148588485884818873188148588488438838188273188418810288809838481887314888148068884809848381882537887148884883718887164889689481985378871488819873188164889689194886257384884887384808848857384884887384818848388253878873806888388538788763808884868960523175884887881756882088048884580885808875688284884588588317588588788175688048848845808856880887568848098458858823172688648884828872868848817402688688286886208805888028828840288802689689286887409688628098288409809688317648088088480887486884881740658838865888605388382885880382888406898065889688746098098609809840986098098523018880175888788188301888017588878818823701888088071648884881488871881883017887887880176488848874888718818802531689816709899678893617897889617092889709848995316898167098996788936178978896170948997098489925308801689883608896017888895308801689886308801788889406257488974889574889748899625885885288288065273188148588488973188148588488927318814894899731881489489996257380888738018889573818887381889257388895738889376409288092588588409288092858840968860928809288740962518918951891895288218918960952138891388921387889138788909251891388951891689940962885880962588581895288913764025387883878858825885880253818831881788788538938925838088588042583885882538838689588425888258858840625888962882886025789789588258858809258987640257318814858848848381887318814828948848188925738488488738481884889205317588588788175289208895688482897582895848831764880884868876884881726408805888048889420889260888972468860988948268895301888017887881883017888801768848876888178889024531881748897887318816488968919853168981672899967889631789817209899728989924538788760888688538018886038188899406257488978999625889258896025731881485888973188148948999257381888738188990925789997364092880925885884092880928864209581899209513889138788994092581899209518916899934609809860928809288462098909289620958890925899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2043392.mids PN4.CrossLeaf.Archive.CrossStrict2043392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2043392.numeric) 24 232) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2043648.mids PN4.CrossLeaf.Archive.CrossStrict2043648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2043648.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2043904.mids PN4.CrossLeaf.Archive.CrossStrict2043904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2043904.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2044160.mids PN4.CrossLeaf.Archive.CrossStrict2044160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2044160.numeric) 0 77))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 1178 199)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4371
namespace PN4.BankArchive.Chunk4372
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4845413; DFS class starts [2044237, 351585, 26905]; lengths [285, 24, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(5120,7680),(-2048,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693952668397193123130616307275734028816238592
private noncomputable def shape : Shape := (BankGlue.unpackShape 617 0x52137065848848868804688688488706548842882884588582885848804688658288588486887306488488488065848848588488304868880468865888488137056882488858806488488488075688264888964858848289758289488730568868858805688248895868830486888046886884882713064288258858842882886488488064258858788250880387888580387888425885882588588642882884883064828848288648880642882588588458825885886488488103468862882884628828862588588258958934868846886883046886884880468862885894868817036428825888248886425889258038889245885889634884828938289034688628884628928962588925899638488384887036482884886428925889428928963488488382890348688468862892896488388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2044160.mids PN4.CrossLeaf.Archive.CrossStrict2044160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2044160.numeric) 77 179) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2044416.mids PN4.CrossLeaf.Archive.CrossStrict2044416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2044416.numeric) 0 106))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 1377 24)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4372
namespace PN4.BankArchive.Chunk4373
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4846030; DFS class starts [2044522, 351609, 26905]; lengths [243, 209, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(5120,7680),(-4096,0),(-4096,0),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839316865393825066483774993415393745010406148851483703622254592
private noncomputable def shape : Shape := (BankGlue.unpackShape 903 0x045271340968909689409689096288934098609894096890968919348098409809689173409860989409689096289997346896288946289962098994386893689628992716340980958840959909528829896340980984588509809891946388963858897164309850980983095890952898964385883098509809891946896385889523176094288288997609488960948891760942588589528829999760942885828896094828891367092588899672094589588999367209809809488976209488996420989209899216370945899970954238809999996370945899409897095428899409589991637092589489970925499999967309248980925489993409894095899945270134884868934884868913848838801483884838814888710368964889689036896896891048388804868982710634884858896488960384888910486896890689876104838588488048388891604888964889520137648896897642888964828993768968976488964889163788788967388890136788967289299963788728948896138788788926013758948975489948973489548993848917388388738838896107328825899348948973883880732882589938489738889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2044416.mids PN4.CrossLeaf.Archive.CrossStrict2044416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2044416.numeric) 106 150) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2044672.mids PN4.CrossLeaf.Archive.CrossStrict2044672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2044672.numeric) 0 93))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 1401 209)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4373
namespace PN4.BankArchive.Chunk4374
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4846935; DFS class starts [2044765, 351818, 26905]; lengths [528, 125, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(7680,10240),(-4096,-2048),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452405021329616811505629237487539438179478587588608
private noncomputable def shape : Shape := (BankGlue.unpackShape 1305 0x025741653880388388035828858788358858863588580983098098165302888028883027486888748882880274868887486888278878803527887882748188874818885274888748882748168988748168984883528827887885288278878865309809830980928830958288095828846138838813809838816538830880880935885886358858830980987410367588857887886752888857887288836758885886758885883096880968813065274816883884887481688848827481388887481388885274813888874818882748168968948874816896894886527488874888274888748885278878827480888748088806572481688688481688688248848872481088848108882848857248109884810988284887248610988941881609896892488481986572488480882887248848848852788748887248088486882883096528828852882880965288728885288288413088068983098098103672889967485889936788588678858830968809688571463580889302892899653088930278892899302587488895289289946358893289965328993209899320989941638938963893891635808893092899635889328997143026788588926889932065748188874818885748188874816898865788788578874888994326809899362095889209588994130889328991302689926889932680989952740168388688168880165838835885886583883881388388406888016388388688138887406138981389838901658389328996389389318894308890163893896883892740136886883881880136285885828865288858288362885886588588163883883884018880136886883881887410368898038981036289289936889063893289968841389389103688938903898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2044672.mids PN4.CrossLeaf.Archive.CrossStrict2044672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2044672.numeric) 93 163) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2044928.mids PN4.CrossLeaf.Archive.CrossStrict2044928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2044928.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2045184.mids PN4.CrossLeaf.Archive.CrossStrict2045184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2045184.numeric) 0 109)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 1610 125)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4374
namespace PN4.BankArchive.Chunk4375
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4848243; DFS class starts [2045293, 351943, 26905]; lengths [766, 235, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(7680,10240),(-2048,0),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023219860178811821256427360355971248675914698997760
private noncomputable def shape : Shape := (BankGlue.unpackShape 2001 0x176534026858868828802685818868581882688688402685886858788288026858188685818826886884302675848188488715848388584884815888675848188488751881483884884818827680488848688768485884868802675848188485887548188418810880984858188657887481884887548188418810389884858188267588870584888488675888705848884883025613888138788388163788748848837288488704884884809863788788378870984885613888138788388163788748848837088488704888480986378878837887488488256801888016388387886838816888568018880617888138838868188025617888170884809878488617048848848038887488480981704388328884388388409809388709388409809856178881708848098784886174088038984088038987483894838917034889348894098093897093894389098256088018880617888178878868188560880188806178878817848878861881883054265878896587889215689368968958386895689136896893868942713485884588568909834884858841981938871348588458856890983488485884198193882135789709895670989970929893578878488576896897098480981357897098956709899709288935788709848857689488709848098542078880688820158888058188842701388880488870138888480882013878838788138880138587883878818805426587188896587188892568916098968956891609896389942714568909856890968945809856890984198195809871456890985609890938945838956890984198195839921560978997093248849846896899560978897093288689409809388156097389997093299995673894889709369994098093895420687898068788820581888058188842071485888481887880741881588848188788201578488738848857887881788801538973894885389788158886453028880288830274868897486889288072486884868897288853026878968789288026878968758892688688302765814888194838897658148881958488927658801888488765880488848802765848188458198519819099976584818845819851981938992765880485888489765808804858884868840935288278878852887288830952701988970689882701988098701988098095270689897068980992701988970199997653409809288409288092883409218918909215809891580989409217889178890921580989158098935094288288094218982109891098909542882884218918912098098964530980983098092885309809288309218918909217889178894309588095828830952882880952882189189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2045184.mids PN4.CrossLeaf.Archive.CrossStrict2045184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2045184.numeric) 109 147) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2045440.mids PN4.CrossLeaf.Archive.CrossStrict2045440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2045440.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2045696.mids PN4.CrossLeaf.Archive.CrossStrict2045696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2045696.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2045952.mids PN4.CrossLeaf.Archive.CrossStrict2045952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2045952.numeric) 0 107))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 1735 235)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4375
namespace PN4.BankArchive.Chunk4376
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4850244; DFS class starts [2046059, 352178, 26905]; lengths [102, 81, 0]. -/
def input : Box := [(0,2048),(0,2560),(14336,16384),(7680,10240),(-2048,0),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023219860178811821256429836273828751299421658955776
private noncomputable def shape : Shape := (BankGlue.unpackShape 365 0x17653240688806888992430658718887581488848188687889305618813898167389488328996788389568806188188899250341587895885188123899893480889034173488997389813258789993258899934071888801389389899645302898930274889928995320688899230765818819897680888994320958899209357887019889997653240980989923409809158899923540980984098091899964532899320989953209899230989943209899230958899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2045952.mids PN4.CrossLeaf.Archive.CrossStrict2045952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2045952.numeric) 107 102)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00171.records PN4.Certificate.Domain.DomainBlock00171.all_ok 1970 78) (Key.domain PN4.Certificate.Domain.DomainBlock00172.records PN4.Certificate.Domain.DomainBlock00172.all_ok 0 3))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4376
namespace PN4.BankArchive.Chunk4377
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4850614; DFS class starts [2046161, 352259, 26905]; lengths [418, 81, 4]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,8960),(-2048,-1024),(-2048,0),(0,2368),(0,1184)]
private def inputKey : Nat := 31040410953507078708527709204703595720541183725072547333130018551119870967808
private noncomputable def shape : Shape := (BankGlue.unpackShape 1005 0x065274136886588088368868813568806886886508802848828850288802848828835688688658098580984138688388136886580880983688680987416583883858836886881356886088088560880886024888288024888288358688568860980984168868813688658858098368868827413088028788288380981302658886588588268868802654878878875848886548738887a8754884838a485882658858865488788758883092880926886588841388813028880728897288830980987413088074868887883809813065288788258858865885880652487a84878827a87488825748887481888578874888654828872888258788588309688096588128894138881307898076899788309809852713409860989409809628893486894098096894198193809871340986098940986095889438689368960989419819386892761430980983092880952899438098309809588946198961938598971643098098309588095298896438588309809588941968961938588965274013888801385883881884801388887401388880138588388188480138888274013888801328862882883868813888480138888740188801386588838688188480188852701384883881880481888701483884881880481888270641881388819864888408806188987601483884881880198846896018889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2045952.mids PN4.CrossLeaf.Archive.CrossStrict2045952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2045952.numeric) 209 47) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2046208.mids PN4.CrossLeaf.Archive.CrossStrict2046208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2046208.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2046464.mids PN4.CrossLeaf.Archive.CrossStrict2046464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2046464.numeric) 0 115)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00172.records PN4.Certificate.Domain.DomainBlock00172.all_ok 3 81)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block26 PN4.Local.CapBoxData.ok26 281 4)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4377
namespace PN4.BankArchive.Chunk4378
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4851621; DFS class starts [2046579, 352340, 26909]; lengths [706, 170, 141]. -/
def input : Box := [(0,1024),(0,1280),(12288,14336),(7680,8960),(-1024,0),(-2048,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560632216248561154036647060735576678909268843881388064768
private noncomputable def shape : Shape := (BankGlue.unpackShape 2033 0x5213756408828802882880462838828826886385888428688286884568806896885608809802689638892868875640288802858828804285838828583884288288406256883848a5684884788a2387188837887148884886248588485838828380880625386883188a53868aa2381285888315888158a58a26583808838088653883088a380188846508802878928809582885602882880928806273858a97568838a99627887583888287388837564882848840968820980984658858856880968875640980980948846092880928809628189288465809850980985609809809628828813756408808804884880462388828862385883882884628886288288456886088098560880980628896288875640288802588828804258882583888428828846025684884788a5688487a8258487885848802378847881789838481882038880880625638838aa568388a2315888158a58a3188158a5886256883088a5803888238018880388846508807288978850980978856028880928806275688a975838a9962758088878827888375648848846098098096884568868856880968875640980984098098460928809189096218982884568860980985609809860912889091892317406253878838a5387a8a23858788358857887689862588538838788238838588602538aa5aa25838a5380a8a0238586a9358689516898a23858838586a94026896758899268868806253883885387a97a99625885788789258958974096285882886092588581890928189409288096288288174062aa25374888748a48a37a488a5371a8488aa625738a488a57a48aa2538078887380a848857380a84808870a68848a06a2531a288aaa62aa25308801a886a95301a88aa402675488a9967a992675888758886758887588806257a9aa9625738a87a957a488a2573888957038a88974096251891895178891a9215889158788909625138a91a951a9a21586899153886a994096287882880962588517889178992158991589917340652387a8387a82a38a2358857887a8538838788652388388238788388258388583886052a38aa52380a8380882a38a0235868951a8a35885188a238586893858689406a25731a8a4388aa573188a4838aa6527a48a470888aa257038a84808876a0a848a570388848876a86a806a2aa6a250a38aa503188a388a34067528828899675888758880652738a97388927a97a99652788872889258958940672a548aa996752882884858875288288598062aa96527a48870a882aa257038a88957038889973409651891891288960951288912889091288940965127888912a8912587885889609512a38a91a9092150986a9915868993409688096588158994096715889871588980961528827898921589915899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2046464.mids PN4.CrossLeaf.Archive.CrossStrict2046464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2046464.numeric) 115 141) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2046720.mids PN4.CrossLeaf.Archive.CrossStrict2046720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2046720.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2046976.mids PN4.CrossLeaf.Archive.CrossStrict2046976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2046976.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2047232.mids PN4.CrossLeaf.Archive.CrossStrict2047232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2047232.numeric) 0 53))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00172.records PN4.Certificate.Domain.DomainBlock00172.all_ok 84 170)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block26 PN4.Local.CapBoxData.ok26 285 141)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4378
namespace PN4.BankArchive.Chunk4379
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4853654; DFS class starts [2047285, 352510, 27050]; lengths [47, 88, 0]. -/
def input : Box := [(0,1024),(0,1280),(12288,14336),(7680,8960),(-1024,0),(-2048,0),(1184,2368),(0,1184)]
private def inputKey : Nat := 31040410953507086140616163902556456413648299888087503160325654728849439604736
private noncomputable def shape : Shape := (BankGlue.unpackShape 269 0x52317609285889976092889648098917609245985984580985999976094288592989640980929891367095848899760954829949298993760958896480989760945885889640980958892613709248945899970945286098999937094288940989709452889940958999617309459990954269969999973094589909452889934098940958999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2047232.mids PN4.CrossLeaf.Archive.CrossStrict2047232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2047232.numeric) 53 47)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00172.records PN4.Certificate.Domain.DomainBlock00172.all_ok 254 88)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4379
namespace PN4.BankArchive.Chunk4380
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4853923; DFS class starts [2047332, 352598, 27050]; lengths [341, 28, 3]. -/
def input : Box := [(1024,2048),(0,1280),(12288,14336),(7680,8960),(-1024,0),(-2048,0),(0,2368),(0,1184)]
private def inputKey : Nat := 31040410953507078708527709204726432032073622810210466495136808483432643445760
private noncomputable def shape : Shape := (BankGlue.unpackShape 743 0x65201375688488485887568488462888286884586885688286883758488488756884688288458858817385883848873858838801375688488485887568846886288845885688688735848856884868834884588588173858838488738838820731462882886285882884688628881462588580882088058886258038885038880a82058880586898462882886258858828813428862882884628828862588588285893486884688628828871364888648288488348848688134884868838488017364588582884588288645288208885203888820a80a84258858820586898058883486588846788788652882882589589734688658886458851882884288288348688468861588828817368864884883488486887368864888384885203167889788176488964889764889688138678883878801367889675848848893678896788789163888638882603172884897881745899489748948931887188188960173589548993489489738489384891738887889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2047232.mids PN4.CrossLeaf.Archive.CrossStrict2047232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2047232.numeric) 100 156) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2047488.mids PN4.CrossLeaf.Archive.CrossStrict2047488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2047488.numeric) 0 185))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00172.records PN4.Certificate.Domain.DomainBlock00172.all_ok 342 28)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block26 PN4.Local.CapBoxData.ok26 426 3)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4380
namespace PN4.BankArchive.Chunk4381
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4854667; DFS class starts [2047673, 352626, 27053]; lengths [449, 166, 19]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(8960,10240),(-2048,-1024),(-2048,0),(0,2368),(0,1184)]
private def inputKey : Nat := 31040410953507078708527709204703595720547829966463519930752889706157529120768
private noncomputable def shape : Shape := (BankGlue.unpackShape 1267 0x0652741658038885088038886580985809816503883880324878848788248848788328828850328828838803248788487188824884878832882886509809388509388093884168868816508803888095886580980958874165803898508803898658389583891560389389032899389603248788993289903248788993289956389098609389093894168098688165088038985098093896583895389389274103748288874865882888372888748688809388103625487a8a54788aa27548188486a94858875481a848a48588654728882aa7a48a2754818848a48588754818848a48588362548788788548708887a82758887584808848865248848788728a8275888758488488093625885882818965288288287884170888810734862889486288997368868838809388741037482898937488893098910362548aa92754818848a4858899365248788972a982758480884889909362588921588999417088881037486289999376888930978895274109638890968910963285985928990963288894198196098971409638996093589994638996093899419819638992764109588509809810953289288392885093990939894619896195098098976410953898509809810953299932899509389093899461989619509809896527041688815688638885868848158884088016888874016888801568863893895868815888408801688688188274013888801362882886288288368868816888480138888740138988013658828996389389138984801389885270418816388968948188480188870418816389968948188480188827064188135888388964818894088061889876041881539938958848188049198946886018889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2047488.mids PN4.CrossLeaf.Archive.CrossStrict2047488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2047488.numeric) 185 71) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2047744.mids PN4.CrossLeaf.Archive.CrossStrict2047744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2047744.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2048000.mids PN4.CrossLeaf.Archive.CrossStrict2048000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2048000.numeric) 0 122)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00172.records PN4.Certificate.Domain.DomainBlock00172.all_ok 370 166)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block26 PN4.Local.CapBoxData.ok26 429 19)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4381
namespace PN4.BankArchive.Chunk4382
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4855936; DFS class starts [2048122, 352792, 27072]; lengths [531, 274, 164]. -/
def input : Box := [(0,1024),(0,1280),(12288,14336),(8960,10240),(-1024,0),(-2048,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560632216248561154043293302126549276532139998919046217728
private noncomputable def shape : Shape := (BankGlue.unpackShape 1937 0x5217564032858828588328828803258688586885826886883288288043258488584818825848858481883258128885816893882581298858168968943285882858832858828588046325684818847a8a5648848788a2568488a56848aa3271458858a4858848198714583885388a458858a419819588274188158a5884819847158a819871a58a19588632aa2aa32152838098a5388328aa1537a909aa53788098a21529098a52909829a1a53098098a463258480a856884788a258048a856884788a320718888074818848878820748888047887588886325068880a18856801888a2506888a50a8a32015828a5881880158a583881882015829a58880158a58a58188465032888388032748897485889724884858893288728885093288809328828856032588586882588586883288288093287892878906327568198a97a9275688a97a996327580188887580a848927580a88758a488327019888701988827088870198897564093880938809438832888094632818928189328828836218915809892818962189158a9281894650980938850938809388560938809388096328189281893288288175640325889932899032586889932899043258481889932581689899342892588990463256848aa99324715888198175388a9758a58899632a9923153098aa53788788a99463256884788a99320748188488899362568088a920158a58788188994650389389037248588999372898950938909328995603258688993289909327889906327a9999632758a488993270198899975640938909389094389389460932189990932899093621580989921899946538909389509389093895609389093890963218999328992714036a257a4198aaa6a257aaaa362aa250748a48188748887a48a570a48a480a8a6a250748a4887887aa50a748a8a0a6a3250a1a6a8aa250a1a788aa409362517488891a951a9a215788709889157887a89652178891a921a9a21587889157887a890963521a9aa521a9aa3215098a915098a9125098a5098a9140367a9967a99367254888a28827588875848a8672588a482887258858488588063aa963257a48088aa257a0a8aa3257019880989570a1880989257048a889570a4889940936278875888278871899672858887285888093625178891a9517a891a921589915789996521788917a8927a9a21758989157899917406a32a9963a932570a48a48aa990a6a23a9940367a9993672a9289725848a9588906a9632a9932570a1889999746093251a9a990932157887a899960932a99093215098a999409637218998932758889960932157a8a9990932157899999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2048000.mids PN4.CrossLeaf.Archive.CrossStrict2048000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2048000.numeric) 122 134) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2048256.mids PN4.CrossLeaf.Archive.CrossStrict2048256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2048256.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2048512.mids PN4.CrossLeaf.Archive.CrossStrict2048512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2048512.numeric) 0 141)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00172.records PN4.Certificate.Domain.DomainBlock00172.all_ok 536 274)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block26 PN4.Local.CapBoxData.ok26 448 164)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4382
namespace PN4.BankArchive.Chunk4383
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 4857873; DFS class starts [2048653, 353066, 27236]; lengths [26, 85, 0]. -/
def input : Box := [(0,1024),(0,1280),(12288,14336),(8960,10240),(-1024,0),(-2048,0),(1184,2368),(0,1184)]
private def inputKey : Nat := 31040410953507086140616163902556456413654946129478475757948525883887097757696
private noncomputable def shape : Shape := (BankGlue.unpackShape 221 0x52176093425909859959290984528920989529829999760934582885829854884289199964093289809358299589917609324599999996709342588925989940939909328999261709453926098999997093452889945999450999996170954329999997094532899994509389999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2048512.mids PN4.CrossLeaf.Archive.CrossStrict2048512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2048512.numeric) 141 26)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00172.records PN4.Certificate.Domain.DomainBlock00172.all_ok 810 85)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4383
