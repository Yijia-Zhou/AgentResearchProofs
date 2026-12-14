import CrossFrames3923968
import CrossFrames3926016
import CrossFrames3928064
import CrossFrames3930112
import CrossFrames3932160
import CrossFrames3934208
import CrossFrames3936256
import DomainBlock00366
import DomainBlock00367
import DomainBlock00368
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData052
namespace PN4.BankArchive.Chunk8704
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9459335; DFS class starts [3925463, 750801, 53469]; lengths [580, 43, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-7680,-5120),(0,4096),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452542038501833403665678156279399522645628107636736
private noncomputable def shape : Shape := (BankGlue.unpackShape 1245 0x450263172858828588758848812878878813587888358886137542888420880688802888548842808828875488284884582885887354884280982885848834582888488153788837488488788578837488878826137888378881886130758488488788078887305888834888158308885838802316724884580880882845888728584884285898762845888284886428884881627887488828788762888688136742503888032818883288850631587885881883581888630888803167284588828488728588488672848848872888167888688360718887880188867888205837888588056378888376418888488768885688376888842058388588057638889731498889578873498892088058858875402882880884206898063158988963889028689288450989582886724580880884508803188880588588420880588588280887452882808858288452889588367425098098509189091368889258098509809842580985098098280987452809820980985098280984528895886724588845098098580984280982887458288588458982631728088488702888817887883107888788108886137045288280885828845888402858880887042888488408887304582885884880428888340288884881307584884589845888074884884883704588884088870488880526173888738881886714358088588388438881438884881748887882736142888488148881688688163888388761340258858788285880288842808808834209858098098428881435808858838843588886143280888843888413888852618886714888188188267318881887388867134088848843888418887413888841888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3925248.mids PN4.CrossLeaf.Archive.CrossStrict3925248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3925248.numeric) 215 41) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3925504.mids PN4.CrossLeaf.Archive.CrossStrict3925504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3925504.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3925760.mids PN4.CrossLeaf.Archive.CrossStrict3925760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3925760.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3926016.mids PN4.CrossLeaf.Archive.CrossStrict3926016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3926016.numeric) 0 27))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 1233 43)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8704
namespace PN4.BankArchive.Chunk8705
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9460580; DFS class starts [3926043, 750844, 53469]; lengths [141, 74, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-10240,-5120),(0,4096),(-4096,0),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607659922612705792995609798320503413518511790417144165588549632
private noncomputable def shape : Shape := (BankGlue.unpackShape 429 0x435027614398398439881989671453883098098583884583885889719458889216748898768896714580888458889714888902714963989496398897491630980989635892883889217496889749688971496388388496388895021673889976889617435828883889743888919748892168868861748897891488802173498498973498897149632888949638889217368889738891749688974968893502761888976418888927897688902741689889741638896881889274188897418889502789761888928688027188974168988927897418889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3926016.mids PN4.CrossLeaf.Archive.CrossStrict3926016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3926016.numeric) 27 141)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 1276 74)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8705
namespace PN4.BankArchive.Chunk8706
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9461009; DFS class starts [3926184, 750918, 53469]; lengths [109, 71, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-10240,-5120),(0,4096),(-4096,0),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053409318642306917060066536190985359378898547553660752621486080
private noncomputable def shape : Shape := (BankGlue.unpackShape 359 0x73540265813988965188143888488926581889658188902678896587889288402613954989395788996514973889497889926139589395899615498954989902674139881884198896741583885881884198892674888964758888954026581889658148848892865889028618892884026315897589815897889615497899349758984978892631881889613589058983498498902671888967413888841988926896418889435092964889993509298092989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3926016.mids PN4.CrossLeaf.Archive.CrossStrict3926016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3926016.numeric) 168 88) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3926272.mids PN4.CrossLeaf.Archive.CrossStrict3926272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3926272.numeric) 0 21))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 1350 71)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8706
namespace PN4.BankArchive.Chunk8707
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9461368; DFS class starts [3926293, 750989, 53469]; lengths [116, 96, 0]. -/
def input : Box := [(0,4096),(2560,5120),(8192,12288),(-10240,-5120),(0,4096),(-4096,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141732911257011303386836829605305568170581756854390505472
private noncomputable def shape : Shape := (BankGlue.unpackShape 423 0x763450921678889167580984885878890921673909839873983989167093488840983887095884098895092168896178898092716398891897164388848891468889450926178898617388891788920917638883889091763098488309886348884889509286788809271898716488891893540928689092884092163989961589990926896788945092880926189961738889950980928689643509218917688990921749899174989950928178990921789917498993509288092878950928809288435092889509298935098092885098098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3926272.mids PN4.CrossLeaf.Archive.CrossStrict3926272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3926272.numeric) 21 116)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 1421 96)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8707
namespace PN4.BankArchive.Chunk8708
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9461797; DFS class starts [3926409, 751085, 53469]; lengths [281, 61, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-10240,-7680),(0,2048),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023265532801783652047232058193343203130562962276352
private noncomputable def shape : Shape := (BankGlue.unpackShape 683 0x02615743068880688830880884308808838874306258178878858174888788285886258018885801888288062581378883885813888288625808858088288306258788587882886288806258788584882886288843062758897584889288628880267588986758898268868830628888028885743098098388438838874309628880928830968809288430928809288309809851478878847888174308808830888430980983887438838843888615739408808843908839874390265818889268893902658889289439026789892893902898573948843983987394209890984392098939098513948839814739088390987398398739488439882615704888408887043688288388388403888088750488804388388488458038885885148881407888788407888867510398803988014398398439839814884881405839880588845803988588514884884107888039887188188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3926272.mids PN4.CrossLeaf.Archive.CrossStrict3926272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3926272.numeric) 137 119) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3926528.mids PN4.CrossLeaf.Archive.CrossStrict3926528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3926528.numeric) 0 162))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 1517 61)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8708
namespace PN4.BankArchive.Chunk8709
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9462487; DFS class starts [3926690, 751146, 53469]; lengths [397, 60, 20]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-10240,-7680),(0,1024),(-2048,-1024),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359462552501655980578547750696641184265808782337148664692736
private noncomputable def shape : Shape := (BankGlue.unpackShape 953 0x3062517406388838806888403883880887409809840988174036a58a6a288362588a5882658886a80362588a86258aa288362888628884036258a58a5828826587898658a8362888286880368862888388740936288828809382884093288288098517403983980398843908839874398398439881740396a58a3962a958803962a98396289840396258a928939628980396883987439096289839098439098390982514788848814760388880987608888476098860988788514788848814760398883968876088868847639883987688826501748887881880174382883884388874388848817488878850880147888488188650178878818807143983984398841398818871884885088014788848848802651374088840888748848837488488788137402658a86a828688028688288402688658882880887402888028884028888734092880984098098340988409885138848813470888788478883478884886517340888488438887348884881734062a58a58288628880628886884062888808843062588886288808830888734096880984098843098838851488814370888788738884378887882605138838813748848878873883885388318818850880138838838860513888713488838814884885873888580148888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3926528.mids PN4.CrossLeaf.Archive.CrossStrict3926528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3926528.numeric) 162 94) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3926784.mids PN4.CrossLeaf.Archive.CrossStrict3926784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3926784.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3927040.mids PN4.CrossLeaf.Archive.CrossStrict3927040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3927040.numeric) 0 47)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 1578 60)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block52 PN4.Local.CapBoxData.ok52 221 20)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8709
namespace PN4.BankArchive.Chunk8710
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9463441; DFS class starts [3927087, 751206, 53489]; lengths [269, 168, 102]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-10240,-8960),(0,1024),(-1024,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560633712849074092320627006973148175669674733341937516544
private noncomputable def shape : Shape := (BankGlue.unpackShape 1077 0x026714a50a32aa2aaa4509321a9a21a9a093aa50932168891a92168891a909321a9a21a9a14503aa327a688a27a688a0a3aa5037a97a93728882878803aa37a87a845093218917a8921788917a8909321a9a21a91a9509378828809372888288715403aa36a86a8063aa93628886288840a3aa03aa36a2886a28854093628886288809388409321a9a261a996a909362888286884150936288862888950938891509388093788728885098093886714a50a392a9a4539092a90939a5390921a9909392a9415039a392a9a539092178899093921a99105397a939a53972898397a85390983909728987154039a396a80396a939628984a039a396a28954390962898390984390926a9939096289841509396289895390989150939809397885398390982607145320a80a82068880a832aa2aa532868828688320a80a8204a880a8453288288321881a82108881a853828832882881453287882808832708897a92708897a95388387884538288328828858388174538838858388458388388745838858845888017543883884326896a926896a9368828845388958388754388843288288388458958817548843888458987584884886071453920a89392a95392893920a8945392893921a89539839289415392893927a9953983928915398398583987145398398583984588588415885881880751439839843988143926a993928943928939841539895891588588715848858488415898188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3927040.mids PN4.CrossLeaf.Archive.CrossStrict3927040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3927040.numeric) 47 209) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3927296.mids PN4.CrossLeaf.Archive.CrossStrict3927296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3927296.numeric) 0 60))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 1638 168)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block52 PN4.Local.CapBoxData.ok52 241 102)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8710
namespace PN4.BankArchive.Chunk8711
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9464518; DFS class starts [3927356, 751374, 53591]; lengths [408, 136, 80]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-8960,-7680),(0,1024),(-1024,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560633712849074092327273248364120773292545888379595669504
private noncomputable def shape : Shape := (BankGlue.unpackShape 1247 0x0267314a502aa264a886a4880a2aa45092168891a90921a9a50928189092148891a9145023a8a2388368880a23a8a50238863a88288023a8a23883488845092880928138895098092881345027a9a276388887a6880a27a9a0527897a927a9a528828788405238873a892378987a95288287388905288288588345092818909218917a9909582884509809288095881735406a96288806288968840a26a9a026a9a26886a85402888088402638896a92863889028689288435092889509893509809858098735409288098409268961a990928854098840928809843509895098935809858867134a50a26a864a88a4502a6a3882638886880a2a3a08805263888638882a3a85288234888438883450921a916889092a1a950921896880921a91488945092880921388918950980912889143052aaa527a876a882aa05273a897688927a97a95288723888930572a897a95728887288805789748895884309512889271899718995098097893095880981753406a962888062889840628898088340a6a906a962a884062aa96288906288968843509688950989530988309809875340968809840988340962189189909628884096890984350989589538830988260731452806888203a880a85288280884528828188582881458288588458858813452882878958845888345888488731458884881488813488838801375488428884589875848848873584288858843589883175888788178878806731452088820a80a85288208884528820888588145828858845888413528828858835888135888388731548846288985848815848858841358983881388867314588848814888413888188731588848843888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3927296.mids PN4.CrossLeaf.Archive.CrossStrict3927296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3927296.numeric) 60 196) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3927552.mids PN4.CrossLeaf.Archive.CrossStrict3927552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3927552.numeric) 0 212))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 1806 136)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block52 PN4.Local.CapBoxData.ok52 343 80)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8711
namespace PN4.BankArchive.Chunk8712
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9465765; DFS class starts [3927764, 751510, 53671]; lengths [438, 61, 14]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-10240,-7680),(1024,2048),(-2048,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560632216294233777015123991516723215567171573281187708928
private noncomputable def shape : Shape := (BankGlue.unpackShape 1025 0x530627451881038688388098581884581088887451398810398398398581088845810888824587188878845871888788267458018888458884588867458018888458884588802674518813088838858188415838888458718887886745188130888388581884581888458718888267405818888488488674058888488488302764150346a86882468884a834288828488034a728882aa342aa82478884a8509388093288288150388803883885098098415063889803648896428889388509809388158088588461053887388958788509870988158098588618887641503924a89392890394a728983924a8953909839094289810539839858398539839841503988039648893985398390981580885884610395885878839588158098588618882764015388382885838815888018884015888188088460188808868874601539839858398188015888860188884601888088688027641350284688828802478884a82848805288288588350980928850980981358088088358884135802888580883580985881388846130588808830988135888388618887641305462888842aa78854288842888058428885883509809858098130588808835888415388306898088583098815888461305888088309881588861888276401358883883880188840138888846018880886887640135888388388018884018888460188888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3927552.mids PN4.CrossLeaf.Archive.CrossStrict3927552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3927552.numeric) 212 44) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3927808.mids PN4.CrossLeaf.Archive.CrossStrict3927808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3927808.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3928064.mids PN4.CrossLeaf.Archive.CrossStrict3928064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3928064.numeric) 0 138)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 1942 61)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block52 PN4.Local.CapBoxData.ok52 423 14)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8712
namespace PN4.BankArchive.Chunk8713
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9466790; DFS class starts [3928202, 751571, 53685]; lengths [61, 38, 0]. -/
def input : Box := [(0,2048),(1280,2560),(12288,14336),(-10240,-7680),(0,2048),(-2048,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560632216294233428565980264475736629071933856618286956544
private noncomputable def shape : Shape := (BankGlue.unpackShape 197 0x45309216580985889165809858890921658098896158098918930921609748880978891609748880978890921670938809809788910967887889530926178898617889809261898618983092176409888488917648884889092176488889176488889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3928064.mids PN4.CrossLeaf.Archive.CrossStrict3928064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3928064.numeric) 138 61)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 2003 38)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8713
namespace PN4.BankArchive.Chunk8714
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9466987; DFS class starts [3928263, 751609, 53685]; lengths [181, 85, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(-10240,-7680),(0,2048),(-2048,0),(0,1184),(1184,2368)]
private def inputKey : Nat := 33132389798294470312144773342919711982548438784755465763525733220125725704192
private noncomputable def shape : Shape := (BankGlue.unpackShape 531 0x143502764510988109388098158885841988976451398810939839858139885841988927645801888588584886488876458018885885848864888072496170958997098919589496109739897398919589927496018880889749601888088950276415830988583881588858419889764518813099838858188584198892674018888488758887604588885886990274961309809830988193889749613098838819892749061888897490688893507246888468889728880724618888461888897246888488805276488897688972461888846188889528872488884350921788917688890921749899714989950921788917889092174989971498993509788097288850928809288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3928064.mids PN4.CrossLeaf.Archive.CrossStrict3928064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3928064.numeric) 199 57) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3928320.mids PN4.CrossLeaf.Archive.CrossStrict3928320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3928320.numeric) 0 124))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00366.records PN4.Certificate.Domain.DomainBlock00366.all_ok 2041 7) (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 0 78))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8714
namespace PN4.BankArchive.Chunk8715
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9467518; DFS class starts [3928444, 751694, 53685]; lengths [135, 72, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(-10240,-7680),(0,2048),(-2048,0),(1184,2368),(0,2368)]
private def inputKey : Nat := 33132357878204693186842788143481744210917374025728395956904301478419242172416
private noncomputable def shape : Shape := (BankGlue.unpackShape 413 0x17543062581488858148848896258088580888062581488858148889625888830628588962888062889628884306254971689819895497168981989962504984989504988990265491789788996549178989926054989589960549895899306247581098858878847581098858878896247588884788828806247581881987884758188878892647888864788884530962888092889530980983092880928875430962888096288830980984309261589996158999092610989961098993096288809288453098098953883098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3928320.mids PN4.CrossLeaf.Archive.CrossStrict3928320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3928320.numeric) 124 132) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3928576.mids PN4.CrossLeaf.Archive.CrossStrict3928576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3928576.numeric) 0 3))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 78 72)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8715
namespace PN4.BankArchive.Chunk8716
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9467931; DFS class starts [3928579, 751766, 53685]; lengths [222, 182, 0]. -/
def input : Box := [(0,2048),(0,2560),(14336,16384),(-10240,-7680),(0,2048),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445651719829342696947853835209572957856509338861568
private noncomputable def shape : Shape := (BankGlue.unpackShape 807 0x671452039651739843988739848817392488943928939873928943983985188143987884398839605188713988418885878858048889203967139245068880396883980584398858893924509809858098914392058789588939208894392580989392098971539428983942068989208895394883942098928941539289953989153983985839839067139458883948841398398139887513988413983981884158958918867143988488418887458884889390526745813988588458188845878889276413920889392098913982894158398583981884613982891886889526740888889274601398880188868840688889453920916580988992390910976888993950926889209174888994139052764581398858858488992749613988198992576048888874906888993925091890971899913902574889746888992588939250980989715439026581889926889390289289439026549718889992605498949899390264758888992648889543920989390984392096109899939092894153909289953909891539098390983958098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3928576.mids PN4.CrossLeaf.Archive.CrossStrict3928576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3928576.numeric) 3 222)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 150 182)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8716
namespace PN4.BankArchive.Chunk8717
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9468738; DFS class starts [3928801, 751948, 53685]; lengths [260, 59, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(-10240,-7680),(0,2048),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445651719829342696947853835171794025993552311371776
private noncomputable def shape : Shape := (BankGlue.unpackShape 637 0x2670143526058188886058888206174888788148878868806714888488718886885260588886088820673188818831888688067188878868835268868820468888074888852882046888804888435288210688881068888528821068888108883528821888528828813458288588458288588435885883881043527887882704988970498895288270889789358288588435885883880435288288528828835885884388810457388388732605898960889268968997538836288828858388457887388975888705438884328828838845838858840538895890588867014539268892390674888788893952892088943952892188939582891439588398439588398041392588939258891392893984139839813988701453983928953983984539839289583984158398588158884015398953989158958901398398188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3928576.mids PN4.CrossLeaf.Archive.CrossStrict3928576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3928576.numeric) 225 31) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3928832.mids PN4.CrossLeaf.Archive.CrossStrict3928832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3928832.numeric) 0 229))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 332 59)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8717
namespace PN4.BankArchive.Chunk8718
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9469376; DFS class starts [3929061, 752007, 53685]; lengths [203, 19, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-7680,-5120),(0,2048),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023265532801796944530014003388588945440638278582272
private noncomputable def shape : Shape := (BankGlue.unpackShape 443 0x02615734088088488430888388374026583888658388828802688688288402688688288028887402888028884028880885734884884388873409288098409809834098098409885143888488143708809878873883887348884388861573408880884308883887340265888928902892890428884883402892890884088857348884388873420989098409883409884885143888488143708887887388843788878826103578874884887588488738838875088034888840388808851881038884088860175834888584887583885848875831888188518801488488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3928832.mids PN4.CrossLeaf.Archive.CrossStrict3928832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3928832.numeric) 229 27) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3929088.mids PN4.CrossLeaf.Archive.CrossStrict3929088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3929088.numeric) 0 176))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 391 19)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8718
namespace PN4.BankArchive.Chunk8719
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9469820; DFS class starts [3929264, 752026, 53685]; lengths [742, 185, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(-7680,-5120),(0,2048),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445651719829355989430635780367039768303627493457920
private noncomputable def shape : Shape := (BankGlue.unpackShape 1853 0x26137450263517888174884887488815878858853883148888635178881748848878858178885388314888826305818880885838863058788808858388023617450288802882880582885884058288588088745288280985828842858881754884028880884589875488409884589861742888488748881758848878836174503888032888388058388588405885880887450980985809845809809817548840880884589875848845898617458808848874884881758848875888236071488488188718880178878878860718888018883607148848841888718880718848878860718888078880526734188884884588867345888848845888276341088818841888341888843618888688763410888188418884318888463188838868852678886788827634888488438887643888488468884052763188858896731888975889273491689849897349688498952768887688827349889749890527897892743888974889528828874502368886318888268868802361788818818836178878817888688236888360888805268868823788837688885288283884052878923789873498895288288052882885887345092168896189809213678886889136788868895092880921788917889450928809281895098092883450928809218978909588409582880958813754026588965889288028884026315895891589896351889158989263058988963058988902643888964788892688688450928895098098754028880884026388963889288028884509895809873540928809840926896189909288540988409288098435098950989358098588671345026351881748887885818858318889260358888588902361745289208892088942088908874582892894289817548842898458987584884886174588848874888175888788926307148884887880788803718887883889052673488884889276431088883884318888463888895267888924760888878894502638886882880236178881886883982368883980526888237888688528828834520968892091367888899509289092178899450928809288509809288143052763488889927493688899527688892704988990528827388985288288305289278995289289058288588430952892789950980983095880981735402689928902898402635188915898992603888990264788899289540288808840263889828802888435098950989350980980987354098098409268990928954098840980984350989589358098588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3929088.mids PN4.CrossLeaf.Archive.CrossStrict3929088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3929088.numeric) 176 80) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3929344.mids PN4.CrossLeaf.Archive.CrossStrict3929344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3929344.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3929600.mids PN4.CrossLeaf.Archive.CrossStrict3929600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3929600.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3929856.mids PN4.CrossLeaf.Archive.CrossStrict3929856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3929856.numeric) 0 150))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 410 185)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8719
namespace PN4.BankArchive.Chunk8720
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9471673; DFS class starts [3930006, 752211, 53685]; lengths [166, 10, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(-7680,-5120),(0,2048),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445651719829355989430635780367039768303627627677696
private noncomputable def shape : Shape := (BankGlue.unpackShape 351 0x267031452882036888806388885288288452882885828814582885884582885883145888458881488488103452882885884588843888034588845888438880134578872889758884758887887345828884588843589881347888478887348884886703145289206888958289452892895881458288588458858813458884884388388041358289588358881388388413888188073145828958845888145888488413589838813888473588818873888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3929856.mids PN4.CrossLeaf.Archive.CrossStrict3929856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3929856.numeric) 150 106) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3930112.mids PN4.CrossLeaf.Archive.CrossStrict3930112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3930112.numeric) 0 60))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 595 10)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8720
namespace PN4.BankArchive.Chunk8721
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9472024; DFS class starts [3930172, 752221, 53685]; lengths [543, 73, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-10240,-5120),(2048,4096),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452542039198731690916940985251589019673430811754496
private noncomputable def shape : Shape := (BankGlue.unpackShape 1231 0x3502671453883062888806888583884583098098588415838858818875188418884188867415398390289853983909815839858398415839858398188751884139888458188826741580885881884188847888674518801888018884188847588880276413502674888867488882688688072461888846188882848827468888746888850267888678882880274618888874618888827468888748885309288092883097288809288103587885883588588358098580984153088088306288968806288985388309809815838858846130588588058858835885881583885886138881887641390526889274688889258788939509820989139058828939580984153908839028985398390981395883984613902898390981395883986139839818827640135828858835885881388388013888188410588805888018884610388808818861888764013928939818801398884015885888018884601398880188868805267145388308808858388458388588145838884588817584888758886714538830888583884583885884158388588188417588858871888276143052688688274688887468888528828805288288588305888058884350980928809588358098098413508802888580883580985881358883884613058880883098098135888388613888188764130528927488895828905828858830958809813058880883098098413580880588853883098815808858846130588808830988135888388610888188526714088848841888418886740188808840888478882674013588838838801888410888847013888818870888764013883881880188840188884601888088688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3930112.mids PN4.CrossLeaf.Archive.CrossStrict3930112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3930112.numeric) 60 196) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3930368.mids PN4.CrossLeaf.Archive.CrossStrict3930368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3930368.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3930624.mids PN4.CrossLeaf.Archive.CrossStrict3930624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3930624.numeric) 0 91)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 605 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8721
namespace PN4.BankArchive.Chunk8722
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9473255; DFS class starts [3930715, 752294, 53685]; lengths [103, 63, 0]. -/
def input : Box := [(0,4096),(2560,5120),(12288,16384),(-10240,-5120),(0,4096),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452542038501833403462859012078598544240105010249728
private noncomputable def shape : Shape := (BankGlue.unpackShape 331 0x3450921675809845888587889617583985848891587889092167094388840980987094884098891760943988094886094884098098950926714889818967148891891890927164098848891468889761409889148894168898450926175838848891587889617580984889158788909217609388094886409809840988917609488094884096886889509267189886718981890927614098891891488976140988948841898)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3930624.mids PN4.CrossLeaf.Archive.CrossStrict3930624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3930624.numeric) 91 103)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 678 63)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8722
namespace PN4.BankArchive.Chunk8723
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9473586; DFS class starts [3930818, 752357, 53685]; lengths [216, 128, 0]. -/
def input : Box := [(0,4096),(0,5120),(12288,16384),(-10240,-5120),(0,4096),(-4096,0),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607659922612705792995609798320503418470347506142967119887745024
private noncomputable def shape : Shape := (BankGlue.unpackShape 687 0x143502671453883098098583884583098098588974519819819896741539839098539839289139588398974519819819892674158088588188974188897641058885881884581888902749613095890983589589195899749613909839289193989274961038880881088897496018880188890526714538830980985838845838858897194889671453883098858845838858897195848892714963098098949630988388974961309809830988193889526714088848891488789764108881884188892749168868897490618888935027641888897641888892768897468889027461388819868897461398819868892746888974688890527641888897641888488927461881986889746188198688952768897488927418889746888943509217688991764888990921749899714968899509217688991768899092174989971498993509287880927897488950928788092789789)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3930624.mids PN4.CrossLeaf.Archive.CrossStrict3930624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3930624.numeric) 194 62) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3930880.mids PN4.CrossLeaf.Archive.CrossStrict3930880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3930880.numeric) 0 154))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 741 128)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8723
namespace PN4.BankArchive.Chunk8724
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9474273; DFS class starts [3931034, 752485, 53685]; lengths [179, 123, 0]. -/
def input : Box := [(0,4096),(0,5120),(12288,16384),(-10240,-5120),(0,4096),(-4096,0),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053409318642306917060066536190985364330734263279483706920681472
private noncomputable def shape : Shape := (BankGlue.unpackShape 603 0x175340265188147898488965188143988488926584889658418889026584889658488926896894026518814388848896518814884889265848896580889026488964588892868943026514973889497889965497139881989926549188996497589589902615497388995497889965149789497889926049158958949188960495894989302647518813888198758889647518813983981987588892647588889647588889026471583885881987188896475818819871888926470888896407888894350926488964589899509264889648899350928809248848850928809284887534092658896588909288409268968909288430926154989996154989990926149788996149899309264889641898909264889648894350928689950928689935209809809288509809288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3930880.mids PN4.CrossLeaf.Archive.CrossStrict3930880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3930880.numeric) 154 102) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3931136.mids PN4.CrossLeaf.Archive.CrossStrict3931136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3931136.numeric) 0 77))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 869 123)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8724
namespace PN4.BankArchive.Chunk8725
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9474876; DFS class starts [3931213, 752608, 53685]; lengths [709, 66, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,16384),(-10240,-5120),(0,4096),(-4096,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141732911257011303386836829610257328327723266959139164160
private noncomputable def shape : Shape := (BankGlue.unpackShape 1549 0x2613740526139881886103888788188261397883978813983986103748887883880738838878810348848880388852868826188861888502618886788828802673988188674018888488418882688688450216888618882880217688976889174989768892188188502888028789288740526188861088882631881881886130788878870388881038880388852882688688052868826788867488885288288405286188821388817688978952882880528828858873450268861888288021678886881670888088688268868850286882880278876888288405286188826788816788878852882885028880287882883450288288021881789828850880288840528828188582885088088134570288802888702618896105898088928897502888028689288508802888475028880268960188892885029889750880288858088375402888088402868928802888450889580887450288802868985088028884058958958088671304526017887881885808860758188488788058882607134888388148848871881880143888748881880674188188418884718887886748884885267888678882760488848846888760888488452688826088806888258858840526071888808860758888088260713883881887488804188788488607418884887880478888528826788868805268868826748888467888852882883405261788886178881882167088807888788107688878878852882188805268868827688876888528828840526188867888216708887887887168881885288287880528688276888788582881430526718894887688927490889749892587895880526789876889274989749895288288302588588258880258858828843052188788217898789528828805288278978958288305288288588052882882881437502888026049889604988928850288890752882604988960498895288975828858973502888026896892880582885883508802888058288288743502888026188961889288052882689689582883508802888058288588435028889052889589350880288805888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3931136.mids PN4.CrossLeaf.Archive.CrossStrict3931136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3931136.numeric) 77 179) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3931392.mids PN4.CrossLeaf.Archive.CrossStrict3931392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3931392.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3931648.mids PN4.CrossLeaf.Archive.CrossStrict3931648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3931648.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3931904.mids PN4.CrossLeaf.Archive.CrossStrict3931904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3931904.numeric) 0 18))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 992 66)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8725
namespace PN4.BankArchive.Chunk8726
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9476425; DFS class starts [3931922, 752674, 53685]; lengths [932, 91, 0]. -/
def input : Box := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(4096,8192),(-8192,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141726925037650042138240207868859170459634485510533038080
private noncomputable def shape : Shape := (BankGlue.unpackShape 2045 0x50216734052882678886788852882880528828858804528828618885288288458288588340582885880588840582885880588837450880880588845880987045885884884098098673450980985098098450980985098098345809858845809858873548840988458858834588845888617345028828802678886788828688052882885828845028828802618886788828688052882885828834508802888058884502888028828805885887345098092885098098450980928850980983458098588458098588137458088588458887458088058884580980983758488488745885884588826173450880880884058880883458884088873458858845888345888458881374588848847887883748848874884886713405828858805888405888058883458088588405888088314580888458881405888088408883714588848814884881470888788478878802761340527618888671488887882761439884881886887641388388188418886488852688678882764888876418888805278878827887688852882884052678886718888276188887614388848818868852868827887648888052878828788528828834509288092788768885098092884509288092878850980981345028880278867889288508802888450288802868928805828858835409809840928809854098098409809816340528828858288058858840528828858805885883450980985884509809809863450980985884509809858834580985884580985887614305267418888788674188887882764103888388188418884688876413983981884188846888526788867888276408888876408888805267148888788674188848878827641388388188418886488876410888188418884688852678886788827648888764888830527887882768887688852882880526886882768887688852882883450926886880927688876888509288092884509286880927688876888509809288134502882880267889678892885088028884502882880268967889288058288588345098092885288288450980928850980986134052882885288288028828840528828789528828802882883450980928858288450980928850980983145098098098458288588145098098098450980985882671345028880287882885088028884052882885880588834508802882885808845088028885808814350882880588835885883458088588458858873145088028885808854884088814580885884580885881435885883883458884588867413052882788825888052882882883052882885880582885881302882880288830588588058884310288805888102888058883108828810880887413058288588058883580880588831088588108808843128858810880883188188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3931904.mids PN4.CrossLeaf.Archive.CrossStrict3931904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3931904.numeric) 18 238) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3932160.mids PN4.CrossLeaf.Archive.CrossStrict3932160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3932160.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3932416.mids PN4.CrossLeaf.Archive.CrossStrict3932416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3932416.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3932672.mids PN4.CrossLeaf.Archive.CrossStrict3932672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3932672.numeric) 0 182))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 1058 91)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8726
namespace PN4.BankArchive.Chunk8727
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9478475; DFS class starts [3932854, 752765, 53685]; lengths [460, 82, 0]. -/
def input : Box := [(0,8192),(0,5120),(8192,12288),(-5120,0),(0,4096),(-8192,-4096),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610190716814751141993918886603399019538279679624139283382272
private noncomputable def shape : Shape := (BankGlue.unpackShape 1083 0x013762909547987938890524884798798247983884793188836198879825488488548847987968862054138881388843188813888457883885188388054317987881881369883884317928878818831286982881884537818883781887885136988388310888188205478818843188813888457887885818805471881881638888431786887881788813678878878836888457868876883688851688816388838876920548848848850488488048798488620548848845885884503883880318883880538813888538838824058858805885884507887880178887880518813888578818837629509488094919952488409809820948840980986240958809588450918909189509809189425098098509189091788952098098209809189762940958958942098509809852882809862409588098409588509809842095880958189258850980987136029548849389425895885829840285882858805828858864295088098029589588420880588588058858836425895088088528088280884258088508808852880288846258950880985280882088088650882985088288136402588578837888258858802588538838828588402588578878825885880258858828588462058858805788388588205885880578878858860258858858802858828834625088088058188588250880880581885886205888058858820880588846205885885088088250880885088088625885088088258805888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3932672.mids PN4.CrossLeaf.Archive.CrossStrict3932672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3932672.numeric) 182 74) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3932928.mids PN4.CrossLeaf.Archive.CrossStrict3932928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3932928.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3933184.mids PN4.CrossLeaf.Archive.CrossStrict3933184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3933184.numeric) 0 130)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 1149 82)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8727
namespace PN4.BankArchive.Chunk8728
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9479558; DFS class starts [3933314, 752847, 53685]; lengths [738, 143, 0]. -/
def input : Box := [(0,8192),(0,5120),(8192,12288),(-5120,0),(0,4096),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659523516049036976404642573495181325350117981569024
private noncomputable def shape : Shape := (BankGlue.unpackShape 1761 0x031726950431888318884838804312888831288884379883886950437912858887918831796987968817988479368883796887980431792858979286881792887983179280987928688179288798437928188798301798879879826045318883188853188831288884538832888538838805431288818831288884321881788788281883128881884537888328188288538831888604531279879698287881287982883169287986928812869869853120980982878812888312698690982698698128698288453178828818831286986981885310880881883102888788188054317285882858088728828588178288788312688608878828688128788288431276886808876098588608805888278688768868588127887688688278878688312048880478884882488468809812808828488453728188128828878188312788708808827880788812878828788531068880881883102888488188769254098098409809854097980931898409318980931898624509809388509809845091388909138890951388913889245093880938850980938845091378889091328688288950913889091348889172695048848804188848869504791883188847988041379883883188188479388388624508801888058858805431881881388841328883881388388453883188188538838824501888028188388051881885884501378878838837887880132878828788328788288328188287880513788838813288288328885318883188876925409884098098540980984093880986245098098509809854091890984091890982450980985098098450918909138895098091893176290945198958850248847918868842882880241888479318883088842818828846250880880537888369885188850278873883882878820388803018887881886025885388388528828802588548838852882884675290918892508808805188138885887520880798688203881880379886885208801888208801388848867529088290982508808805818858875028828802838828850288802848828817694520880882088018818850288820880886425088088503888038882588058858842508808850788803888025885885828847652909389952088088208188038818862508808850880388825088088508803888675290982909825808850880887528088208808852808828088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3933184.mids PN4.CrossLeaf.Archive.CrossStrict3933184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3933184.numeric) 130 126) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3933440.mids PN4.CrossLeaf.Archive.CrossStrict3933440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3933440.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3933696.mids PN4.CrossLeaf.Archive.CrossStrict3933696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3933696.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3933952.mids PN4.CrossLeaf.Archive.CrossStrict3933952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3933952.numeric) 0 100))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 1231 143)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8728
namespace PN4.BankArchive.Chunk8729
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9481321; DFS class starts [3934052, 752990, 53685]; lengths [445, 128, 0]. -/
def input : Box := [(0,4096),(0,5120),(12288,16384),(-5120,0),(0,4096),(-8192,-4096),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610190716814751141993918886603403971373994684871152934862848
private noncomputable def shape : Shape := (BankGlue.unpackShape 1145 0x13765209479837988094798379880942793189837988237918879837918879850247987918847987984288278878802479138881796986388847915888179698796884279688796882679388798679878865204317987881881369883698843781887883169881880431798788188317958878818843781887883188802431796987869817987883169795886958817988431795869878588179878831795809878817988423178878818831788788788231069880881883108808818854207188168887868807188168887868802163888688178688688261888678880421376886588878837868878817368883586885887388358882136788788688365888688136788788786883678887884276388388361888188763885883618881882613883881788863188878188756209488409809842088088028828860942389388238839840279879827987980279188791882798788652403188838803883884031888388038838804231881883188698231881883188188423788836988231888388542078188788078188788021881882788788402178388788718813888278188783880217887881788788271881887818837650942818921891890942189189213889138895094288288409279878820918909688654092189189092189189409213889138892091388909189540921891890928840921788917889092168891688976509428828840928820980985409288092884092880928865094218938828840921891892098098450921891890921891895092882098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3933952.mids PN4.CrossLeaf.Archive.CrossStrict3933952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3933952.numeric) 100 156) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3934208.mids PN4.CrossLeaf.Archive.CrossStrict3934208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3934208.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3934464.mids PN4.CrossLeaf.Archive.CrossStrict3934464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3934464.numeric) 0 33)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 1374 128)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8729
namespace PN4.BankArchive.Chunk8730
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9482468; DFS class starts [3934497, 753118, 53685]; lengths [752, 196, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-5120,-2560),(0,4096),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659523516049023684124689676172166571950588450324480
private noncomputable def shape : Shape := (BankGlue.unpackShape 1895 0x76095243791098893109879879188437918879831098798798492310980999310980881098850427931569869858815888791358698588358882317969588679879817969879831796958879688179698798427936188588188793618858868823601888790887968836790887908879688042379156909896288589179589796883179569098979568891795897958923179096958879609858817909879688317969094887964885881796948879688423791058980887910888379105898088791088823017968879688618818879018883017968879861887987901888604523179690987695886958817969869788316979580986975885881697986978823169790928869728828816979288697881369790928869790983697098098697885231096948869478878816979869831690979869788169798698231690979488697488488169098694881369094886909836974884886948845231708808869788178869831690788869088169869823169078886908816908869869310788808810888523104888048881088831069880698810888231069488488069878810880883106986986908810886980542317568860980885608808806288288688758688568862884881758688568868288758858688137568860980885608808806828868875868856886808837586885688628848875885868821360794884788857887088488768588684883657884885788478887688488136758098058887580885848876858868588367588588578878876885884231760928850288802882886024884882488488052848824884884582882887625885885288280986209809852848824884881762809852882886208808820880588876288588628825885883176092885028880288288602488588248848805428884288288548848876092885288098609288540988409809817609850880886058848805848858876588588609858488231047695886288288679878847688688768884709688609809809788147088068880788847288688788314076958868588768868806798788688476858860980980968814708806888078887468884688845231706888068887688058881708808878088317058880588876880588871088810880882310768588648848876884880768588684887848817068880688870880688831076858864884887688688076858868488786881076886887887088068885231068488688068881068884883016878868868810788808823014788846888418880148848848830147888478884188801488488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3934464.mids PN4.CrossLeaf.Archive.CrossStrict3934464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3934464.numeric) 33 223) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3934720.mids PN4.CrossLeaf.Archive.CrossStrict3934720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3934720.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3934976.mids PN4.CrossLeaf.Archive.CrossStrict3934976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3934976.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3935232.mids PN4.CrossLeaf.Archive.CrossStrict3935232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3935232.numeric) 0 17))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 1502 196)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8730
namespace PN4.BankArchive.Chunk8731
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9484363; DFS class starts [3935249, 753314, 53685]; lengths [308, 71, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-2560,0),(0,4096),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659523516049036976607471621367412314260663766630400
private noncomputable def shape : Shape := (BankGlue.unpackShape 757 0x7650942938829388094929379885402791388879138882793887938802317988798791388823798879388402179358958979388791358958938827931881887931881880231790987981798831794887981798798237948879837908879860542316986981698831697986981698823169881798831698816988421369798697983698698169379879869378882136979869836988136979869836988452318869836918869823169881886931881885231881883188188231881883188188450213786887868837858878817358883586886887388358882371881887818873188831881880213762882886288280887682886288288376886828876886881376588588608805888768588608808837688685887688688231708806888786881786887883170880688878688178088786880521376884887883788788137588488788378878821374884688874884883748848878813748846888748848837488488788523108887883108887882341888418883018848841888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3935232.mids PN4.CrossLeaf.Archive.CrossStrict3935232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3935232.numeric) 17 239) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3935488.mids PN4.CrossLeaf.Archive.CrossStrict3935488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3935488.numeric) 0 69))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 1698 71)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8731
namespace PN4.BankArchive.Chunk8732
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9485120; DFS class starts [3935557, 753385, 53685]; lengths [128, 114, 0]. -/
def input : Box := [(0,4096),(2560,5120),(12288,16384),(-5120,0),(0,4096),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659523516049036976404647525330896330608126749327360
private noncomputable def shape : Shape := (BankGlue.unpackShape 483 0x376520941388913889094138891388909492138891388954092179388917938890921368889136888940921379889179388909231798918913798896409251369889136988951369889169388909251348889136988951388916938894509213780987889137887889092137688680987868891360987886878895092134888913688890921340988488913488897654092199189209388093884920938809189540927987982093880978842091798909179890923883189864520918909189092169891698952091890918909218918945209138890913889092137887889136887889520918909138890921388913889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3935488.mids PN4.CrossLeaf.Archive.CrossStrict3935488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3935488.numeric) 69 128)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 1769 114)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8732
namespace PN4.BankArchive.Chunk8733
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9485603; DFS class starts [3935685, 753499, 53685]; lengths [742, 40, 0]. -/
def input : Box := [(4096,8192),(0,5120),(12288,16384),(-5120,0),(0,4096),(-8192,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583035673212809541658623442354450525001082086432205459456
private noncomputable def shape : Shape := (BankGlue.unpackShape 1563 0x537160542798798279838842793887982308883088845288218818852882880542882884279878826886884528828858288645028828802798828850288288023888288450288288028828850288802882881604527883882308883088852388388238838842588588528828840527887882768868867887885288288052882688688528828864052188821881882588588052882885288288405278882188688528828805288288582887164502882880279839828805288288582884052882798788528828805288288582884650288288028828850288288028828865028880288288508802882881460523883882388388523883882838805278878827887885288288065288283885288288652882885288288465208808802388828805288288258858860528828852888052882885828831607452379883798895230888308882308883884523088830888236908869869318885230888038882438880438888475218818895288249869875218818828825885887045279688796882793088188793088852638886388823068880883068880884521881882179868816888528824884884052036887886880378878838823017884884880188830178884880188852688088240888048880520388803888240388880438888528828847625038889051889589502798788268868802138881798826886886025188169885188169882587885188188052138881388821388388138868852882488188760523883882188188528828805268868823883885288288065218818821881788852488488248848862588588528828817465023883882188188905279879388279388793885218818821881886052838823883885288288052878823883885288288460523883882388693885288288052738887388388234887883018887885218818824884880652388828488524884882488488652882885288288467502882889052388188218818852882788698750287882818802388798218818805218818821388813888528828876502882880288288052882885288288605288281885288288052882885288288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3935488.mids PN4.CrossLeaf.Archive.CrossStrict3935488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3935488.numeric) 197 59) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3935744.mids PN4.CrossLeaf.Archive.CrossStrict3935744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3935744.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3936000.mids PN4.CrossLeaf.Archive.CrossStrict3936000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3936000.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3936256.mids PN4.CrossLeaf.Archive.CrossStrict3936256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3936256.numeric) 0 171))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 1883 40)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8733
namespace PN4.BankArchive.Chunk8734
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9487168; DFS class starts [3936427, 753539, 53685]; lengths [509, 112, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,16384),(-5120,0),(4096,8192),(-8192,-4096),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610190716814842487240048642943955647946463980874489701351424
private noncomputable def shape : Shape := (BankGlue.unpackShape 1241 0x21360794251388813888513698838813096988369882518818851309888130988388742953088830989528388293884251888513888138882588581887054218816988218818842188136988388218813698885428828842868828804521881688821881368883885281882188168884258851881885288288760942958958805428828842882884582885880642588518813888258851881884258851881885288281886425885882858842588588588364709528829820980958809758288285887540980980942888409582880958876450982909809845098098509809864209809588095884509828098098136709452369883799823019880883069880885230888388230198883069888054213698838813698838821369883881369888421369098098369883109698698109882130980983698813098836988452138838831888231088818830188885218838820188808870542169881698821698861988421693886388816979863888216986886198188542882884263888638882688688054216888168882168881884216308883886388816358883886388821638888168884521886882106888860888528821888760945288288528828805428828842138887918821883884528828858288065423883882188388421388831888213888388452178881882178881788852188188213888178884652388388238838852882188788652882885288288367540928809288409231898388092838845092880921891890952882887540928809840928809288450928809288509809288765409809840928809845098092885098098645092882098098095828845209809809288509809288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3936256.mids PN4.CrossLeaf.Archive.CrossStrict3936256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3936256.numeric) 171 85) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3936512.mids PN4.CrossLeaf.Archive.CrossStrict3936512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3936512.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3936768.mids PN4.CrossLeaf.Archive.CrossStrict3936768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3936768.numeric) 0 168)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 1923 112)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8734
namespace PN4.BankArchive.Chunk8735
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9488409; DFS class starts [3936936, 753651, 53685]; lengths [785, 172, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,16384),(-5120,0),(4096,8192),(-4096,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583041659614861295166732745199201903365626600468399538176
private noncomputable def shape : Shape := (BankGlue.unpackShape 1913 0x23107692543188831888431888318885431690986881698831698818843109698628809810988310980981886245138883188851388813888451309798098378883179098788109885130988388137988378882451388831888518818845136088088088368883107887887098810888513088838813088838876294953088830989542830188882838842830188882830888642588531888301888825885088088425885138883018888528828876094295389952982938850942882880942838828860942588581892588588094528828189582881706952488438838824884318883886945288288582880624588588451388813888518818825488488451388813888518818864258858828588425885885288288675490980949809428588588754280980984209809809842580985098098095883106794253109798709809810980983179098709869810987885310979870988109881379694886983769869869825130980983788810938873888513798837888179098738887542316958098658881698688316979867988169868823169868816988361981881698842316909488609858098109698688316909798679879817969879823109698609881098688316909868810986884521360488804888608808836488488688136048880886808836488488688231047698878847888409809810488809831407886880788840980981048884885213608880883688813688836888213078888309881037888388378886745230198188019883019880882301998088301989088523019888301988823019888309884253018880880317888188388530188808801378883884882503888038885088078884752360188880883608886882301688880188830618818868801888520138883880318883882031888388034188884887523088830888230888308885208808820880886709452318983882139991895238838823881890942513889138895189178892588588754092318983688809288094231898318982388388409521891892138891098909528828817069452317988188317988798231798818831798879852318883188823188831888645238838823883885288288452388388238830888528828806452138838831881882138838813883885213888388213888188452137887883881378878838821308878834888130887883488852138881388821388813883884625388388538838852188018882038880388862588588528828876450928809288095288288450928809288509288092884609258858809528828809625885885288288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3936768.mids PN4.CrossLeaf.Archive.CrossStrict3936768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3936768.numeric) 168 88) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3937024.mids PN4.CrossLeaf.Archive.CrossStrict3937024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3937024.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3937280.mids PN4.CrossLeaf.Archive.CrossStrict3937280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3937280.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3937536.mids PN4.CrossLeaf.Archive.CrossStrict3937536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3937536.numeric) 0 185))))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00367.records PN4.Certificate.Domain.DomainBlock00367.all_ok 2035 13) (Key.domain PN4.Certificate.Domain.DomainBlock00368.records PN4.Certificate.Domain.DomainBlock00368.all_ok 0 159))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8735
