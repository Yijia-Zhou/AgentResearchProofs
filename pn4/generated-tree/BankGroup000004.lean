import CrossFrames0049152
import CrossFrames0051200
import CrossFrames0053248
import CrossFrames0055296
import DomainBlock00009
import DomainBlock00010
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData000
namespace PN4.BankArchive.Chunk128
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 137819; DFS class starts [49660, 18879, 369]; lengths [209, 28, 0]. -/
def input : Box := [(6144,8192),(1280,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610286101850862944645140059817920182611680451819535306600765440
private noncomputable def shape : Shape := (BankGlue.unpackShape 473 0x39760528848854288792884782887828804258878588782188842178588588758851388818872188588215398885138881886052418818841881882418818841881882514683986839848814683986839848854168387886881693878838841693886881683878838805124398398438838088248848841239838828812398388288215439768860880829839768860880829843970880868839708688086829854397883978843978839788514308786887086880688659859837808688708688068865981598843878088387808841378088708688086818838788137808688708688086188148883878088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0049408.mids PN4.CrossLeaf.Archive.CrossStrict0049408.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0049408.numeric) 252 4) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0049664.mids PN4.CrossLeaf.Archive.CrossStrict0049664.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0049664.numeric) 0 205))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 447 28)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk128
namespace PN4.BankArchive.Chunk129
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 138292; DFS class starts [49869, 18907, 369]; lengths [362, 33, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-14336,-12288),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610286298013285330832167618862820804388658902642392798391719936
private noncomputable def shape : Shape := (BankGlue.unpackShape 789 0x713956024887887924869848802487887848874288288421880858821398838088062882488862488788428878288390654888542887884886547828878288488547828878288478878813960524687886878846878878688248848852467887188108839867987139881398398467887081880188158886781887380881083883882468788786884786887868805243970880818873918839108884708808381887083880838188247887884788788524715390868839839508881395068868488088395086888713950868883950888139506886488488086883950868488088470385885318816888388031885168888153682886828838835688856888731085880880188516888831058856848880856888015688858851628828868488168882478518887588518884758850838887588538883960542882884828852416939881396988416878881786888428821881880542188188213988138884288288542139780883981378878085883882139780858839817388380858838788421881788821788817888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0049664.mids PN4.CrossLeaf.Archive.CrossStrict0049664.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0049664.numeric) 205 51) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0049920.mids PN4.CrossLeaf.Archive.CrossStrict0049920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0049920.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0050176.mids PN4.CrossLeaf.Archive.CrossStrict0050176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0050176.numeric) 0 55)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 475 33)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk129
namespace PN4.BankArchive.Chunk130
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 139081; DFS class starts [50231, 18940, 369]; lengths [276, 93, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067125023703391396609354239716102215578857510270947328
private noncomputable def shape : Shape := (BankGlue.unpackShape 737 0x39760529479188791882947918879188542979169882979198429791698829791398804529178398829781882951783988781398842951783968878398719913968882957188139680883987188139086883986052941396978839788139786983978829417398396983978813978698398295416399397088485983968788139697088058858839687884167839839784883968788139769088690828839786980295413970868806886848839788139708688086818839780884139708808688397881397086880868588397882954139760848598048848288604859845982859804859842882159881598839768860880828813976018824884880148881248848828860528818821588815488488588012588588288215488488588154884885883976808860828808288413976084880848588640880828804858845885288839768868088139706858864885488860518882158885188805148884885214888148882848839708688608808288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0050176.mids PN4.CrossLeaf.Archive.CrossStrict0050176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0050176.numeric) 55 201) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0050432.mids PN4.CrossLeaf.Archive.CrossStrict0050432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0050432.numeric) 0 75))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 508 93)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk130
namespace PN4.BankArchive.Chunk131
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 139818; DFS class starts [50507, 19033, 369]; lengths [282, 142, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391969796077446514699155483270059117224572493852856320
private noncomputable def shape : Shape := (BankGlue.unpackShape 847 0x7139562904796987918847969189796918902947839878139839842979513983983982971883915888629048847988290488478878839602945798857988452979188298295791888504297818829781884297818829781398804298298429788297881396502947691886188108398398716939839816839588396884296739913983997153988398153948839839588297691539883986139839813950888395088802947698683987818829475698869539887588568398850294739510888839150868808808568887139508883908813950868883908568884297513964880883968088391885139648088480883964808848088391488488297395106886828808688188395160288288028824884880684886488482881086880868802947588539887398395882947539885391886887539885391883983960295417868878817839839847818878188529416798783983969817398396983978829471881887188188054291739839088398291739839088397884297818829718813988529417395883956888397881739508883950688682880883978088294718815888739839188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0050432.mids PN4.CrossLeaf.Archive.CrossStrict0050432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0050432.numeric) 75 181) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0050688.mids PN4.CrossLeaf.Archive.CrossStrict0050688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0050688.numeric) 0 101))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 601 142)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk131
namespace PN4.BankArchive.Chunk132
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 140666; DFS class starts [50789, 19175, 369]; lengths [0, 1, 0]. -/
def input : Box := [(0,8192),(0,5120),(0,4096),(-10240,-5120),(-4096,0),(-16384,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798385983576716185266102533736920065534130544031326814208
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 743 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk132
namespace PN4.BankArchive.Chunk133
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 140668; DFS class starts [50789, 19176, 369]; lengths [181, 125, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798385983576716185266102533741871901249135791044978294784
private noncomputable def shape : Shape := (BankGlue.unpackShape 611 0x51397629095479198791884798798029541881884188188294578188781885781887818806529417988139884291798829179878829541083983981398398417887881788788654291739839688397882939718818842917398398783982917839878829451397088082883978088173908839086887398390885139780883978817398390868878398397609429588529829809429588295880964529139892913989529139892918945291397889291397889295139891398917396290954884892904588588547987984883960542918829179882941881798854297188139882917887884297882918805294178881788842978829188542971398813983982917839878842978188297818873960942958829588094295882983960942951898295189809452917889297882951898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0050688.mids PN4.CrossLeaf.Archive.CrossStrict0050688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0050688.numeric) 101 155) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0050944.mids PN4.CrossLeaf.Archive.CrossStrict0050944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0050944.numeric) 0 26))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 744 125)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk133
namespace PN4.BankArchive.Chunk134
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 141282; DFS class starts [50970, 19301, 369]; lengths [56, 45, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-12288),(-4736,0),(-4736,-2368)]
private def inputKey : Nat := 24764442496132673516952818643355817592046883826989927057410054515164941668352
private noncomputable def shape : Shape := (BankGlue.unpackShape 201 0x396450297939691992979693918802979139982979691880529791882979829579691887918840295719813908688390887188139088398529713988139647988478088839684882971881394685888394688852907813988783914888290781887813988)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0050944.mids PN4.CrossLeaf.Archive.CrossStrict0050944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0050944.numeric) 26 56)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 869 45)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk134
namespace PN4.BankArchive.Chunk135
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 141483; DFS class starts [51026, 19346, 369]; lengths [807, 148, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-12288),(-4736,0),(-2368,0)]
private def inputKey : Nat := 28948400186681595422121100896606774700011800867549385326317653253174935441408
private noncomputable def shape : Shape := (BankGlue.unpackShape 1909 0x3964290539769108908861991085880858871396908839698169390848839690885673993997391458984589839145099089528928845298099529897691394983948869139450990885983940588529985882905739169883969148881739839698783969857618813983986139991439588398394288871694883981694398839694884052939710268886428884288806886488488106258882488864528828858842539839858825888064884886458858842882882971390258885468884883908458881390268588688564288842882886488428883906848846588588685882953971640579288782887588528828870880588588402785887858872588588253918813988531881883818802788872882588588640785887825885887808288407812888728821588858808782881640526839868788268398786885267883971881886788738488318808488267997398391886798738188318818805268882688825684788868788569788687884025397188108883971881088853087887808188738838081882539716488408886848816408588840858298088640829884082988173946808883946082980829588680883974688846088082986885731084688808801488841688688188310688648845888084688801684886886415888188145828884588873108468880881084688808468883104884685886880846888104688846588528886880488468588688025397883978857838878825394781888743988439188857438884318868887438884318818886405218818828825169398813988516838838813869880258858825885188188401523983882398388258858821539786848839784688853983981537887088084688837887808468885387883878801528828828821539839839815388388588713945607887828802887821883886088087886578885087888394650878885087828808865885088813946502781887882768188691398876938868318818802882788788502718813988738838088271394883981394508888394588873188158883150848880881540888850848880278878827851888785388865028827887880828850278878827841888784388802882883946052888521398817888288052188188288521397888178388388218878865082880885028821881880828852903971468884881406886588288688408688873914680888468883941652882880288258858862808805882881688688290173946888394068856888688739839408887139468883946888139465288850888688394658850888688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0050944.mids PN4.CrossLeaf.Archive.CrossStrict0050944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0050944.numeric) 82 174) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0051200.mids PN4.CrossLeaf.Archive.CrossStrict0051200.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0051200.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0051456.mids PN4.CrossLeaf.Archive.CrossStrict0051456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0051456.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0051712.mids PN4.CrossLeaf.Archive.CrossStrict0051712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0051712.numeric) 0 121))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 914 148)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk135
namespace PN4.BankArchive.Chunk136
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 143392; DFS class starts [51833, 19494, 369]; lengths [153, 57, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067125115048637526365694791392750242738586761360855040
private noncomputable def shape : Shape := (BankGlue.unpackShape 419 0x39764529079879188290798791882950880884029517888781882957813968887813988029588295781887886429051397869839813978839851397694986942888397869813976986940888397882950139788813978698398013988139788398402951397088086883978813970880848839788295139764088840828886401882815888280884012888213988138588808281883976886488408881397468088688460828805885288860880858839748846888290513978488398139788851397488468088839788139784688839788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0051712.mids PN4.CrossLeaf.Archive.CrossStrict0051712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0051712.numeric) 121 135) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0051968.mids PN4.CrossLeaf.Archive.CrossStrict0051968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0051968.numeric) 0 18))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1062 57)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk136
namespace PN4.BankArchive.Chunk137
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 143811; DFS class starts [51986, 19551, 369]; lengths [185, 102, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-10240,-5120),(-4096,0),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391969887422692644455496034946707144384301744942764032
private noncomputable def shape : Shape := (BankGlue.unpackShape 573 0x173964502979829791880298298052982982958845029781882978139839829088502979829788029829839645029713988139698398297169398398163993954888396848802978188297839588529071881398398718814398839829078188781885402971395088839813950848883950888297139546888839548881395460880886884883954608808868848829071398813948839871398398143958883948840297188158839829739853918839829078188781887396402958829579882950880884052982985297818829805298829588394602951783988188295173983968839788781880529178390883982978188529173948839450888588397848829739839188629051888517888788529017888178398398290188788)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0051968.mids PN4.CrossLeaf.Archive.CrossStrict0051968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0051968.numeric) 18 185)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1119 102)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk137
namespace PN4.BankArchive.Chunk138
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 144385; DFS class starts [52171, 19653, 369]; lengths [0, 1, 0]. -/
def input : Box := [(0,8192),(0,5120),(0,4096),(-10240,-5120),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134950490078629007399361706691890257366935979528720236544
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1221 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk138
namespace PN4.BankArchive.Chunk139
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 144387; DFS class starts [52171, 19654, 369]; lengths [404, 428, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(-10240,-5120),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134950490078629007399361706696842093081941226542371717120
private noncomputable def shape : Shape := (BankGlue.unpackShape 1663 0x5413970654291882910988429109882910988529410888108839829410888108839865429168398396882913968088390884291639839868398291396808839088529439107887688688087883910788768858808788429391086878808788291390876888390878806952941398813988294139881398398652941398398139789398294139698398139789397895429139708883978829139708883978829413970888397881397088939789397096529413989139892941398913989529413909891390989294139098913909896095294189189294189139890952941398913989294139891398913970652941398813988294109809813983985294139839813983982941398398139839865429139086983908829391697880882941396983908813978839845293910788768868808788291390688768868839086885291397088088397088829139708868839688609295417398939971889417398973989713983989054291398829188429139839829178984529713908839813983982917396883983976889529739188188297139839818839709629541398913989413989139894529139098929139098952913909892913989609295413989139894139891789909452913989291397899529178892917889413976029451789817898510988178984529168788688297698188295176986983969817839878804529139882918829513983981885294139086883908813908788390884293918829139839862909451693983981398398517398973989139939829054139839813983984139839816983985413978939788139789397894139839816398839839709629541891398941891892945139891895139891398960929541891398941891892909541398913989418913989139762904510980981398851698398139885413969839788139839841398788139839802945139839818851688818854291390868839088291639839839688429168839829168886290945173989739891929698517398973989929405169839816986885176889397891678986880516986881698851768897891688688397609294513989189518918909429513989189295189189629094513989178995178991992940951398913989095189189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0051968.mids PN4.CrossLeaf.Archive.CrossStrict0051968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0051968.numeric) 203 53) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0052224.mids PN4.CrossLeaf.Archive.CrossStrict0052224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0052224.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0052480.mids PN4.CrossLeaf.Archive.CrossStrict0052480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0052480.numeric) 0 95)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1222 428)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk139
namespace PN4.BankArchive.Chunk140
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 146054; DFS class starts [52575, 20082, 369]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-10240,-7680),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731419742631631525617607313151155400783481301017675991959490560
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1650 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk140
namespace PN4.BankArchive.Chunk141
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 146057; DFS class starts [52575, 20083, 369]; lengths [120, 75, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378629355229172810644805773010271431483351259717222303975624704
private noncomputable def shape : Shape := (BankGlue.unpackShape 389 0x45290613983981394088087883908788613948788394879913974598590884859088397459859088485980296148398398139480883908788296147883983948817439088390858843983908839748088480882905639108891390788758858839078875885881639088390788748848839608808788561397959891397504892699699048826949969489524890980288248848839752098902989529099209908861399913970548885428894890482884288289397054888528828802882489489)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0052480.mids PN4.CrossLeaf.Archive.CrossStrict0052480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0052480.numeric) 95 120)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1651 75)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk141
namespace PN4.BankArchive.Chunk142
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 146447; DFS class starts [52695, 20158, 369]; lengths [170, 26, 0]. -/
def input : Box := [(4096,6144),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191466292545426435324996315926135336314092488992239944486912
private noncomputable def shape : Shape := (BankGlue.unpackShape 391 0x4529139076488482886488488764598598425988259859864859845985983970684886485984598598068864884859829139067488874884887648288428852888468868588397068864884858806884868829539107625888258886588588765248848824884882543983984398398548848865488488524888248848807658858868588765488488521888218886528828852882881390762882588868288765248882885248848828865488488524888288390768868876548885288488628852888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0052480.mids PN4.CrossLeaf.Archive.CrossStrict0052480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0052480.numeric) 215 41) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0052736.mids PN4.CrossLeaf.Archive.CrossStrict0052736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0052736.numeric) 0 129))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1726 26)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk142
namespace PN4.BankArchive.Chunk143
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 146839; DFS class starts [52865, 20184, 369]; lengths [0, 1, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,6144),(-7680,-5120),(-8192,-4096),(-16384,-12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191466292545426435324996315926132860434013918231690280458240
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1752 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk143
namespace PN4.BankArchive.Chunk144
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 146841; DFS class starts [52865, 20185, 369]; lengths [283, 63, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(-7680,-5120),(-8192,-6144),(-16384,-12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191466292545380763398829725209941471200849037010832992524288
private noncomputable def shape : Shape := (BankGlue.unpackShape 691 0x5176394059859288059268885926814878848868481088839402598598592481788848718880259139087883985908384885921746839839680829846883968873948680883948688471086880881881073888763883886838830878870868808839640598598059288592788788405985978805927888592714888874818883976405985928805928825916888591884059288259188598059218818825913974888398591378874888388645908805982598598405982880592882598597881739640588528880528828852681488868481882688845028824818848788082880521398398081882885217439839588483987394883984170888788103887568885883788708882518885481888394650888508808860528885288288502882718887481888028828873964085880528885218818828845082880880528885213978881387888288394658850888605885288850828808288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0052736.mids PN4.CrossLeaf.Archive.CrossStrict0052736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0052736.numeric) 129 127) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0052992.mids PN4.CrossLeaf.Archive.CrossStrict0052992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0052992.numeric) 0 156))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1753 63)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk144
namespace PN4.BankArchive.Chunk145
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 147534; DFS class starts [53148, 20248, 369]; lengths [665, 173, 1]. -/
def input : Box := [(6144,8192),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191270133116195602248024734960742069949359057979848846759936
private noncomputable def shape : Shape := (BankGlue.unpackShape 1677 0x3976054268391886808388268391886808388426818868083882683918868083885246188139759883975988691397598839759884618810388738838830878808788638831087880878801881789788246139881397088839788613989139708883978846188103887388388308808788618810388378878830880878805243910788768880876888391078876886880876888403883188178878803883188178878824391087688808788391087688808788403883188178878803883188178885241397605985948298059488594298290813988605985948805985948298397605982959805982959488659088082959813976059298592948805948859294081398839860598592980598592948839760598295980592982959148886082959805982959840317688688768887165982598868598168598688176359488459859288359482884592885920838883659859488659488459859288376598598685987659488459859288648848598301768868878817659488594288288659859488765985948865985980176598592886859876859868871659248885924083880884886594885940818808188165948859428886598594882413976048842982958804858842958829508188088608482980488429829588397608294880488294818860829808294881397604882945885880458858829540818839840888608294880298294588588397068298629488294158885880688629829488403176886887881768248886887684886881736482884288258886428825888425888250838885883648848288648288428825888376488488688764858845885288288648848588310768887642885884528885886488458858807887648848868188017682488868876828868817625488858825408a8488548848864288842588858876548848854288288488658854884886054278982789842788827888524769189876918894769188976999247681888768188847681888768188805427188870888273988708884271888708882739887088825741396808839688139680883968841981897413968088396881390868839298418818854710388368868838086881887310859808801881688598188471038838688380881987103883868838088188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0052992.mids PN4.CrossLeaf.Archive.CrossStrict0052992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0052992.numeric) 156 100) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0053248.mids PN4.CrossLeaf.Archive.CrossStrict0053248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0053248.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0053504.mids PN4.CrossLeaf.Archive.CrossStrict0053504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0053504.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0053760.mids PN4.CrossLeaf.Archive.CrossStrict0053760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0053760.numeric) 0 53))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1816 173)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block0 PN4.Local.CapBoxData.ok0 369 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk145
namespace PN4.BankArchive.Chunk146
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 149211; DFS class starts [53813, 20421, 370]; lengths [212, 41, 0]. -/
def input : Box := [(6144,8192),(1280,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191270133116195602248024734960742069949359418273316594538496
private noncomputable def shape : Shape := (BankGlue.unpackShape 505 0x3976052418818848188241881884882541683988168398841693988169398854169380886981683808838841683888168388388052143983908839488413888138882143983984884138881388825143976298082986829839762980829829088439788397881439708688082983970829688290884397883978854130876888078876598598688380878813087688807887659859868598380878841308788078876848868838087881308788078876815888688380878860524884882488488254188188418818854718891789847188817888052148884882148884882514739887398848814788739884885471388887138888471388881738888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0053760.mids PN4.CrossLeaf.Archive.CrossStrict0053760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0053760.numeric) 53 203) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0054016.mids PN4.CrossLeaf.Archive.CrossStrict0054016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0054016.numeric) 0 9))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 1989 41)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk146
namespace PN4.BankArchive.Chunk147
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 149716; DFS class starts [54025, 20462, 370]; lengths [387, 34, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-14336,-12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191466295538581789275583779861363846927810241130808385492992
private noncomputable def shape : Shape := (BankGlue.unpackShape 841 0x1397605426818868826818868842882885426188139788397886188108788083882618813978839788618810838838088426818868588268188685880524391087880883910878808840838188083818824398398488524139750688648848808850868808839705885688850868881397506886298488086885086829808839705885682988085298841035788857888357688688788576848868878830875888075888756888568883105788857688688788085788801578885788815768288688788576886887884251398398188531881888251398398188531881888605248848824884885247681888768188847681888768188842788827888052471888718884788708882488488524713958839887139088398188471380883888713808838818824718897188847588875888397605248848828852416839881398841683888168388824884880521488488418818824884885214397088839708588843983984130880875888388130878808758883882418813988418818860254888548882548848854188188488052148884882848852418817888417888178882488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0054016.mids PN4.CrossLeaf.Archive.CrossStrict0054016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0054016.numeric) 9 247) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0054272.mids PN4.CrossLeaf.Archive.CrossStrict0054272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0054272.numeric) 0 140))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00009.records PN4.Certificate.Domain.DomainBlock00009.all_ok 2030 18) (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 0 16))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk147
namespace PN4.BankArchive.Chunk148
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 150557; DFS class starts [54412, 20496, 370]; lengths [101, 121, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439232457665403017343669811878810940721252622395239416345939968
private noncomputable def shape : Shape := (BankGlue.unpackShape 443 0x62945017693989739897691394883989017693989769398976914839839895017699973969997691395928939298901769390889739698971693928489693928892940571390488486883908488139939871394808839488139939857139468865985978939468862882881399398713946886588588394868588139488398057139058856986983908586881399971390688685883908688139939957139652992709890980578979975299288599396258859098208789059979913976999399713962084890848950289729990948939620880882588508881939688)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0054272.mids PN4.CrossLeaf.Archive.CrossStrict0054272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0054272.numeric) 140 101)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 16 121)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk148
namespace PN4.BankArchive.Chunk149
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 151000; DFS class starts [54513, 20617, 370]; lengths [274, 104, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731419742631631525617607326443435358632640030776333530258493440
private noncomputable def shape : Shape := (BankGlue.unpackShape 755 0x39762905413969088398139690878839698413968839813968088398541639789397485984893968788139697528808829089396978841639839748883969813969708298088396978802954139708684880868839788139078876588588685883908788413970868808839788139078876818868839788294513976408288059828598048598428821598815988642882808840880828839762880828828688139764088085884088058852888468860880858839768088688513976025885882581885148881880215888158882153984888154884885886208588085880285882158881588839760828808288218808813976028821588851888025885882518885148888602882858802882588588397608808288288629540173989871693989901397893981739997399940178981739897890173989817396989789290541739883981739088399398417398878817390883983984517394868887398817394888788517392688086883987398817392868839873988)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0054272.mids PN4.CrossLeaf.Archive.CrossStrict0054272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0054272.numeric) 241 15) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0054528.mids PN4.CrossLeaf.Archive.CrossStrict0054528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0054528.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0054784.mids PN4.CrossLeaf.Archive.CrossStrict0054784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0054784.numeric) 0 3)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 137 104)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk149
namespace PN4.BankArchive.Chunk150
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 151755; DFS class starts [54787, 20721, 370]; lengths [351, 182, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-12288,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134956476297991662444533236602186596932422048513840402432
private noncomputable def shape : Shape := (BankGlue.unpackShape 1065 0x139765042961398398139488394882916399390858839680884296143993984839814739887539883987394883982916939570880887896397893975088850888042963991398829173983987884293956948848829156939878839698502941395068876884887688839760880884808813950788768868808688390788576886887882941573946886088088394868088739488439839873954688680884883945885688813957602882880288248848860848802884288288768868839756082880488248886885608288028828868840295391886882951648878873983986488788029153988395882951396883968861881886429051769897698917398978957169488693989714998929501769398973989716993969890173999789713983989529407139488398139839871394858839485881394883980713968588396889713956489488688396588588139939698402971688398169869829716886881698829017688973989716886398398196983976029451683988188513968881398845291639839788398291788829513968788396881398829504139708883981390878839788413975486888485883978813975608808868856828868839768884013988173983983980139688398139578883978862940517898188517898178980517898188517398981789829540173988871398818801739887881739688398788041788817898471888173988788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0054784.mids PN4.CrossLeaf.Archive.CrossStrict0054784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0054784.numeric) 3 253) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0055040.mids PN4.CrossLeaf.Archive.CrossStrict0055040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0055040.numeric) 0 98))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 241 182)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk150
namespace PN4.BankArchive.Chunk151
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 152823; DFS class starts [55138, 20903, 370]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-10240,-7680),(-4096,0),(-16384,-12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731419742631631616962853442907495952460129328177405243049398272
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 423 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk151
namespace PN4.BankArchive.Chunk152
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 152826; DFS class starts [55138, 20904, 370]; lengths [75, 61, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378629355229172901990051902766611983159999286876951555065532416
private noncomputable def shape : Shape := (BankGlue.unpackShape 271 0x4290539619599170858808598078875885981639939708488084883969087488856391993917450890829852892984529928858288745288289529828842598599285996391799939174059959952988402892892897405985982884299929503961891478884788863914999394175888728881880139684788839694883916947288886947888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0055040.mids PN4.CrossLeaf.Archive.CrossStrict0055040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0055040.numeric) 98 75)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 424 61)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk152
namespace PN4.BankArchive.Chunk153
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 153097; DFS class starts [55213, 20965, 370]; lengths [873, 82, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191466292545517780571126072266687012962119648721491168612352
private noncomputable def shape : Shape := (BankGlue.unpackShape 1909 0x4029539107658824888458868876452882885884253988588528828846588528828865885880768488684887645885884588588465885886858813970648842888645885884528885880684884658858868588390768868874658858868846858868829539176405268398683882683986838852639839147888788693108808801884788826399391478884886388310888108808805288288526848868488268439886848804523910878808788308188081788823910878808788038838188523918838823983884253917460858808582986808846088085886887642988408298846808868813974608298082958868088408682980883974608808298688408298853107488874685886884688807887468884688807168488688148887641588818814582888458881648845888468883104788847688688788084768887880174688884788814768588688768884768588688788253941788788843917888398534108888401886818884318810888388640528827888527691888769388827681888768388805288288528827887884052739887882739887882571394883981887139488398188573188081883887318810888388052882882573988739885738887388876405218882882513969881398851683883881386988205885880588518818804251398818851881882588588425139768488298398139740888298398513087880788746888488380878813084880488476888788380882513988139885138881388864025885882518818857188918825088088058858840528828825178881788857138888173888802588588258857881881397460526818868828852639813948839863991388388218868850239108883088081882139457088088788578883947588858831084578888084881058854788880488457888802882153988398538886502882688688082885023988241398884381888082884605288288527681888769188828805278878828852713983988731881883882718887880652888528886258858852788738882883974605288852188138882880521888288521394788881380848838821881886508288088502882188188082884062885288288625885188852188178882880628852888628588528828829053917406886858868840868808874086888408688813974085886884086886883947088688788539147652882880528882588588650882880588258858876828868288476280880288288628588208808876886883914765288850828886285885082880887688688476528885088862885088876888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0055040.mids PN4.CrossLeaf.Archive.CrossStrict0055040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0055040.numeric) 173 83) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0055296.mids PN4.CrossLeaf.Archive.CrossStrict0055296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0055296.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0055552.mids PN4.CrossLeaf.Archive.CrossStrict0055552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0055552.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0055808.mids PN4.CrossLeaf.Archive.CrossStrict0055808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0055808.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0056064.mids PN4.CrossLeaf.Archive.CrossStrict0056064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0056064.numeric) 0 22)))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 485 82)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk153
namespace PN4.BankArchive.Chunk154
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 155006; DFS class starts [56086, 21047, 370]; lengths [123, 85, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439232457665403108688915941635151492397900649554968667435847680
private noncomputable def shape : Shape := (BankGlue.unpackShape 415 0x6429507139699396999769139584883959289907139690883969897169394289839699929507391889716939839699907139698398917396989397498942905739106884588588068846988139688398713906886848839608808813969839698571396450880828858088405885788288058828839462859805882882688086881395893958871394068288628925899628808288394268868088628828819929057391408884883918871394688839488139839857391465880886884286888391489873914680888469883914999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0056064.mids PN4.CrossLeaf.Archive.CrossStrict0056064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0056064.numeric) 22 123)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 567 85)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk154
namespace PN4.BankArchive.Chunk155
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 155421; DFS class starts [56209, 21132, 370]; lengths [199, 88, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731419742631631616962853456199775910309288057936062781348401152
private noncomputable def shape : Shape := (BankGlue.unpackShape 573 0x397642905139690878839813969088398513969742982882488939697881396947088878839684882950139698398139694788839801398813946888398429051390788768488684883908788139078874884883908851397640288281882808804288842158881588828188264088840888046888648841888397648808488280881397460828805882858862880828840288268868826886883974688848829051397488488398139478883985139476808868878839478881394768828878839488296450139789398173969893979901739893981799398501739898139789398013988139789840517390889398173968839839851739248840888398739881739268848839873988051739887881739888517394888789173989398)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0056064.mids PN4.CrossLeaf.Archive.CrossStrict0056064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0056064.numeric) 145 111) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0056320.mids PN4.CrossLeaf.Archive.CrossStrict0056320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0056320.numeric) 0 88))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 652 88)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk155
namespace PN4.BankArchive.Chunk156
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 155994; DFS class starts [56408, 21220, 370]; lengths [257, 171, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-10240,-5120),(-4096,0),(-12288,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134956476389336908574289577153863244959581777764930310144
private noncomputable def shape : Shape := (BankGlue.unpackShape 855 0x139746529013969508883969788163993954789789788396789457888588290173983983978813978839788502913957084886808868788395078874884886848829139547608808860880887680886808846878868839547608808860880887688688476886886882901639858839688153968868839568886295013946988394881394695886983946988013983981394883985290139468868839468881394578688858839457888829016883981398398642950173969897398917399973999017399973989139789739992950139799399139749893978901399399139498398429501739648848897396883997139654988548883964985488813999016789789739891768897398929501739688973989139746888939748890167898688139688398397462905139698813988513968488398139882905139087883981398398513974508885884568886883974888139688398629051398818851398818829501394888139478883980188139886429051789817898517398981789829501398813988018818842950173988398173968897880139881739897882950139881397898018813988)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0056320.mids PN4.CrossLeaf.Archive.CrossStrict0056320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0056320.numeric) 88 168) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0056576.mids PN4.CrossLeaf.Archive.CrossStrict0056576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0056576.numeric) 0 89))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 740 171)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk156
namespace PN4.BankArchive.Chunk157
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 156851; DFS class starts [56665, 21391, 370]; lengths [283, 155, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,8192),(-10240,-5120),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020512728808295829916138934985631405374423564480266911744
private noncomputable def shape : Shape := (BankGlue.unpackShape 875 0x29451396702954884882954783918878391884783987839188029543908188390818843908839188294539106886788808678883967088188788539160878808808678883967188108887818870929548398488029548848829543968839688463988639883967092945189189518980952941396889139098942913968892913978897092945885880952948829488167392905488854788788488390294578688788567888788529467398391883986739839188397882946788878688397295094880982904588588548848839760942958829588290958860945293918929688529391892978809542982984885139672905488488457813988781885781887880294513988168885168881688829453916780880886788861739839088397883918851639788398396881678398398639887290954398848802954884882954396188839688463988688397609294588588092945888609429513968891396889295139891890929458858816739290548885488488390294561888856888529467818878861788884296788829688397290958829048854888397609429829829098609452913989298529829809429588298)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0056576.mids PN4.CrossLeaf.Archive.CrossStrict0056576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0056576.numeric) 89 167) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0056832.mids PN4.CrossLeaf.Archive.CrossStrict0056832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0056832.numeric) 0 116))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 911 155)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk157
namespace PN4.BankArchive.Chunk158
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 157728; DFS class starts [56948, 21546, 370]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(-10240,-5120),(-8192,0),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870346628282176402096030200494210884828101936697344
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1066 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk158
namespace PN4.BankArchive.Chunk159
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 157732; DFS class starts [56948, 21547, 370]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-10240,-7680),(-8192,-4096),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870255284429829928383689572869151363739844178104320
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1067 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk159
