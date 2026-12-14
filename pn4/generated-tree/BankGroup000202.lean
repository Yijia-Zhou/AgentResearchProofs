import CrossFrames2961408
import CrossFrames2963456
import CrossFrames2965504
import CrossFrames2967552
import CrossFrames2969600
import DomainBlock00271
import DomainBlock00272
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData033
namespace PN4.BankArchive.Chunk6464
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7105049; DFS class starts [2961996, 555847, 34730]; lengths [153, 14, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(5120,7680),(-6144,-4096),(14336,16384),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771283243805269183265454309936575999881961464492040378826905600
private noncomputable def shape : Shape := (BankGlue.unpackShape 333 0x731026458858884688688642785887858827858878588428828802468868948824678588867958884658886588993102645088088508808848864588588588264570838903893188970880838957389038931889738908389548848865401881783887880188137888788407887188138880388718813888548848802645885885885688488265417808878817888417887881788854884885641088818848846108888618889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2961920.mids PN4.CrossLeaf.Archive.CrossStrict2961920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2961920.numeric) 76 153)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 839 14)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6464
namespace PN4.BankArchive.Chunk6465
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7105382; DFS class starts [2962149, 555861, 34730]; lengths [366, 118, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(5120,7680),(-8192,-4096),(12288,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155347578197887122147795562894334682558614243329152405504
private noncomputable def shape : Shape := (BankGlue.unpackShape 967 0x2904516203897389348890878389208788088620838908820888160278389788273893488978389027888728823898620878389088208788851602783897882735889358897389389023898278389788620788378890838920878881602738938978827348893488973893890278882738938978862078873893890878820878884516732458858088485889234580885088081688893458808588973248889245838935808893488963724888248588488973892389389167423088938923058917858989038931889234018815898015898156389895899034889341881589897423898230889083892403893890389358990389348589963274884808878088972389389234889389516732508488048841881880588584889325048841881880418818841638988163898805848854884168881889732580880858892350880848890389358896327085880588581887088085889327808878891672034588588934157987985881578885889034889341588815888902341568808881588893148889321456389389638938956389389638938945389389538938914568868856886884588897203488934688688903893488902345885889389234568818856881889345881889632708148880188148887088081889273088930818897389389)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2961920.mids PN4.CrossLeaf.Archive.CrossStrict2961920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2961920.numeric) 229 27) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2962176.mids PN4.CrossLeaf.Archive.CrossStrict2962176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2962176.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2962432.mids PN4.CrossLeaf.Archive.CrossStrict2962432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2962432.numeric) 0 83)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 853 118)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6465
namespace PN4.BankArchive.Chunk6466
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7106349; DFS class starts [2962515, 555979, 34730]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(7680,10240),(-8192,-4096),(12288,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155347578197887122161088045676279877804356542409352433664
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 971 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6466
namespace PN4.BankArchive.Chunk6467
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7106350; DFS class starts [2962515, 555980, 34730]; lengths [177, 94, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209600551377179321951578898958324798044228044788819523872509952
private noncomputable def shape : Shape := (BankGlue.unpackShape 541 0x7314290567989679389956791889679318899029567939996793899529679138989296793188992940586895679896791889056896798956791889679199993102945631788288938963178878893895631087880889389631087880879893995429671348894838931584885828897838929613758688580868897358895389328893188942967314808848893140880862888428808288973893188929673108648880962899931062899625885895890288265888658989739931889290456128888617828888561288886108278882881884561728825888782881886174828820848808878238981788856172389825808808873892881886172389088023898238938972882389817828889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2962432.mids PN4.CrossLeaf.Archive.CrossStrict2962432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2962432.numeric) 83 173) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2962688.mids PN4.CrossLeaf.Archive.CrossStrict2962688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2962688.numeric) 0 4))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 972 94)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6467
namespace PN4.BankArchive.Chunk6468
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7106892; DFS class starts [2962692, 556074, 34730]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(5120,10240),(-4096,0),(12288,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374467783753248061879360509590695709979250810927315963904
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1066 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6468
namespace PN4.BankArchive.Chunk6469
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7106895; DFS class starts [2962692, 556075, 34730]; lengths [135, 67, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-4096,0),(12288,16384),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841945987065325038275260325927142844402220407213294177935708160
private noncomputable def shape : Shape := (BankGlue.unpackShape 403 0x3140295763899631088088931889736088993601881488288081889295763199996314085980858805885848893158089588976319893896310458884795887858804289847828858893108488084989029573896348893897389364888929573689963410888893488973648989364108888418889029456178083897881798876981630889389608885768961881887688163898688429576996130858893891389389761389818916302882889308896328892882957639986138938918876188816389389648889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2962688.mids PN4.CrossLeaf.Archive.CrossStrict2962688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2962688.numeric) 4 135)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1067 67)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6469
namespace PN4.BankArchive.Chunk6470
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7107300; DFS class starts [2962827, 556142, 34730]; lengths [823, 65, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(5120,7680),(-4096,0),(12288,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155347578289232368277551903446011330585053385644746756096
private noncomputable def shape : Shape := (BankGlue.unpackShape 1775 0x40295631074882588874582885885488248848807288288725888258488588931078875885828802887288288963071288288124888248887142588828824588848812456880885884588824588588488930178878871488288124884882488895296731540288288088042788688288427863898786085888278878805488248848854288842786887868828893154028826588865888028828804260838908860838882688842654788847389083893895488347888960583188854188841388788388508808318882643898864588885024888426886882880246188884688842615878488587881588861085888188268868893175084880488462888850488428880428884268868828875088028842888508288024888426888288929673104257868878389578688788528828845276886348893897688608318880838872688826348893896083880838852784887868827848878488042578688788588258858842578618887816888578168887816888258858893104256038937848890838930688678488895608318880838806886318883882563898389568808688425673408158880889430188158858893081889347088081887889673408158880889430188152988588930818897340888934081888956031784887887848831742888425888874884288874188841288288188031887883147888788478188788063178878878488318878867314588848841888134258888458884328828838873188488314888418882546378893896884637889389389564083888408884603883188838868802456108788810888108678880868856881884516888108885884251674088840838980788784886078878488087881674088840838987088408886748808389780885160288728828808288608288816028874882880878860828882546188884168888516888146888893710426888288465288782882882688688024884884265889688288104256886885882588588426537889738938958856083188886083188885286886288802458858845888426518818858856886188826588858890529637408188840188188188937088084889296370188418881408288808488937084880841888952963471580885808815088082885808871881588893471588851881887858892963471058828802885881028825885880288288718818893471088088108588088781889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2962688.mids PN4.CrossLeaf.Archive.CrossStrict2962688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2962688.numeric) 139 117) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2962944.mids PN4.CrossLeaf.Archive.CrossStrict2962944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2962944.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2963200.mids PN4.CrossLeaf.Archive.CrossStrict2963200.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2963200.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2963456.mids PN4.CrossLeaf.Archive.CrossStrict2963456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2963456.numeric) 0 194))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1134 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6470
namespace PN4.BankArchive.Chunk6471
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7109075; DFS class starts [2963650, 556207, 34730]; lengths [208, 69, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(5120,7680),(-4096,0),(12288,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155347578289232368277551903446011330585773972580242313216
private noncomputable def shape : Shape := (BankGlue.unpackShape 553 0x0294561073892887328892358893890288278881028827888082881607389238987328892348893890238987389238986208783890878820878885617389308897828813088908816730889308893788962788088278884295167032588893528824888902358488935889352488824168888488970328893582889025838958835828896327088085887808893278878891670234588893488932451881885884158888902341588858893488932415638986389858858841588818897023893893248889023488938932461888848896327084880848878088927389308893788929561473088935889378894328893891347888943898164730889320888973893894738932889389674389843898743898389)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2963456.mids PN4.CrossLeaf.Archive.CrossStrict2963456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2963456.numeric) 194 62) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2963712.mids PN4.CrossLeaf.Archive.CrossStrict2963712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2963712.numeric) 0 146))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1199 69)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6471
namespace PN4.BankArchive.Chunk6472
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7109628; DFS class starts [2963858, 556276, 34730]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(7680,10240),(-4096,0),(12288,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155347578289232368290844386227956525831516271660442341376
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1268 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6472
namespace PN4.BankArchive.Chunk6473
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7109629; DFS class starts [2963858, 556277, 34730]; lengths [106, 79, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-4096,0),(12288,16384),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209600551377179413296825028714665349720876071948548774962417664
private noncomputable def shape : Shape := (BankGlue.unpackShape 369 0x371402956793899679389929567999679399902956896798929567989679389902945689679895689689429567918896791989295689679891029546310880889389631889846301881788788931989637808893894529631578878088587808893188929637108908689102884699802884288893799952963458788893992963748841888938929054610888861888461087888188613898854617088258883891886138988461738902883289978288179896178488889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2963712.mids PN4.CrossLeaf.Archive.CrossStrict2963712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2963712.numeric) 146 106)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1269 79)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6473
namespace PN4.BankArchive.Chunk6474
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7109999; DFS class starts [2963964, 556356, 34730]; lengths [0, 1, 0]. -/
def input : Box := [(0,8192),(0,5120),(0,4096),(5120,10240),(-8192,0),(8192,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711026303944454376634266720252591095916807735725013352448
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1348 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6474
namespace PN4.BankArchive.Chunk6475
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7110001; DFS class starts [2963964, 556357, 34730]; lengths [331, 147, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(5120,10240),(-8192,0),(8192,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711026303944454376634266720257542931631812982738664833024
private noncomputable def shape : Shape := (BankGlue.unpackShape 955 0x5467132905478868846788867888546788867888467138981887188867138908838971888932909451891688956189861788989132905488488548847887889329094588588913729058488548848829095848893297095848809588967132905488468868854688688467318898788678889329095461898688461788986189891329045885885488488932909548847898913729058858488290958893729095848829095889461370294516886880831889560878880867888294567130889082881389813788978806738983896731889318893188956703893188908318893718889607389873188931889038931889029458858829547618888768884708389870828889730929451678889109678889516709880989109678889929093451891895189189913702945885882954638986389846318898630889829095488468968993290974581895688688458858896371029456088808678885678886088829546703893188908389730889867308893897884607389873188938930878896730889389378892909451670988891609788098956178891891678889129045885885476888768884768897882909547189878841897889317290548848854638988463898688290954884882970954688846886880954884889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2963712.mids PN4.CrossLeaf.Archive.CrossStrict2963712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2963712.numeric) 252 4) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2963968.mids PN4.CrossLeaf.Archive.CrossStrict2963968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2963968.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2964224.mids PN4.CrossLeaf.Archive.CrossStrict2964224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2964224.numeric) 0 71)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1349 147)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6475
namespace PN4.BankArchive.Chunk6476
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7110957; DFS class starts [2964295, 556504, 34730]; lengths [475, 139, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-8192,0),(8192,12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546318707445482786828894529881307063780625415767459931115520
private noncomputable def shape : Shape := (BankGlue.unpackShape 1227 0x467135294067188886758188858806758887886758188878802946713580889582389815838958288713895881886731580885808895389318897318893588929467513894881342880828894288238908851389813288923890885718838971348893288931889675138938913028828488903288932488895389310882889753893108828895389318899352940618886178888067188886715888588581882904167258888788672888861720858808828872389828817882884167538924838938958238985788728886732889258882583898617538932088895389238938937288891758238985828832889931529048847888290476188887638988476581885838958876583895838968952940880882904718887618888471658882881897615883891882889371529408808829046389867888465831889865788738938982950488488046886884615888861588881529084882904884678996789929508488048846896899671354290678886758888290688678884029675138983108808893582889731889389296753188931408882488488953893148828897538931488288958318892906758389188738986745838958845888758488488935294067188886738987880678887688829046173288928873898178878867138981887884671538932088893588915838938971583893891582883897614588838918861888913529408808829407638988765838958880789768899329540880884076888761881888078876888971352940880882904678888467583895888678889329504884880468884617888867888913295488408689088929354884086890889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2964224.mids PN4.CrossLeaf.Archive.CrossStrict2964224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2964224.numeric) 71 185) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2964480.mids PN4.CrossLeaf.Archive.CrossStrict2964480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2964480.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2964736.mids PN4.CrossLeaf.Archive.CrossStrict2964736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2964736.numeric) 0 34)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1496 139)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6476
namespace PN4.BankArchive.Chunk6477
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7112190; DFS class starts [2964770, 556643, 34730]; lengths [185, 44, 0]. -/
def input : Box := [(4096,6144),(0,2560),(4096,8192),(5120,7680),(-8192,-4096),(12288,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323629831448844230112712603453792951465492394403516403712
private noncomputable def shape : Shape := (BankGlue.unpackShape 457 0x2954671302588825488488584889023893892358488935889130288258889028823588938971308582889038923893891308588908238986703125888258889312548846886885848825488488588903128889312588825888973108258880825888930188128828894607312488828891328892389871324589508894858992348589934889132488892348893890317882788893172488828872488828896073124888248889312882889731245086880838950868808389458858824508808850880884889312548848858824888903712882881889371256888588258881258882889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2964736.mids PN4.CrossLeaf.Archive.CrossStrict2964736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2964736.numeric) 34 185)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1635 44)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6477
namespace PN4.BankArchive.Chunk6478
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7112648; DFS class starts [2964955, 556687, 34730]; lengths [571, 73, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,8192),(5120,7680),(-8192,-4096),(12288,14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756127470402218010456242844183978553375962293786764149544960
private noncomputable def shape : Shape := (BankGlue.unpackShape 1287 0x294671354028828802688826588865878880426888267085888088678884264878886487888267548848081885808488578874808808867518801881488858081885788087889542308890838902389389236588893688902348168889348188942316888931889231675848858858788674888893167288886889153028848288930248848842882768897688895203894838908483890234889389243893718889438937889713542880828802488488428826588868895324880889023488938942389823688938953108288288931028824884882084880889670315246886884688688246708583890880878867083588908870888460871888088670828880882546886884617088808818861788818854884168881688895132465878858865878884658708885886587088858893246581888658188846188861888913246750389389031889314884889508803893188975088038931889580838967503893890318893148848895088038931889750880389318895808389467051881388851388813288288238880581885188138887058858138880858188670518813888513888132882882388805828852882388188705885813888085828892346175088029832989580838975808389085881587088858088617508808389580838975808389583891758088588788934167082588808288087886278888167085828808878867888931502882748887488802748887488827465888658088848874608886088848852087488808788024884882741688861888488741881888973150288268868802648886488826458788587884886458088758888520868808802648888264188188864888935108288208881028826488864888028826488889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2964736.mids PN4.CrossLeaf.Archive.CrossStrict2964736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2964736.numeric) 219 37) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2964992.mids PN4.CrossLeaf.Archive.CrossStrict2964992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2964992.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2965248.mids PN4.CrossLeaf.Archive.CrossStrict2965248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2965248.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2965504.mids PN4.CrossLeaf.Archive.CrossStrict2965504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2965504.numeric) 0 22))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1679 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6478
namespace PN4.BankArchive.Chunk6479
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7113936; DFS class starts [2965526, 556760, 34730]; lengths [224, 90, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,8192),(5120,7680),(-8192,-6144),(14336,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323632824558525557635298368406465203390732805389250746368
private noncomputable def shape : Shape := (BankGlue.unpackShape 627 0x296713042568895688925607887483894880878895068867188878894254867888954688670888188925674081880318891389538938940880389138958807483894884788731889389956071482882881887148238838842882388814828848288017887881748388488748889902345188951608788868899345895108889943251486884868895168889923516740880298389084838907884873898674838938908483899935160788724888288082788862788889910324589570888948589934258957889257608808889570688618888990234589578899348589934257889589257168888957108888991370428825688958942589589256084838989560818889024858948589425895892568895688990732485894858992348589934889743258958993256188895618889932458956899485899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2965504.mids PN4.CrossLeaf.Archive.CrossStrict2965504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2965504.numeric) 22 224)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1752 90)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6479
namespace PN4.BankArchive.Chunk6480
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7114564; DFS class starts [2965750, 556850, 34730]; lengths [0, 1, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,6144),(5120,7680),(-6144,-4096),(14336,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323632824604198180700176538679827647325741909464997451776
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1842 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6480
namespace PN4.BankArchive.Chunk6481
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7114567; DFS class starts [2965750, 556851, 34730]; lengths [760, 227, 1]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(5120,7680),(-6144,-4096),(14336,16384),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009361129931595246711779923459855306680902539723151090307323904
private noncomputable def shape : Shape := (BankGlue.unpackShape 1975 0x03125406738983896731298298931889731889389607389873129829893188903897318893894067389838967312982989318893718889036788896731298298931889371888954067888672188828872888067888672388828872888406886718887880688673188887882451068867298878808678881068867298878808678885106886729887880867888106887629886880876888451086888108885108688810878889132546703154884829829588931548296884298290868854298298429829188903158829893154884885488482989703158829893156884885688488903188931588588967031548842988295889315429688298429086882908854298298429188291889031588298931548848854884298897031588588931568864888568864888903188931588588946703154889294889314529895290868894529895291889903158929893154889548298990731488298931889731486589842982989314884889760315429889295899315429086882908895429188298990314882989314658985894658985899603148829893145895894578895899031889314884889546071325888288238881388288713254808848086885488488254884885848825348848834818848853883881325885882588825388388588071388288218887132588588258882583885881328828825888670132588828823888132540888408a0868854884882548840888584882354884885488488358858802318881881325848858825888235885885880713288828823888713258688588258882583885881328828825888406713248882882388813882887138828818867132458950868894858925488948589234589589485893488488132589825898234888388713248882488823488881328882388807613258982882388813882886138828818876132540878808895488924589589458982354889548893589589132648886882488823488838861324887882488823488488388132888238889235416702938932948588902983298907298872938929389670298329890298389029873893891670293893295818890298329897029835829890832989670298329890838970838908389416702938932948589902983298907298873298932989760298329890838906883688917602938932951889902983298960298329890838976029832989083896083890838993541607288872348858838823888028827388878860872888208881670288231885883880823888078872388828867082888082884106728888672318848838823888273888788028827688868810762888688762318858938823888623888807887628882889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2965504.mids PN4.CrossLeaf.Archive.CrossStrict2965504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2965504.numeric) 246 10) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2965760.mids PN4.CrossLeaf.Archive.CrossStrict2965760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2965760.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2966016.mids PN4.CrossLeaf.Archive.CrossStrict2966016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2966016.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2966272.mids PN4.CrossLeaf.Archive.CrossStrict2966272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2966272.numeric) 0 238))))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 1843 205) (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 0 22))
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block33 PN4.Local.CapBoxData.ok33 938 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6481
namespace PN4.BankArchive.Chunk6482
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7116542; DFS class starts [2966510, 557078, 34731]; lengths [130, 21, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(5120,7680),(-6144,-4096),(14336,16384),(0,1184),(1184,2368)]
private def inputKey : Nat := 33132389798294470313714072721872190333905918375586410036993522520095304210432
private noncomputable def shape : Shape := (BankGlue.unpackShape 301 0x0312574086880868848874088088488574888748882754188188418884885488748889132754603893189908389603893788908389406389861883890638986318893894588568887540688612888288608271888808288406886188188068861388818845099858892374516083898083891086880885160888688108688088459858893754108688810868884108881088854884889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2966272.mids PN4.CrossLeaf.Archive.CrossStrict2966272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2966272.numeric) 238 18) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2966528.mids PN4.CrossLeaf.Archive.CrossStrict2966528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2966528.numeric) 0 112))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 22 21)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6482
namespace PN4.BankArchive.Chunk6483
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7116843; DFS class starts [2966640, 557099, 34731]; lengths [161, 22, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(5120,7680),(-6144,-4096),(14336,16384),(1184,2368),(0,2368)]
private def inputKey : Nat := 33132357878204693188412087522434222562274853616559340230372090778388820678656
private noncomputable def shape : Shape := (BankGlue.unpackShape 365 0x70312564088087888640880888564888648882564888648885688488931256407389873688938970389318890838948864038937889078873893894885640788713888188078871388818848864018817887880788713888188480882564108788088170888788488641087880881788788488564108881088848864108881088848890312548848854884882548848858893125467888678884688768985467898678884678997689925468967888478978854884889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2966528.mids PN4.CrossLeaf.Archive.CrossStrict2966528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2966528.numeric) 112 144) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2966784.mids PN4.CrossLeaf.Archive.CrossStrict2966784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2966784.numeric) 0 17))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 43 22)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6483
namespace PN4.BankArchive.Chunk6484
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7117208; DFS class starts [2966801, 557121, 34731]; lengths [369, 111, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(5120,7680),(-8192,-4096),(12288,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323629831448844230112712603453792951466212981339146178560
private noncomputable def shape : Shape := (BankGlue.unpackShape 959 0x29045167208348890838920838982087880886270838987882088816072888723488938923898027888273898788267083898087880868851670238982358893892083890882078875888087886270838908870888208788816702389823488938902882389802788827389878826708389088087886708888451672345808805885816888930488485889230488485889038934889270584885488483890588583897058835889085838967234808893088923088938923708889389167230418815898415898156389895899034889341881589893204884815898084818892073488934889734858993485899073893897348589934889673208488088932088892370888937889516723054884188188541881881463898678884889035848893548814688889203584889358174888890389358188972058389358648889038935889205885389389085838967320588581880889320888923708889378891670231450880885088845888931488893214563788938937889567389838973893894538938953893891452688828852882884588892031488893175488488488488903893158889702354881889389235164888816488889315888920358893548818890389358896732018814888081889320888923708188088937889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2966784.mids PN4.CrossLeaf.Archive.CrossStrict2966784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2966784.numeric) 17 239) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2967040.mids PN4.CrossLeaf.Archive.CrossStrict2967040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2967040.numeric) 0 130))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 65 111)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6484
namespace PN4.BankArchive.Chunk6485
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7118167; DFS class starts [2967170, 557232, 34731]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(7680,10240),(-8192,-4096),(12288,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323629831448844230126005086235738146711955280419346206720
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 176 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6485
namespace PN4.BankArchive.Chunk6486
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7118168; DFS class starts [2967170, 557233, 34731]; lengths [144, 116, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607661491912084699801338090921923971100379102849778956827119616
private noncomputable def shape : Shape := (BankGlue.unpackShape 519 0x310295476130889208883188962888760389328893288962998470318896138928831889081997062883896231989188318999529476135288089952088820839908389315808958298969976351088288108288209989352881088288963993892947610328893489902389399324884899031288298913489929399976130288724984999902389389237498993749899310289258858920978909896199319992904517268888728881720888872888571628882881981720868888728885417623089938925808989723893892997162308893892085888236889389126999298417320868908689997328899712630899308996083890838923688938912399999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2967040.mids PN4.CrossLeaf.Archive.CrossStrict2967040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2967040.numeric) 130 126) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2967296.mids PN4.CrossLeaf.Archive.CrossStrict2967296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2967296.numeric) 0 18))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 177 116)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6486
namespace PN4.BankArchive.Chunk6487
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7118687; DFS class starts [2967314, 557349, 34731]; lengths [182, 106, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053410887941685823865794828792405916960765859986295543860056064
private noncomputable def shape : Shape := (BankGlue.unpackShape 575 0x31702954631788288938963178828893894631087880828893188963018817882889319895294631578870880885288208889318896731580828858088935188108828893188929463107488288748628884958902788827488978893108808896317026898652882895890288528828970288265899589029925889931788099929054673899967899467318899967309999954673581999996735828899946731099999967310982899997290546128888612888846108288818861082788828818854612580880882088818861275808808808788238908818846120389438978908389208389088128886102738987887238938923899237889083891299929054689689416898169985461728899967188994169967298996712898999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2967296.mids PN4.CrossLeaf.Archive.CrossStrict2967296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2967296.numeric) 18 182)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 293 106)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6487
namespace PN4.BankArchive.Chunk6488
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7119266; DFS class starts [2967496, 557455, 34731]; lengths [800, 73, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(5120,7680),(-4096,0),(12288,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323629831540189476242468944005469599492652123654740529152
private noncomputable def shape : Shape := (BankGlue.unpackShape 1745 0x40295673012588828815288248848825848858893021888215885881889730188158288288932085880889673012488828812450868808858845888245885884889031288893124888248889370128881248848824888028812882889529673154026888265888678880288288402670858887886708888267548840838985840888758408885886750848803884138888580848875808488588026888267888764888850248848842658886882880246178888846888426175848887588817887886170888788178882688788931540828828840288276888768880288288524088848824087688808840878889735102884288820880881024884884267888678882880248882468884889351248882881028842888208488088929763104256708348890838908738980378897634889868856087388808788078876388868825678887885688788425674031889315885889308188940389318893897403893188930889038943898764301881588588930818893408188896403893188938940838985670314888428884132588828823883883188188043888413882883887031888413588828838808438887061348882883188861432588828838842388838813488842888061888641388288188418882547688688788476888857640838884884688874608888468880245167088808868817086888788578818845108881088858842516740832989088408887084880887640838980886488817640838908840888640888088760843898088648885176082488808860888768868817608248880880868876888257418888417888851788817888931042568868858825885884256708488088867389088856708388088867081880888256888568868802458858845888425617888861888561888618882588588963140275888758882756408880884086888588756084888086885880278882758887588802475888847888427516888188588751881888275888788931024588848842578878858788258858802488488245888458889029567340188158881889342888973584889328896731408288840888931488288973018841888932889529764351288288108288288935818894351881088893588964358188938943582889389297463102882588588028828893102882880828893612888188943612088828812882889361881889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2967296.mids PN4.CrossLeaf.Archive.CrossStrict2967296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2967296.numeric) 200 56) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2967552.mids PN4.CrossLeaf.Archive.CrossStrict2967552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2967552.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2967808.mids PN4.CrossLeaf.Archive.CrossStrict2967808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2967808.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2968064.mids PN4.CrossLeaf.Archive.CrossStrict2968064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2968064.numeric) 0 232))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 399 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6488
namespace PN4.BankArchive.Chunk6489
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7121011; DFS class starts [2968296, 557528, 34731]; lengths [219, 52, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(5120,7680),(-4096,0),(12288,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323629831540189476242468944005469599493372710590236086272
private noncomputable def shape : Shape := (BankGlue.unpackShape 541 0x2904516702882358893892083898708288288672083898288278881670238982348893892083890882708389088087886720838982088827888561732889288728881728887881762389389288628887628886884516732508488048841688880588548841888923548840888935808897235808488905883588923580889358896732085880889320888973258889328891762304158885884157688876888588158889034889341588818892304884588890389341888962304884178888903893488923084889083897632084880889320888962308893892389389571643288938942389886438984389816428884288864888176432088893894238988462389828868876423898828862888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2968064.mids PN4.CrossLeaf.Archive.CrossStrict2968064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2968064.numeric) 232 24) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2968320.mids PN4.CrossLeaf.Archive.CrossStrict2968320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2968320.numeric) 0 195))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 472 52)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6489
namespace PN4.BankArchive.Chunk6490
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7121552; DFS class starts [2968515, 557580, 34731]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(7680,10240),(-4096,0),(12288,16384),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685756323629831540189476255761426787414794739115009670436114432
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 524 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6490
namespace PN4.BankArchive.Chunk6491
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7121553; DFS class starts [2968515, 557581, 34731]; lengths [105, 36, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-4096,0),(12288,16384),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607661491912084791146584220678264522777027130009508207917027328
private noncomputable def shape : Shape := (BankGlue.unpackShape 281 0x31294057632889389689763218889328892885763258418881588893258488188963893997631408288288248848893124884882089893269989507638988764389843898807638938987436288288938938929405716288828818871268882881885716238938923898268868812889716243898488238982389389198057688871888571688887142888889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2968320.mids PN4.CrossLeaf.Archive.CrossStrict2968320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2968320.numeric) 195 61) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2968576.mids PN4.CrossLeaf.Archive.CrossStrict2968576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2968576.numeric) 0 44))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 525 36)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6491
namespace PN4.BankArchive.Chunk6492
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7121834; DFS class starts [2968620, 557617, 34731]; lengths [135, 65, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-4096,0),(12288,16384),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053410887941685915211040958548746468637413887146024794949963776
private noncomputable def shape : Shape := (BankGlue.unpackShape 399 0x731290546731889389389673898846370818808188931889637188893895467315808858288935288128889738939967345888938978846731028845882980288248889310288248882088893179878896734188893418889379892905461288886188846120888886178888456172588828873898188617208389083892389088738928817888561788886174888788188931295406789976328899908768994076389997631288899907689976389992905468984678997894567188997612898995789768999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2968576.mids PN4.CrossLeaf.Archive.CrossStrict2968576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2968576.numeric) 44 135)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 561 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6492
namespace PN4.BankArchive.Chunk6493
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7122237; DFS class starts [2968755, 557682, 34731]; lengths [286, 274, 0]. -/
def input : Box := [(0,8192),(5120,10240),(0,4096),(0,5120),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052210959122231236364162078241946023273553178148864
private noncomputable def shape : Shape := (BankGlue.unpackShape 1119 0x509413672940958388509388093882095418984388388409518938809518938872094538838858840951893880953883882094538838189583884509189093818950938809381896754290918909291894290913899092916989294509189091683899509189091683899754290918929091894290917838992909138995294091389909138992940913688990913688999316740952982938809295982409588095885094880943888709425885838825885882094583885838850943888094388388961745092980929698295098096985409296982909840929691890929698917542909829098409293892909389542909389290984290931899092931899940931670954293882938842938829388092543883884388388453883885381893818972094538838853883884095388388095388381892095438189381894381688938168894095381893816889095381893816889916709452931899293189952931899293698909429516838993189952916938992936818997094295138993178899295317889931788992940951368788993168788990953168788993160887889990931670952943888294388809524388843888243888438838872095438884388809543888438838809254381893868843818938688543818938843816889381899167409529693892969389095296982969809452963893892963893892956838968389740929531899317889909529389293189909429531687889931687889952931688992931688999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2968576.mids PN4.CrossLeaf.Archive.CrossStrict2968576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2968576.numeric) 179 77) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2968832.mids PN4.CrossLeaf.Archive.CrossStrict2968832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2968832.numeric) 0 209))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 626 274)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6493
namespace PN4.BankArchive.Chunk6494
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7123356; DFS class starts [2969041, 557956, 34731]; lengths [405, 326, 0]. -/
def input : Box := [(0,8192),(5120,10240),(4096,8192),(0,5120),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052210959122231236364167030077661028520567098064896
private noncomputable def shape : Shape := (BankGlue.unpackShape 1461 0x409513267409588095838845098098095818974095885098093884509809850980918967409809588458809588470985887509809809588672450980918950918909138894509809850980918924509809168895091890916838894509809850918909189274509809138895091388909138788945091890913828895091388909138682889745098098509809138894509809189509189091388991362745098098509388098450980985093880938874509885098098450980985098098274509809388509388093884509388093885093880938189740958850980984509809850980986274509138890938169995091388909381698945091386889091386889509138688909138698974509189091895091890913889409518913889095138891388927409513878891387989509138788909138792889409513288268868891368862882788890951368862882788891368862882788897409513889138890951388913889409513889138288909513828891382688899095137624095189388509809840951891890951891892409538838850980984095885091890918962409581890958840958809588240953883880958388409588095818967209541898418918940951891890951891892540918909698094168896884095189189095189189720954189841388918940951891388909518918925094138891890941386889138894095138891388909518913889913675240938809840980982409809840980982540938809840938809845098098509809872540938809840938809854098098409809824509381890938189509388093884509189098509189098672540913889091894093818909388509418984091890982095416838896818941683889681894095168891388950918909189725094138891388940913878890913889509413889189094138891892095413688628828891386889413688628827888913688687889095413828891388941382889138899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2968832.mids PN4.CrossLeaf.Archive.CrossStrict2968832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2968832.numeric) 209 47) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2969088.mids PN4.CrossLeaf.Archive.CrossStrict2969088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2969088.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2969344.mids PN4.CrossLeaf.Archive.CrossStrict2969344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2969344.numeric) 0 102)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 900 326)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6494
namespace PN4.BankArchive.Chunk6495
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7124818; DFS class starts [2969446, 558282, 34731]; lengths [280, 270, 0]. -/
def input : Box := [(0,8192),(5120,10240),(0,4096),(0,5120),(-8192,0),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797442540160677847673569784167611566813425384308736
private noncomputable def shape : Shape := (BankGlue.unpackShape 1099 0x5094631725094880943888450980938850980938825094688388094381893818954093880938840938189093818991754290982909688294097861898096783897985294096189809638982940916389389909316889993172954884098098250948809488540980980948897129548098409809891295409809840961898096189896317095428828824884388825094880943868838854098098094381893889175409298290984092963898092968852909463898688429093618989092963893899317295489098254098098094885409880948891750929842909809298529094882940968909890943167209453883885388388409538189388095381893818920954381893818943818938168894095381893817889095381688938168897294095880958820954388388438838840951891895093880938891672940957189138997189138995091793899091738938992945091367887889909137688688995091367887889909136788788997294509689096798950968909619992954096138998096138998409163899909163898991637209543888438838809453883885838820954381893818943818938189094538189381895381893818974095296389189291378899095296189829168894295093167888990913678878899095291638938992913688993729095488488209546898438885094884091890987450929829096189950929809298429509613899809613899189295096189809618989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2969344.mids PN4.CrossLeaf.Archive.CrossStrict2969344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2969344.numeric) 102 154) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2969600.mids PN4.CrossLeaf.Archive.CrossStrict2969600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2969600.numeric) 0 126))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00272.records PN4.Certificate.Domain.DomainBlock00272.all_ok 1226 270)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6495
