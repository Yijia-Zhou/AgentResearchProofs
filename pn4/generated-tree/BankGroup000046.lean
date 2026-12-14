import CrossFrames0647168
import CrossFrames0649216
import CrossFrames0651264
import CrossFrames0653312
import CrossFrames0655360
import DomainBlock00070
import DomainBlock00071
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData006
import PN4.LocalCapData007
namespace PN4.BankArchive.Chunk1472
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1599097; DFS class starts [648591, 144534, 6431]; lengths [587, 217, 0]. -/
def input : Box := [(12288,16384),(0,2560),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870255284429843220663647422027880401810447518429184
private noncomputable def shape : Shape := (BankGlue.unpackShape 1607 0x39670529471399916039485983983904888390648848968873910999139062498599528886288839026896992868829471588398165398398539883965888739188391560888856898295471881068880398873981039880398847188106888039887399103988398029541607394592882598597808843925985948088239590188839590136888688188739428828823948839485980739459859288439259859839259859688394782887598285986039742882859824859845985918839728488284883904759828872859828598478828788107396245885885478018887801888478018887801888254884885478689796894886239540298802988401888029188839540132878828788287868813888012788738838828788128884013678878868862878828813888017286886288828786881288839254688688488546013888886018888460188886018888739625885488825885886239588395488488392588548883906724858854818848788254884885410288881028888410288881028688887258854884882518885418818848188627887588588278875885884167503948288398039839805439288392806888439839288539488483985073948843983928873984839873984803988639075488854828848875885883905487887885488816739052488488288588039524808840516888880517888882848839528883907528885284882887588588396705284882885880524884188188284882858807528885284888785882954106739828398394878862839839806392883948839810239788763983986398398239878688039268868839841067588398578886788806398398688106739828398397886788803967888398750294679139488398791997699639199929467818818873986139889042967399139839879399297963918994296781888296791888052946139407888075985987883940880788813993948961390759852992887588288390759828598287881939929461539480883983954888139839861395078887883950788881398398529461039880398813988610398839088139839829461058880881886103988398188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0648448.mids PN4.CrossLeaf.Archive.CrossStrict0648448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0648448.numeric) 143 113) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0648704.mids PN4.CrossLeaf.Archive.CrossStrict0648704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0648704.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0648960.mids PN4.CrossLeaf.Archive.CrossStrict0648960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0648960.numeric) 0 218)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1174 217)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1472
namespace PN4.BankArchive.Chunk1473
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1600704; DFS class starts [649178, 144751, 6431]; lengths [165, 76, 0]. -/
def input : Box := [(12288,16384),(2560,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870255284429843220663647422027881122397383013986304
private noncomputable def shape : Shape := (BankGlue.unpackShape 481 0x3967029541739939688783981739939280883978841783968878398173993968839829541783988179398841798813988029541396027887488488287880428828788288396028880881390267887886718815888758858826886788788392088608808841396075885887880548888396088813960728828588788057888288396078880882954103968839839813902868883984139068883981390688839870529416793989689139699399429391882939169985294168881398842918829398029541639048883986398816390287888398396884163988688163958883982954163988816398839841688816888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0648960.mids PN4.CrossLeaf.Archive.CrossStrict0648960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0648960.numeric) 218 38) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0649216.mids PN4.CrossLeaf.Archive.CrossStrict0649216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0649216.numeric) 0 127))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1391 76)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1473
namespace PN4.BankArchive.Chunk1474
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1601187; DFS class starts [649343, 144827, 6431]; lengths [0, 1, 0]. -/
def input : Box := [(8192,12288),(0,5120),(4096,8192),(-10240,-7680),(-4096,0),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870346629675959684724241249517179244045035915730944
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1467 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1474
namespace PN4.BankArchive.Chunk1475
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1601190; DFS class starts [649343, 144828, 6431]; lengths [84, 71, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(0,4736),(-4736,-2368)]
private def inputKey : Nat := 24764442498080980641174945388587398630493495339221729019592302294509929127936
private noncomputable def shape : Shape := (BankGlue.unpackShape 309 0x645290739148883914678508808857908978089678088588467808598598688739198391467920885989679289946278878588285982868829073918839164588854898645888588739188391456888588456888588529073983941688887399439188398290783941888783941888450297963914598949992979639990297963919892979396198952907939648897939689290793969979398)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0649216.mids PN4.CrossLeaf.Archive.CrossStrict0649216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0649216.numeric) 127 84)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1468 71)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1475
namespace PN4.BankArchive.Chunk1476
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1601502; DFS class starts [649427, 144899, 6431]; lengths [0, 1, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,6144),(-7680,-5120),(-4096,-2048),(-16384,-12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848409073664836942056217870164635066624943867148503500218368
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1539 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1476
namespace PN4.BankArchive.Chunk1477
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1601506; DFS class starts [649427, 144900, 6431]; lengths [0, 1, 0]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(-7680,-6400),(-4096,-2048),(-16384,-14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848212914235606108282341355605183378387933652129069423157248
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1540 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1477
namespace PN4.BankArchive.Chunk1478
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1601508; DFS class starts [649427, 144901, 6431]; lengths [189, 35, 0]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(-6400,-5120),(-4096,-2048),(-16384,-14336),(0,2368),(-2368,-1184)]
private def inputKey : Nat := 26856453262958156801986289994726492759608260912673618139140541541776619495424
private noncomputable def shape : Shape := (BankGlue.unpackShape 447 0x164750218838821884880218838821883880521394688839488314688884168868818821394688839488314688848846188188688251439298839488143958839839488543178688786881786897868831881884316886881689688318818870588588502848828488028488284884502796189978638892796188979649890278618897863888729826198963889502887828802887828864250781398817939887088013988139880758851388813888578138488388781384883880782588588258878588450218879188218879169980287882188786188805885288288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0649216.mids PN4.CrossLeaf.Archive.CrossStrict0649216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0649216.numeric) 211 45) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0649472.mids PN4.CrossLeaf.Archive.CrossStrict0649472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0649472.numeric) 0 144))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1541 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1478
namespace PN4.BankArchive.Chunk1479
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1601956; DFS class starts [649616, 144936, 6431]; lengths [579, 108, 93]. -/
def input : Box := [(8192,10240),(0,1280),(6144,8192),(-6400,-5120),(-4096,-2048),(-16384,-14336),(0,2368),(-1184,0)]
private def inputKey : Nat := 28948432108232617754570431121351971313590719432953347273593980622811426742272
private noncomputable def shape : Shape := (BankGlue.unpackShape 1559 0x642501397462908588082986298846290584188854a8a290588588629588298397462908829868864290588581882908842908588298142973967858a78588639a3950886a87392968839296588839297467808888465088a5886588801739465290882985088865888643929504a8a08a39295088839452908829858839746295885886886429508a08829588429508888174396295a8295883962988462939a39295a6886392950888392958873942965888296883964295aa29588429518882980573146078878a087886088846087838808868846107828878a0788785aa1087868808788160888608883164053828838aa0858a40638886a388088640385882aa08288408382888641052488aaa052881a288a105885288a05885288a41065828886a5880658882588a108688082887316405885a808840858886408588840888641057888a05885a810880884105885788808588108886314052aa288a05885a84053888a0858841a051a38878188a1052888a05885a831405885aa085884085688884105628888a05885a8108588088574136a7088a6a7088a36278aa07828828a6a278088a316784a8867828881678a867828878841a3aa316a245888a62588a2808861aa1245888a2488a74163aa35a7885a788365a78a57808886a578a788316588865888615885881858846a13aa35a28aa6315aa5a2881aa3154a885288815a85288825043971881688839788439718812988398047139881396883968878398471398813968839688783980547318818831688861881887838847318868863188158883818878386885473188188316886881688688783884731886883618818861588818878388450261394788839478881886317488488788741888410888188397992614392983983942988188647136998398136299962888362889628997388318818831897980621397848839788731884088831408888415880881882398387892614397887883947888189673418884519888431588589158858831881883798950264398886438888264188886478388880264398886478888264188886478888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0649472.mids PN4.CrossLeaf.Archive.CrossStrict0649472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0649472.numeric) 144 112) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0649728.mids PN4.CrossLeaf.Archive.CrossStrict0649728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0649728.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0649984.mids PN4.CrossLeaf.Archive.CrossStrict0649984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0649984.numeric) 0 211)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1576 108)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 287 93)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1479
namespace PN4.BankArchive.Chunk1480
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1603515; DFS class starts [650195, 145044, 6524]; lengths [304, 29, 12]. -/
def input : Box := [(8192,10240),(1280,2560),(6144,8192),(-6400,-5120),(-4096,-2048),(-16384,-14336),(0,2368),(-1184,0)]
private def inputKey : Nat := 28948432108232617754570431121351971313590719432953347273594340916279174520832
private noncomputable def shape : Shape := (BankGlue.unpackShape 689 0x642105397468886294188829488397468886429188848853929748846888397294688829641888488053978839788539297883978298051374688864081888488746087888688640158882158881a808288408288837868874886408888137648886408158888488764085888488640588528a288085884085888378688748864088885137462882888462188a2810888628887462878a280886884621a8a2158881a0886281a828837846888742888462818886881374628886886421885a188288452888874652888528886886425a8a285884528a288588378648887468886428884882510394883948808801394888143988805134884788838813788478883885143788786888384881437887868838838488420516398881639888516398881639898051638788938861387883883985163478887848838863888613788784883878813898025188188518863888258851689861888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0649984.mids PN4.CrossLeaf.Archive.CrossStrict0649984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0649984.numeric) 211 45) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0650240.mids PN4.CrossLeaf.Archive.CrossStrict0650240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0650240.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0650496.mids PN4.CrossLeaf.Archive.CrossStrict0650496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0650496.numeric) 0 3)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1684 29)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 380 12)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1480
namespace PN4.BankArchive.Chunk1481
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1604204; DFS class starts [650499, 145073, 6536]; lengths [841, 99, 59]. -/
def input : Box := [(10240,12288),(0,2560),(6144,8192),(-7680,-5120),(-4096,-2048),(-16384,-14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848212914235606108282348001745162302967298171164370959099904
private noncomputable def shape : Shape := (BankGlue.unpackShape 1997 0x173946205718814298829488781429398843988578298781880574884137868979689328828818388748841357888588358858813883885784108828818878410883881882057969979618895798788507964188897964989079699796896205885880578878858805288288285883964205291470396883980639a39863983987398390688847390883906888739839088174293906888293984296039a39839058882963983987429396883982943960588808839688529140786888088047888829174088804688887488043988805471620a388a320a8a0a2883260880886a78a206a86886a0a816a23aaa326a0a8a26a0a8a71362888628883286882868816320a8a2088a32088088208808832608886a08862088a28088741635a28a5a0a8532088a0a832880883625885a852888620a85a088528088288163588588358858836288862885884613aa320a588a20a588a153aa30a2880a8352088a2808852088a2808861352088a2880a288325885a820885a8135288850888352888528885407126886388823883688812638886a3688823688863a83887218818821881688688701288288288012688688286882818874016285885883286882868812882868801688388188406123885388388238835885881528838832882881628886288806128588283881388388618818820541782982978878847188129398398788542988478880547318818831688288168868878388473188188631881883188188783885472880188878847188601888088788420561429788298294398819861429783983983942988188562941888861488298805647136888388132868862888328828873881388388418388388641753988538838837858878588738813883884189856401788388188078188841888641078880388818848820564888641888858805647838888647888856488864888397462051788878188588057813848887813848885781488878138882051888588507816898781880781887818862058880588588205888508808862401529397848839297846888539839298512939881293988051488814398885884051374286888426886a188286887420886088828842608886a0a826886088837828488728488284688817346288868842688658858828688364208851a882884285888462058880a58828508886285882883782868874288826886488851234880788874038888043883884882838088173428884088832860888028688832878828788051437887888388147838688843888514288881478388884205163989816398885188188056134788847888388138886134788847888388198516328848886896138888205885880561888618885688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0650496.mids PN4.CrossLeaf.Archive.CrossStrict0650496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0650496.numeric) 3 253) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0650752.mids PN4.CrossLeaf.Archive.CrossStrict0650752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0650752.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0651008.mids PN4.CrossLeaf.Archive.CrossStrict0651008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0651008.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0651264.mids PN4.CrossLeaf.Archive.CrossStrict0651264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0651264.numeric) 0 76))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1713 99)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 392 59)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1481
namespace PN4.BankArchive.Chunk1482
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1606201; DFS class starts [651340, 145172, 6595]; lengths [649, 49, 9]. -/
def input : Box := [(8192,12288),(0,2560),(6144,8192),(-7680,-5120),(-4096,-2048),(-14336,-12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848409076657992295309907046645784079945748994027360308191232
private noncomputable def shape : Shape := (BankGlue.unpackShape 1413 0x073916547028828802158883688688215888538488878028828847802882887885402878878288088408886452780880781887818828088528088854078828808848839615420716539885398839658886154392908839843988395429888153948883958871546398839846888395488816453929a398539885439888639452988839588076315488885418888351888548886531408a8408884108a08a18831884188853148884188838875463188188388638886438883886541a328aa3188188431881883885431881883884388820471881688878847188168887880746888463888847588653888878840257688618886885768863888688257188618886885768864888688028788288452013978658883978813978648883978801738688364888654888837887868817368854888364588886542888858837887868820178881398807861888157888388520139881488801783888147888388208808815406215788839873885388829826154888398865783888802868828688406288862888088542061888618880638886138888208808842808828839716452078188807854388887848820880885208808828854208808808840888645208807818878828088528088854208808828848861450271453988588394881645293983983984539888639429883987546138838818863888643888488654130a80a8328802888138838841388388388541388388388418882174880468888782968875410886881884688865401888088418885418888025786188885786488882578885688852047818884880475886538888788478688802882884520139786883981398801736885488863548885428888385883788786881367888786883882018880156888818852018880147888818820880881540261548883988654781888882618886548888028828840288288088542018880613888868828088428088288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0651264.mids PN4.CrossLeaf.Archive.CrossStrict0651264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0651264.numeric) 76 180) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0651520.mids PN4.CrossLeaf.Archive.CrossStrict0651520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0651520.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0651776.mids PN4.CrossLeaf.Archive.CrossStrict0651776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0651776.numeric) 0 213)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1812 49)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 451 9)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1482
namespace PN4.BankArchive.Chunk1483
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1607614; DFS class starts [651989, 145221, 6604]; lengths [122, 10, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-7680,-5120),(-2048,0),(-16384,-12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848409073664882614679282748334913380829036017773678843420672
private noncomputable def shape : Shape := (BankGlue.unpackShape 263 0x29503947165885886088088162508808850880488850880886258805885880588288716888162888688439716288088628828816205888058858820880588862088058858820885883971881628886880739416588868818839461520880888528881588588618818847391658886883961528088288528881588588739188396188188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0651776.mids PN4.CrossLeaf.Archive.CrossStrict0651776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0651776.numeric) 213 43) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0652032.mids PN4.CrossLeaf.Archive.CrossStrict0652032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0652032.numeric) 0 79))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1861 10)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1483
namespace PN4.BankArchive.Chunk1484
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1607877; DFS class starts [652111, 145231, 6604]; lengths [68, 79, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(2368,4736),(-2368,0)]
private def inputKey : Nat := 28948400188629917410520137037498404501607766535535260618877593523353649438720
private noncomputable def shape : Shape := (BankGlue.unpackShape 293 0x45290639174509908994650929999560989689745908958840628992869952898391799963917450899588452099608990699850880887429599942956999285883914799892906397154089895489815460899848854089883917999639157499408887885748942898788391995290639417887881883941998639417887887883948802963947818883982963941888398)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0652032.mids PN4.CrossLeaf.Archive.CrossStrict0652032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0652032.numeric) 79 68)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1871 79)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1484
namespace PN4.BankArchive.Chunk1485
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1608170; DFS class starts [652179, 145310, 6604]; lengths [344, 74, 0]. -/
def input : Box := [(8192,12288),(2560,5120),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870346629675972977207023194712424986366106348314624
private noncomputable def shape : Shape := (BankGlue.unpackShape 835 0x7642950718913946888398713988139428688839807398391688873983916888295078391887839188078398783984529039179689839179689802939791882939791885029397982939798029398293986294501397642108880188178588828088420880858808288642103958858808801358857887883881538788387883882108880138881588842108880158881588821880818839764884886284188828488139724608808868864015888188088451888588264015888808840888640153828838288588158880158881884015888588058883972868826886488801397645280882885885428888645210888013888138882808852808828854280882884288839764888628488288139764285882885428888624508885885401388880884088852488408884883967288284887828850139746888462808828883978468881394728862882887883947888039174688846588887848839174688846288887868842950391674088842808887996788839167428882488489962889039617858878818839165788896882950391648898391648898039618893961888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0652032.mids PN4.CrossLeaf.Archive.CrossStrict0652032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0652032.numeric) 147 109) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0652288.mids PN4.CrossLeaf.Archive.CrossStrict0652288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0652288.numeric) 0 235))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1950 74)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1485
namespace PN4.BankArchive.Chunk1486
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1609005; DFS class starts [652523, 145384, 6604]; lengths [442, 139, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870346629675972977004199098675908282115638987616256
private noncomputable def shape : Shape := (BankGlue.unpackShape 1161 0x391746290573919839140286898088428068882887398391458884588857398390188878390880529796399929793961999529397968929397986290574884391888783948857848878805297964989293982953988640295173940625885788788258858828688062882882883906425298029885042878828828807488148828878825885488488425885604888868828588624884588842888397240688808804658858868846888062458884510888102888858824588845188858862848828488173964052888805888405888088639045280786888288528884288839045288858848839764052888828854088886024588854188848828488054288882882950173948839688392788786881397883981073968863983987868839067888829054397106888286881602888088628828839718816886883947168868861088088188786885439078188839788397488688402956391407599288788078880472892887884288839149896391450888788504888839188295639018883986139839839802956394188839863941888829563988639887629405173983928488397887398391288851783988397880578391887839857883984295039179689839188039188398295039839803988629045139270488806888704688868806488488688392878688139672808802858887588058883967882885139478286887883928839174886488868845139028688839813906888398513908883918829045139620880788893968939165888853916888396884513968839813988539688398)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0652288.mids PN4.CrossLeaf.Archive.CrossStrict0652288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0652288.numeric) 235 21) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0652544.mids PN4.CrossLeaf.Archive.CrossStrict0652544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0652544.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0652800.mids PN4.CrossLeaf.Archive.CrossStrict0652800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0652800.numeric) 0 165)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 2024 24) (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 0 115))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1486
namespace PN4.BankArchive.Chunk1487
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1610167; DFS class starts [652965, 145523, 6604]; lengths [440, 215, 0]. -/
def input : Box := [(8192,16384),(0,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-12288,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020518715027658484961310464890975984782768112366595891200
private noncomputable def shape : Shape := (BankGlue.unpackShape 1309 0x0396715294073986539883958873986518883980739839651888588739839518882940788788078878852904783918878391884781398878391882940788788078878815402965739148848813948288394828873983918853971881488839788296517394884398390887394883948088718813983985173983983978839188290673951048848848088188539102488488248848824088088048883918839571088810880887886739510880888513904828828839028828813983983951780887808818842906578398853988657818885882906758853988539886578398853988529406139758854888397883915888163978548883957888396788803961752888528887881788813967588528885788839678884029639588829639882906397888639188817529046793989796398946793989796398929408808854290639518883986539188398398029639517888839829639518883984290882906886887504293982939842939829398429088082985402963988296398829039618883961888429088290883917650429785168888297839518884297818829783984029788298029788298540297968929688029796892979840298298290886502946157398480887885739839878815784888539881573968863908839867839839839678508885788829416078885886398810678839868839688042965788858829657888588429688291688398504296158839882961398398398429618882961888402982980296882986750294781883978188294188398402982980293982980529413965888396881396785885883968842916888293968852941398813983984291882918875042939829398429829840298802982985029461888391882948188042982984298298)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0652800.mids PN4.CrossLeaf.Archive.CrossStrict0652800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0652800.numeric) 165 91) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0653056.mids PN4.CrossLeaf.Archive.CrossStrict0653056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0653056.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0653312.mids PN4.CrossLeaf.Archive.CrossStrict0653312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0653312.numeric) 0 93)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 115 215)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1487
namespace PN4.BankArchive.Chunk1488
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1611476; DFS class starts [653405, 145738, 6604]; lengths [284, 140, 0]. -/
def input : Box := [(8192,16384),(0,5120),(4096,8192),(-10240,-5120),(-4096,0),(-12288,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020518715119003731091066805442652632809927841617685798912
private noncomputable def shape : Shape := (BankGlue.unpackShape 847 0x0391765429078396188878395188829078878840297882978802982985429079689793982908842908829865429067395148848883951402882880884288818839751888514884888673951488488839514088842888188395718814888788290739688639451888839873946888639418883984029678539887882967839839802967888296788854029639578889296395188839802963988296398840298296882908867452907839188783918829088529087882908854290391675885428888788678883916758854888788678882903917868878839167888688429063978886398829068839875402982980298298408808854290396188839688290398398429088298391764529078391887839829088295078880884502939829398290885029829829864502939671881508885088817887882917398688396880296398398293985290397488648883978829068839845029639188829618880298298502963988298029829867429503978839808829508808829540391678886881398803916888398403968839803988754290882908840882985294039839808840298298298)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0653312.mids PN4.CrossLeaf.Archive.CrossStrict0653312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0653312.numeric) 93 163) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0653568.mids PN4.CrossLeaf.Archive.CrossStrict0653568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0653568.numeric) 0 121))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 330 140)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1488
namespace PN4.BankArchive.Chunk1489
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1612324; DFS class starts [653689, 145878, 6604]; lengths [0, 1, 0]. -/
def input : Box := [(8192,16384),(0,5120),(0,4096),(-10240,-5120),(-8192,0),(-16384,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357077235310210045845973016099596183032479519401463275520
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 470 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1489
namespace PN4.BankArchive.Chunk1490
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1612332; DFS class starts [653689, 145879, 6604]; lengths [0, 1, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-10240,-7680),(-8192,-4096),(-16384,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577355918042225844206329098057244081679518452101133918208
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 471 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1490
namespace PN4.BankArchive.Chunk1491
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1612334; DFS class starts [653689, 145880, 6604]; lengths [0, 1, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,6144),(-7680,-5120),(-8192,-4096),(-16384,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577355918042225844219621580836713396846690001626651975680
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 472 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1491
namespace PN4.BankArchive.Chunk1492
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1612338; DFS class starts [653689, 145881, 6604]; lengths [422, 128, 21]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(-7680,-5120),(-8192,-6144),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488765720144183162445170084588178610173129728745472
private noncomputable def shape : Shape := (BankGlue.unpackShape 1141 0x761439259048761888688478876139888188059478876188868859478876188868839259017643929839295084880884398395298864398392978848398764398392908588394829864839298483987164293958829395a0aa4295882953908839864293982939058858842982939588146293988629397088829539884688629398293980596741038853883883088088103528828852882883a5a28830588512888188058854828848841388388130588578880588588308588085887413088838813058856a880588568883085880858841881308858838859764135a8548a853883881a35a2188a5208aa208848a4153888588153aa3a6a835628886885628888461388588188613a5a7a8357288885728887881538838835885883942590148881788805914868885914878882159039764888688762948398483986298859039788739880159673480884808588384887384883885936886788815976438831528888258858848358858864838288483885976384883886388813945960288288288605921739887398874388318818848388259714839848818859741881568983884818805923997885927897883942596880659886598821659087880885968806591388859865917888598614397205985980598598208883972059168868859148678884868805964817898481885946886173888818820598598590883942059878875988275901881880887059168885916888590881394765988876205985980598598029859962989394278882759887608888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0653568.mids PN4.CrossLeaf.Archive.CrossStrict0653568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0653568.numeric) 121 135) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0653824.mids PN4.CrossLeaf.Archive.CrossStrict0653824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0653824.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0654080.mids PN4.CrossLeaf.Archive.CrossStrict0654080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0654080.numeric) 0 31)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 473 128)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 460 21)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1492
namespace PN4.BankArchive.Chunk1493
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1613479; DFS class starts [654111, 146009, 6625]; lengths [355, 97, 13]. -/
def input : Box := [(10240,12288),(0,2560),(6144,8192),(-7680,-5120),(-8192,-6144),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488765720144183162445170084588178610173129862965248
private noncomputable def shape : Shape := (BankGlue.unpackShape 929 0x7164390259748168884818859478876138881886188825974818885974861888486882390597164293982903958839842939829039839862940880398848290881462988629039882908846882968859710629488488296880296888104888839059746135a0880588588352888058881358858853888613a0a5a2880523a8a328828823588835a8588135a08850a2880885028388283880388846130888388138886130a28a07a875888023883882838813508880880588288597641308880388801325885a82858823883881328882884138881035888388028884601888188601328882881881038880884390259688596882598596883902596714829881887895967418815388858848189925967188885967481088848878863942059188598059148788859178882015976294882982985978815978859805917642882038883588088483288288468862808828876483884886885917604888488688768883942059880598598201596885985980596178888596188816439027887598828759882039759148688859839759883907594688613888188598759486088859843902882883902759897598827887598864392088078883920759888075914888875988394280882088075989789)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0654080.mids PN4.CrossLeaf.Archive.CrossStrict0654080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0654080.numeric) 31 225) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0654336.mids PN4.CrossLeaf.Archive.CrossStrict0654336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0654336.numeric) 0 130))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 601 97)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 481 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1493
namespace PN4.BankArchive.Chunk1494
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1614413; DFS class starts [654466, 146106, 6638]; lengths [0, 1, 0]. -/
def input : Box := [(8192,10240),(0,1280),(6144,8192),(-7680,-6400),(-6144,-4096),(-16384,-14336),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009358187495259453906366464677792091375670183789332602032250880
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 698 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1494
namespace PN4.BankArchive.Chunk1495
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1614415; DFS class starts [654466, 146107, 6638]; lengths [266, 168, 98]. -/
def input : Box := [(8192,10240),(0,1280),(6144,7168),(-6400,-5120),(-6144,-4096),(-16384,-14336),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009358187495259453906366471324033481110327767375107364791279616
private noncomputable def shape : Shape := (BankGlue.unpackShape 1063 0x054176392945901649a867888a5901a396a788a39290459859618884596a859a63929459708885970188a08839294590885908873962959401881788801397888a2904598598459859188396295947088808788295948088176392959041aa1a39aa392905964188188488594aa63929590741881884887a488392905967888597648888397629059143968839688488591a4aa29059648885946a8688629590714888871a88290598597884167392945061a8188a061888a5aa3929457088870888570188a0880788a7392950486188846a8a048848a392945885088689673929405188851a8188051396888168885aa39294708880588758883972904858854868848829458808816739295aa39290547a87188847a87885aa739295064a88a064888a3929506488867a88608883967290541a81398841a81885aa29057488848857488874888729506488846a8688068864888295087880885417296a39459aa2964597a39839a3947590888759a5997296394590aa59a3945910888591a829639459788597a83947887598817296a3959a2963959a395974aa48829763959a39594a1a8639597a088395974888417629a29395a4aa6294739a3908839a2939457088885a788762939405aa5aaa29394508808851a8618886293947088870aa0882939478858816729a2939a72939a293957a68867a88672939a293975a0aa50880887293954aa46a86a8293957488867888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0654336.mids PN4.CrossLeaf.Archive.CrossStrict0654336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0654336.numeric) 130 126) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0654592.mids PN4.CrossLeaf.Archive.CrossStrict0654592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0654592.numeric) 0 140))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 699 168)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 494 98)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1495
namespace PN4.BankArchive.Chunk1496
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1615478; DFS class starts [654732, 146275, 6736]; lengths [418, 106, 254]. -/
def input : Box := [(8192,10240),(0,1280),(7168,8192),(-6400,-5120),(-6144,-4096),(-16384,-14336),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009358187495259453906366471324033482348286696126419118271258624
private noncomputable def shape : Shape := (BankGlue.unpackShape 1555 0x045671034592aa59a45920688aa59aa304591388859138a8459aa0459126880882885912aa238808a459aa10345972888597a8459728885972aa2884359a59a3aa304598591884597288859a04597885971288884597288859a7103465988659a59846592885986592a8598346a598a4659a598a3046886598846591a859821a8a0459688596128888459621888859a103459859845985968834659a859a47598859a304884598596288804859845985976a886173045a2aaaa0452aa2aaaa3045728887288857a87a8a40572888728885aa057a2887a8a730451388818851a81388845aaa04512688088288218818851a2388a12aa28845a2aaa304588518884571a88718885a1a8405788857288872888057128888718885a7a2881730546886a864888a0456288868856a86a85aa30458865888456a885aa40588568880568885aa370548885461888a648a804884588561889870456888561288886884561a886885a6a84085880588567a9968956173059aa059aa305947a8738a8a05974aa488a3705941a3881a8a059214888488592aa705941a2aa2aaa059742188a2188828859a17306459a5938845988a06594aa59488a305964888596a7a80596748888596a7a837046598865988241a5981a8a05968825961888596a870596412888288488259aa059674888859276a886a86173aa3054a7a847a87a8a054a7a847a87a8a370541a838a41a838188a054188288418828825a1a85aa7054aa41a288aa05471a88728884728882885a2aa3170564aa48864888a05648886885a6a87056488885a6a8065888562188a86288871056a28864aa8a05641a8188488648885a6a48810564888648885a6a80564888648885627a8a28862488a84571a6a34259aaa4259aaa16a473aa36a8598a632459aaa42759a598aa342759887a827a598a427598876a882759a599a76a1a35a46a8a456a28a62aa8a61a345a7a288a457a28872aa288a1457a3a83a7a85aa35476a88a468862888457288878857a28876a8857a1a63aa32597a689a2759a59689a6a71a3aa13aa3526a789a2648886a8527a689a267a886a8)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0654592.mids PN4.CrossLeaf.Archive.CrossStrict0654592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0654592.numeric) 140 116) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0654848.mids PN4.CrossLeaf.Archive.CrossStrict0654848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0654848.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0655104.mids PN4.CrossLeaf.Archive.CrossStrict0655104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0655104.numeric) 0 46)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 867 106)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 592 254)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1496
namespace PN4.BankArchive.Chunk1497
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1617033; DFS class starts [655150, 146381, 6990]; lengths [228, 174, 19]. -/
def input : Box := [(8192,10240),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(0,1184),(1184,2368)]
private def inputKey : Nat := 33132389798294470310771636386079384920453782452350029384002107736908430860288
private noncomputable def shape : Shape := (BankGlue.unpackShape 841 0x39274501639729993972989396298812967439859997498929673989398016397294888398639298398162974398398872948886297398829788501639297598839298396297888129673959839939829639839801639297088839298639298398162939708992939862939829399405189198591688850168881699801689819974056170359848845983599598483883087488974808891730994888308874888613470989799478970889348708897480989134808948834887995617435995983aa4839873248848942892984939917438836a988734894999617435885885a3aa483887438288328588285884838817458853988488734884888056130759887592899705985928808830788759298970598592880881308759997085999308870888613074889754984889705885289993087289970588288831087588908817088970899516732599a259aa39288732992999637259859a2897259859a83729997288861735a2aa5a2aa32985983725885a8298725885a828817352888568983883758887588845061898671899806199961888056188969956188198617898188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0655104.mids PN4.CrossLeaf.Archive.CrossStrict0655104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0655104.numeric) 46 210) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0655360.mids PN4.CrossLeaf.Archive.CrossStrict0655360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0655360.numeric) 0 18))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 973 174)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 846 19)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1497
namespace PN4.BankArchive.Chunk1498
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1617874; DFS class starts [655378, 146555, 7009]; lengths [237, 231, 20]. -/
def input : Box := [(8192,10240),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(1184,2368),(0,2368)]
private def inputKey : Nat := 33132357878204693185469651186641417148822717693322959577380675995201947328512
private noncomputable def shape : Shape := (BankGlue.unpackShape 975 0x739260451739629088839629883972960888298173965088883993976298985173929608883929839729608882981739629588939629883972960899854172939648892939972939488293991729396488829398729396599929398417392965889293987392969939298172939658882939873929658893929804517883983978951788398397995417899718918947198979806457130864888068864889308648990864889130880893089088317086588860888708887160858880869916488964899531708648890867889708628890887106896488908625985998108678990862889317086588908870868887160858880865889160999608895473899379978943788789386896547163409aa408aa34909993642882089994628886259908891643893799799389364829894867899713624aaa2488098624aaa28936240890880aa2896245995980a92891362748897a98629993629996287999471653a48a3489499538993654898965482998916549398893658996499971653aa349885398935629a962899562498a962889163528885883883659896598954716999189716389838918947699976998392760541881884918854918841881880498598640980999764051983985188189053189199388519918840958905995984608886095989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0655360.mids PN4.CrossLeaf.Archive.CrossStrict0655360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0655360.numeric) 18 237)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 1147 231)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 865 20)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1498
namespace PN4.BankArchive.Chunk1499
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1618850; DFS class starts [655615, 146786, 7029]; lengths [0, 1, 0]. -/
def input : Box := [(8192,10240),(1280,2560),(6144,8192),(-7680,-6400),(-6144,-4096),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488811392767241394475466998332827671007951430115328
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 1378 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1499
namespace PN4.BankArchive.Chunk1500
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1618853; DFS class starts [655615, 146787, 7029]; lengths [723, 137, 65]. -/
def input : Box := [(8192,10240),(1280,2560),(6144,8192),(-6400,-5120),(-6144,-4096),(-16384,-14336),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009358187495259453906366471324033482348267807020781107438182400
private noncomputable def shape : Shape := (BankGlue.unpackShape 1849 0x21054397629159488598291088862915988298397629105985980882910888629159882984396729104884880882914888729108882983967291058858808829108887291088829845729396145985984881488829396488876293914088588488392914888296394883985297396159488598159883961598883929761548848858815888617588888054397688839729688843967888396788854739296882939839297688847392968839839297688801453670148881259848598288018821881488870812888081887604159881592885984215988159882159a8159a5980481884288215988165988860459859842859821885980488482883670148881458852888288081482888708158880886704158881528888451288812888152aa28828588408588015888218858870485884588512888840880858853670128881259859a2880159882188159887081284888082886701592488488285982159a5981a5948805912888215978885917a88701596888215968881596a8598059821881598836701385888125885a828801881285888708158880818867015248848848828588215aa5885a1a8012588588288215888157a8858870518885218816a88286880188218858845367088878876018812888081886108888367888671082888108887088853670888788670188128598810888708188836718887886710828881288870888145763214598a4881a408808a241590885981a5984159a59088a32148598814088a488241598815988416598868816a598659886321485988417598881a824159881598847598817a59875988321884817888248188478871598887631245885a85a4088a248854884882415088858815aa588451a8108885a1a088351248848a28814828884528188288521881a82818863214888458815a8824718881588845788851a871888352848848845882588588537621a488a21459808881a0886215978881a5982159881059878887621a59488a21594885981a596a8621597a85981a759a8217598881759a875988637215a4885881a5a4882157888815a7a8588721a54884885aa2157a87488858851a7488817a88372154888851a816888218851888725148881688851a6488816a88251888517a8818845736281488818862148881485988281488836288862814888288367128888788762188148588828158886281888537628138882886288876218815948882815988628178882883671288887887621588815488882815888628188288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0655360.mids PN4.CrossLeaf.Archive.CrossStrict0655360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0655360.numeric) 255 1) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0655616.mids PN4.CrossLeaf.Archive.CrossStrict0655616.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0655616.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0655872.mids PN4.CrossLeaf.Archive.CrossStrict0655872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0655872.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0656128.mids PN4.CrossLeaf.Archive.CrossStrict0656128.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0656128.numeric) 0 210))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 1379 137)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 885 65)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1500
namespace PN4.BankArchive.Chunk1501
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1620702; DFS class starts [656338, 146924, 7094]; lengths [116, 25, 0]. -/
def input : Box := [(8192,10240),(1280,2560),(6144,8192),(-6400,-5120),(-6144,-4096),(-16384,-14336),(1184,2368),(0,1184)]
private def inputKey : Nat := 31040410953507086139243026945761801626082976860834274749223406666075489722368
private noncomputable def shape : Shape := (BankGlue.unpackShape 281 0x20165439788397884397883978845895886548848858816457398873988539788397885488498465888568868806415378870888378870888538838815378870868883788708885388388451889513888188465173628884828838488387881735886488938838788517998139986513728689872689610888928838788137588875628998689387885198199)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0656128.mids PN4.CrossLeaf.Archive.CrossStrict0656128.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0656128.numeric) 210 46) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0656384.mids PN4.CrossLeaf.Archive.CrossStrict0656384.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0656384.numeric) 0 70))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 1516 25)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1501
namespace PN4.BankArchive.Chunk1502
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1620983; DFS class starts [656454, 146949, 7094]; lengths [135, 25, 0]. -/
def input : Box := [(8192,10240),(1280,2560),(6144,8192),(-6400,-5120),(-6144,-4096),(-16384,-14336),(0,2368),(1184,2368)]
private def inputKey : Nat := 33132389798781539659738713374557255798490758303236967218488359789663623340032
private noncomputable def shape : Shape := (BankGlue.unpackShape 319 0x6271540396882939803968829398403986880396882968854088088408808814508808850880885488488704153688674888863874888388538838815360888670889836886708888538838841563288288388637887488838853883881563288287883886328872888388538838840518818815988051891881588827146588906589968945880884198198704658896518889465188896518918894699088)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0656384.mids PN4.CrossLeaf.Archive.CrossStrict0656384.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0656384.numeric) 70 135)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 1541 25)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1502
namespace PN4.BankArchive.Chunk1503
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1621305; DFS class starts [656589, 146974, 7094]; lengths [562, 126, 211]. -/
def input : Box := [(10240,12288),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009358187495259453906366471323932070300249548308367903568193536
private noncomputable def shape : Shape := (BankGlue.unpackShape 1797 0x392045712960a394aa043959aa3945985982960394598a4398395980394859848398129063947a8a4398397886394883982960439839848803988716290a394588a2905a4398a39485882960394588a4398395880394858839488129604397a839a39488043985398839829604788398488039885297160a59a03959a39594886039a395983905948859816059a3959803959789398603959839839088172960a395a4880395aa39548882960397a58839758880395788839829760395aa3958839054888588603975888398390884572910396488839806398882901398688188710296394883982968802963988298012963988296882918857290163959839839688168882901688688807129639839829639839829168868871296882982918805471a6a2043aaa43a1a83aa40aaa16a3a40a28aa62047a388a4738887a840aaa2043883a7a84873888403aa3880a7a87a16a20a3a7a8a620a3a7a8a2307a87488807a87883a0aa4761a0a245a3885a3aa5a43aaa15a3a0a4288a053aa3248aa4288a2543883a848388543aaa43883a8613a0a42aaa04275a83885a7a823aaa2438857a8388435885885a388135a40a80a288405a8528880a5a8054283882388a4288328828824858854388388488671a3aa10a25a3aaa03aa235a7885a835a7a85a7a8715a0a23aaa35a20a4880a4a80a5a286a8150a23a789a03aa238836a883520a80aa208806a8805a28688258857a8854701263aa34aa48598a26348a48598438838863aa431886883a6a81236488868836a488648848826388863488488388012364884886488836a48a6a48826488488643883a78848388213888136488868863888701263aa34a59845988a2634aa59834884886a34aa4aa126388388634a80a834888268863488088388012637a87883788863aa37a87488826388388637a87a837488881268863883882868847016325a488a245885a85a48a352488a284885248848a48288625348848838853a48a348848825488854388388488163285488828588328588528886238835885882853888061324885a48824884858824884388538881324885488848588248854888163288288328886283882887016253aa34884885a3a4a852348883aa2388348886235488858853aa34884882358885348848838816238835488858825885388862853888285880162358858835a7885a8528378882838862388537a883882388538881628388283886288288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0656384.mids PN4.CrossLeaf.Archive.CrossStrict0656384.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0656384.numeric) 205 51) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0656640.mids PN4.CrossLeaf.Archive.CrossStrict0656640.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0656640.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0656896.mids PN4.CrossLeaf.Archive.CrossStrict0656896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0656896.numeric) 0 255)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00071.records PN4.Certificate.Domain.DomainBlock00071.all_ok 1566 126)
private noncomputable def capPart : Key.Checked := (Key.append (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 950 74) (Key.cap PN4.Local.CapBoxData.block7 PN4.Local.CapBoxData.ok7 0 137))
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1503
