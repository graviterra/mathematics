import TetraStereo.Combinatorics.GeoActualData
import TetraStereo.Combinatorics.GeoTenSearch
import TetraStereo.Combinatorics.GeoFaceLift

/-! Every raw lift row supplies the required side bit and has an
orientation represented in the decision trees. -/
namespace Zakharov.Actual
open Face

def registry : Ten.Book :=
  (.pair 5574051 (.pair 4255527 (.pair 3265175 (.pair 2568555 (.pair 1693055 (.pair 1318675 (.pair 773055 (.pair 758055 (.tip 604955)
  (.pair 771775 (.tip 617355)
  (.tip 154355)))
  (.pair 1006175 (.tip 614355)
  (.pair 1318055 (.tip 232435)
  (.tip 619915))))
  (.pair 1459275 (.pair 1380555 (.tip 232415)
  (.pair 1458055 (.tip 619815)
  (.tip 616715)))
  (.pair 1631175 (.pair 1468275 (.tip 154215)
  (.tip 109215))
  (.pair 1640175 (.tip 232395)
  (.tip 187395)))))
  (.pair 1718275 (.pair 1708055 (.pair 1702675 (.tip 619795)
  (.pair 1706175 (.tip 187295)
  (.tip 231795)))
  (.pair 1709275 (.pair 1708555 (.tip 616795)
  (.tip 604295))
  (.pair 1718175 (.tip 154295)
  (.tip 171795))))
  (.pair 2255555 (.pair 1765175 (.tip 109295)
  (.pair 1905775 (.tip 187195)
  (.tip 108995)))
  (.pair 2565555 (.pair 2318651 (.tip 619951)
  (.tip 2107351))
  (.pair 2568055 (.tip 622431)
  (.tip 619931))))))
  (.pair 2943055 (.pair 2709275 (.pair 2631151 (.pair 2568675 (.tip 607431)
  (.pair 2630555 (.tip 232431)
  (.tip 619831)))
  (.pair 2708651 (.pair 2708055 (.tip 2107331)
  (.tip 616731))
  (.pair 2709151 (.tip 2104231)
  (.tip 2091731))))
  (.pair 2881175 (.pair 2718275 (.tip 154231)
  (.pair 2878055 (.tip 109231)
  (.tip 622411)))
  (.pair 2937051 (.pair 2936935 (.tip 232411)
  (.tip 952811))
  (.pair 2940555 (.tip 2140311)
  (.tip 622311)))))
  (.pair 3006151 (.pair 2956055 (.pair 2943651 (.tip 619811)
  (.pair 2955555 (.tip 2107311)
  (.tip 619311)))
  (.pair 2959275 (.pair 2956175 (.tip 606811)
  (.tip 231811))
  (.pair 2968275 (.tip 154311)
  (.tip 109311))))
  (.pair 3246331 (.pair 3013835 (.tip 2107211)
  (.pair 3202675 (.tip 1024711)
  (.tip 187391)))
  (.pair 3255555 (.pair 3253055 (.tip 2592791)
  (.tip 622291))
  (.pair 3256151 (.tip 619791)
  (.tip 2107291)))))))
  (.pair 3646775 (.pair 3568651 (.pair 3393651 (.pair 3323951 (.pair 3315555 (.tip 187291)
  (.pair 3323835 (.tip 622191)
  (.tip 1027191)))
  (.pair 3386551 (.pair 3327675 (.tip 2214691)
  (.tip 187191))
  (.pair 3393055 (.tip 2152091)
  (.tip 619091))))
  (.pair 3402175 (.pair 3396775 (.tip 2106591)
  (.pair 3401931 (.tip 154091)
  (.tip 2511591)))
  (.pair 3405775 (.pair 3405175 (.tip 199091)
  (.tip 184091))
  (.pair 3562075 (.tip 109091)
  (.tip 265271)))))
  (.pair 3631151 (.pair 3623955 (.pair 3577675 (.tip 2107271)
  (.pair 3623355 (.tip 187271)
  (.tip 727671)))
  (.pair 3624551 (.pair 3624455 (.tip 652671)
  (.tip 640171))
  (.pair 3624575 (.tip 2140171)
  (.tip 265171))))
  (.pair 3640051 (.pair 3639455 (.tip 2107171)
  (.pair 3639575 (.tip 637171)
  (.tip 262171)))
  (.pair 3640075 (.pair 3640055 (.tip 2124671)
  (.tip 562171))
  (.pair 3640175 (.tip 249671)
  (.tip 187171))))))
  (.pair 3702551 (.pair 3701335 (.pair 3655675 (.pair 3652675 (.tip 154171)
  (.pair 3655175 (.tip 186671)
  (.tip 184171)))
  (.pair 3687055 (.pair 3655775 (.tip 171671)
  (.tip 109171))
  (.pair 3696551 (.tip 577571)
  (.tip 2154571))))
  (.pair 3701955 (.pair 3701455 (.tip 1024571)
  (.pair 3701575 (.tip 649571)
  (.tip 274571)))
  (.pair 3702055 (.pair 3702051 (.tip 637071)
  (.tip 2137071))
  (.pair 3702075 (.tip 574571)
  (.tip 262071)))))
  (.pair 3764555 (.pair 3702675 (.pair 3702555 (.tip 2124571)
  (.pair 3702651 (.tip 562071)
  (.tip 2062071)))
  (.pair 3763955 (.pair 3762855 (.tip 187071)
  (.tip 736971))
  (.pair 3764075 (.tip 649471)
  (.tip 274471))))
  (.pair 3843275 (.pair 3765155 (.tip 574471)
  (.pair 3842175 (.tip 499471)
  (.tip 196371)))
  (.pair 4209275 (.pair 4193527 (.tip 108871)
  (.tip 4044827))
  (.pair 4218275 (.tip 154327)
  (.tip 109327))))))))
  (.pair 5202531 (.pair 4896775 (.pair 4874435 (.pair 4655627 (.pair 4506027 (.pair 4499435 (.tip 4057227)
  (.pair 4503055 (.tip 952807)
  (.tip 622307)))
  (.pair 4638935 (.pair 4568027 (.tip 4044807)
  (.tip 4057207))
  (.pair 4654675 (.tip 962107)
  (.tip 196607))))
  (.pair 4811935 (.pair 4655775 (.tip 3921607)
  (.pair 4765175 (.tip 109107)
  (.tip 187387)))
  (.pair 4818527 (.pair 4815555 (.tip 952787)
  (.tip 622287))
  (.pair 4827675 (.tip 4044787)
  (.tip 187287)))))
  (.pair 4889435 (.pair 4878055 (.pair 4874555 (.tip 952687)
  (.pair 4878027 (.tip 577687)
  (.tip 4059687)))
  (.pair 4886935 (.pair 4880527 (.tip 622187)
  (.tip 4057187))
  (.pair 4887051 (.tip 952187)
  (.tip 2139687))))
  (.pair 4890151 (.pair 4890055 (.tip 949687)
  (.pair 4890060 (.tip 562187)
  (.tip 952812)))
  (.pair 4893055 (.pair 4890175 (.tip 2062187)
  (.tip 187187))
  (.pair 4893555 (.tip 619187)
  (.tip 606687))))))
  (.pair 5155775 (.pair 4952651 (.pair 4905775 (.pair 4905175 (.tip 154187)
  (.pair 4905675 (.tip 184187)
  (.tip 171687)))
  (.pair 4951935 (.pair 4949051 (.tip 109187)
  (.tip 2152087))
  (.pair 4952055 (.tip 949587)
  (.tip 574587))))
  (.pair 5140175 (.pair 4952655 (.tip 2062087)
  (.pair 5131027 (.tip 499587)
  (.tip 4044767)))
  (.pair 5155175 (.pair 5152675 (.tip 187267)
  (.tip 186767))
  (.pair 5155675 (.tip 184267)
  (.tip 171767)))))
  (.pair 5199431 (.pair 5187055 (.pair 5183951 (.tip 109267)
  (.pair 5183955 (.tip 2217667)
  (.tip 655167)))
  (.pair 5195855 (.pair 5190527 (.tip 577667)
  (.tip 4059667))
  (.pair 5196331 (.tip 729667)
  (.tip 2592167))))
  (.pair 5199551 (.pair 5199451 (.tip 2514667)
  (.pair 5199455 (.tip 2202167)
  (.tip 639667)))
  (.pair 5201935 (.pair 5199575 (.tip 2139667)
  (.tip 264667))
  (.pair 5202055 (.tip 949667)
  (.tip 574667)))))))
  (.pair 5342055 (.pair 5264555 (.pair 5261455 (.pair 5202675 (.pair 5202555 (.tip 2437167)
  (.pair 5202651 (.tip 562167)
  (.tip 2062167)))
  (.pair 5261335 (.pair 5259051 (.tip 187167)
  (.tip 2154567))
  (.pair 5261451 (.tip 1027067)
  (.tip 2214567))))
  (.pair 5262051 (.pair 5261551 (.tip 652067)
  (.pair 5261575 (.tip 2152067)
  (.tip 277067)))
  (.pair 5263935 (.pair 5262055 (.tip 2139567)
  (.tip 577067))
  (.pair 5264435 (.tip 962067)
  (.tip 949567)))))
  (.pair 5327655 (.pair 5265155 (.pair 5265055 (.tip 574567)
  (.pair 5265151 (.tip 562067)
  (.tip 2062067)))
  (.pair 5323455 (.pair 5265175 (.tip 499567)
  (.tip 187067))
  (.pair 5327055 (.tip 664467)
  (.tip 574467))))
  (.pair 5340155 (.pair 5339075 (.tip 499467)
  (.pair 5339675 (.tip 273967)
  (.tip 198967)))
  (.pair 5341935 (.pair 5341555 (.tip 498967)
  (.tip 583967))
  (.pair 5342031 (.tip 946467)
  (.tip 2446467))))))
  (.pair 5508951 (.pair 5343155 (.pair 5342651 (.pair 5342175 (.tip 571467)
  (.pair 5342555 (.tip 196467)
  (.tip 558967)))
  (.pair 5342675 (.pair 5342655 (.tip 2058967)
  (.tip 496467))
  (.pair 5343151 (.tip 183967)
  (.tip 2046467))))
  (.pair 5496455 (.pair 5343275 (.tip 483967)
  (.pair 5493355 (.tip 108967)
  (.tip 732647)))
  (.pair 5505855 (.pair 5499555 (.tip 655147)
  (.tip 577647))
  (.pair 5506027 (.tip 732147)
  (.tip 4044647)))))
  (.pair 5515055 (.pair 5512055 (.pair 5511431 (.tip 2217147)
  (.pair 5511951 (.tip 2527147)
  (.tip 2202147)))
  (.pair 5514531 (.pair 5512075 (.tip 577147)
  (.tip 264647))
  (.pair 5514555 (.tip 2449647)
  (.tip 574647))))
  (.pair 5571551 (.pair 5515175 (.tip 562147)
  (.pair 5571455 (.tip 187147)
  (.tip 654547)))
  (.pair 5573951 (.pair 5571575 (.tip 2154547)
  (.tip 279547))
  (.pair 5573955 (.tip 2214547)
  (.tip 652047)))))))))
  (.pair 7196555 (.pair 6515155 (.pair 5592055 (.pair 5584275 (.pair 5576435 (.pair 5574551 (.pair 5574075 (.tip 2152047)
  (.pair 5574455 (.tip 277047)
  (.tip 639547)))
  (.pair 5574555 (.tip 2139547)
  (.pair 5574575 (.tip 577047)
  (.tip 264547))))
  (.pair 5577555 (.pair 5577031 (.tip 962047)
  (.pair 5577055 (.tip 2449547)
  (.tip 574547)))
  (.pair 5577655 (.pair 5577651 (.tip 562047)
  (.tip 2062047))
  (.pair 5577675 (.tip 499547)
  (.tip 187047)))))
  (.pair 5589675 (.pair 5589431 (.pair 5586951 (.tip 154047)
  (.pair 5587175 (.tip 2201547)
  (.tip 201547)))
  (.pair 5589551 (.pair 5589451 (.tip 2511547)
  (.tip 2199047))
  (.pair 5589575 (.tip 2136547)
  (.tip 261547))))
  (.pair 5590075 (.pair 5590031 (.tip 199047)
  (.pair 5590051 (.tip 2436547)
  (.tip 2124047)))
  (.pair 5590175 (.pair 5590151 (.tip 249047)
  (.tip 2061547))
  (.pair 5591935 (.tip 186547)
  (.tip 946547))))))
  (.pair 5633455 (.pair 5592675 (.pair 5592531 (.pair 5592175 (.tip 571547)
  (.pair 5592527 (.tip 196547)
  (.tip 3996547)))
  (.pair 5592651 (.pair 5592555 (.tip 2434047)
  (.tip 559047))
  (.pair 5592655 (.tip 2059047)
  (.tip 496547))))
  (.pair 5593175 (.pair 5593151 (.tip 184047)
  (.pair 5593155 (.tip 2046547)
  (.tip 484047)))
  (.pair 5593300 (.pair 5593275 (.tip 171547)
  (.tip 109047))
  (.pair 5632855 (.tip 187172)
  (.tip 741947)))))
  (.pair 5639555 (.pair 5636555 (.pair 5634055 (.tip 666947)
  (.pair 5635955 (.tip 591947)
  (.tip 664447)))
  (.pair 5637055 (.pair 5636575 (.tip 589447)
  (.tip 276947))
  (.pair 5639055 (.tip 576947)
  (.tip 586947))))
  (.pair 5640180 (.pair 5640155 (.tip 574447)
  (.pair 5640175 (.tip 499447)
  (.tip 186947)))
  (.pair 6405775 (.pair 6155775 (.tip 577572)
  (.tip 109203))
  (.pair 6449435 (.tip 109283)
  (.tip 952183)))))))
  (.pair 6890155 (.pair 6827031 (.pair 6762075 (.pair 6593275 (.pair 6589531 (.tip 499583)
  (.pair 6592655 (.tip 2448983)
  (.tip 496483)))
  (.pair 6761335 (.pair 6746335 (.tip 108983)
  (.tip 1030163))
  (.pair 6761935 (.tip 1027163)
  (.tip 952163))))
  (.pair 6823835 (.pair 6765031 (.tip 264663)
  (.pair 6765151 (.tip 2437163)
  (.tip 2062163)))
  (.pair 6824435 (.pair 6823935 (.tip 1027063)
  (.tip 964563))
  (.pair 6824555 (.tip 952063)
  (.tip 577063)))))
  (.pair 6840055 (.pair 6836335 (.pair 6827651 (.tip 2449563)
  (.pair 6827655 (.tip 2062063)
  (.tip 499563)))
  (.pair 6839675 (.pair 6839435 (.tip 1026563)
  (.tip 949063))
  (.pair 6840031 (.tip 199063)
  (.tip 2436563))))
  (.pair 6842655 (.pair 6840151 (.tip 561563)
  (.pair 6840175 (.tip 2061563)
  (.tip 186563)))
  (.pair 6843155 (.pair 6843151 (.tip 496563)
  (.tip 2046563))
  (.pair 6843275 (.tip 484063)
  (.tip 109063))))))
  (.pair 7093275 (.pair 7074531 (.pair 7065231 (.pair 7058335 (.tip 499463)
  (.pair 7058955 (.tip 1042643)
  (.tip 655143)))
  (.pair 7071455 (.pair 7071431 (.tip 2684643)
  (.tip 2529643))
  (.pair 7074455 (.tip 654643)
  (.tip 639643))))
  (.pair 7077655 (.pair 7074555 (.tip 2452143)
  (.pair 7077531 (.tip 577143)
  (.tip 2437143)))
  (.pair 7089675 (.pair 7087175 (.tip 499643)
  (.tip 201643))
  (.pair 7090175 (.tip 199143)
  (.tip 186643)))))
  (.pair 7136955 (.pair 7134075 (.pair 7133955 (.tip 109143)
  (.pair 7134051 (.tip 654543)
  (.tip 2154543)))
  (.pair 7136435 (.pair 7136335 (.tip 279543)
  (.tip 1027043))
  (.pair 7136455 (.tip 964543)
  (.tip 652043))))
  (.pair 7137075 (.pair 7137031 (.tip 639543)
  (.pair 7137055 (.tip 2452043)
  (.tip 577043)))
  (.pair 7140155 (.pair 7140151 (.tip 264543)
  (.tip 2062043))
  (.pair 7195955 (.tip 499543)
  (.tip 666943))))))))
  (.pair 7527655 (.pair 7509055 (.pair 7279655 (.pair 7274055 (.pair 7199055 (.pair 7198435 (.tip 591943)
  (.pair 7198455 (.tip 976943)
  (.tip 664443)))
  (.pair 7199555 (.pair 7199075 (.tip 589443)
  (.tip 276943))
  (.pair 7202655 (.tip 576943)
  (.tip 499443))))
  (.pair 7276575 (.pair 7276455 (.tip 588843)
  (.pair 7276555 (.tip 648843)
  (.tip 586343)))
  (.pair 7277175 (.pair 7277055 (.tip 273843)
  (.tip 573843))
  (.pair 7277655 (.tip 198843)
  (.tip 498843)))))
  (.pair 7448955 (.pair 7280780 (.pair 7280155 (.tip 508843)
  (.pair 7280775 (.tip 496343)
  (.tip 108843)))
  (.pair 7446455 (.pair 7443355 (.tip 499468)
  (.tip 732023))
  (.pair 7448335 (.tip 654523)
  (.tip 1039523))))
  (.pair 7449555 (.pair 7449075 (.tip 652023)
  (.pair 7449455 (.tip 277023)
  (.tip 639523)))
  (.pair 7452651 (.pair 7449575 (.tip 577023)
  (.tip 264523))
  (.pair 7452655 (.tip 2062023)
  (.tip 499523))))))
  (.pair 7524651 (.pair 7524051 (.pair 7511575 (.pair 7509075 (.tip 591923)
  (.pair 7511555 (.tip 279423)
  (.tip 589423)))
  (.pair 7515155 (.pair 7512075 (.tip 276923)
  (.tip 264423))
  (.pair 7523955 (.tip 499423)
  (.tip 651423))))
  (.pair 7524455 (.pair 7524055 (.tip 2151423)
  (.pair 7524075 (.tip 588923)
  (.tip 276423)))
  (.pair 7524555 (.pair 7524551 (.tip 638923)
  (.tip 2138923))
  (.pair 7524575 (.tip 576423)
  (.tip 263923)))))
  (.pair 7527055 (.pair 7526455 (.pair 7524675 (.tip 2076423)
  (.pair 7526335 (.tip 201423)
  (.tip 1023923)))
  (.pair 7526955 (.pair 7526555 (.tip 648923)
  (.tip 586423))
  (.pair 7527031 (.tip 636423)
  (.tip 2448923))))
  (.pair 7527175 (.pair 7527075 (.tip 573923)
  (.pair 7527151 (.tip 261423)
  (.tip 2073923)))
  (.pair 7527575 (.pair 7527555 (.tip 198923)
  (.tip 561423))
  (.pair 7527651 (.tip 248923)
  (.tip 2061423)))))))
  (.pair 8777155 (.pair 8696435 (.pair 7530751 (.pair 7530151 (.pair 7527675 (.tip 498923)
  (.pair 7529531 (.tip 186423)
  (.tip 2446423)))
  (.pair 7530651 (.pair 7530155 (.tip 2058923)
  (.tip 496423))
  (.pair 7530655 (.tip 2046423)
  (.tip 483923))))
  (.pair 8343275 (.pair 7530775 (.tip 1983923)
  (.pair 8093275 (.tip 108923)
  (.tip 109079)))
  (.pair 8530155 (.pair 8452655 (.tip 109159)
  (.tip 499459))
  (.pair 8530775 (.tip 496359)
  (.tip 108859)))))
  (.pair 8773931 (.pair 8758435 (.pair 8696551 (.tip 967039)
  (.pair 8702655 (.tip 2154539)
  (.tip 499539)))
  (.pair 8765155 (.pair 8759055 (.tip 979439)
  (.tip 591939))
  (.pair 8771551 (.tip 499439)
  (.tip 2153939))))
  (.pair 8774555 (.pair 8774435 (.tip 2526439)
  (.pair 8774551 (.tip 951439)
  (.tip 2138939)))
  (.pair 8774655 (.pair 8774651 (.tip 576439)
  (.tip 2076439))
  (.pair 8774675 (.tip 513939)
  (.tip 201439))))))
  (.pair 9030655 (.pair 9015155 (.pair 8780655 (.pair 8777655 (.tip 511439)
  (.pair 8780155 (.tip 498939)
  (.tip 496439)))
  (.pair 9005855 (.pair 8780775 (.tip 483939)
  (.tip 108939))
  (.pair 9009051 (.tip 732019)
  (.tip 2154519))))
  (.pair 9024555 (.pair 9018355 (.tip 499519)
  (.pair 9021455 (.tip 731519)
  (.tip 654019)))
  (.pair 9027655 (.pair 9024675 (.tip 576519)
  (.tip 201519))
  (.pair 9030155 (.tip 499019)
  (.tip 496519)))))
  (.pair 9462175 (.pair 9458475 (.pair 9030775 (.tip 484019)
  (.pair 9071555 (.tip 109019)
  (.tip 591919)))
  (.pair 9461555 (.pair 9459075 (.tip 353799)
  (.tip 278799))
  (.pair 9462155 (.tip 588799)
  (.tip 513799))))
  (.pair 9467155 (.pair 9464655 (.tip 201299)
  (.pair 9465155 (.tip 511299)
  (.tip 498799)))
  (.pair 9468275 (.pair 9467655 (.tip 508799)
  (.tip 496299))
  (.pair 9468280 (.tip 108799)
  (.tip 499424))))))))))

def rev (f : Facet) := f.C + 5*(f.CB + 5*(f.CA + 5*(f.BC + 5*(f.O + 5*(f.AC +
  5*(f.B + 5*(f.BA + 5*(f.AB + 5*f.A))))))))

def cand (f : Facet) :=
  registry.lookup (rev (Facet.read (f.orientations.foldl (fun k g => min k g.code) f.code)))

def mask (f : Facet) :=
  if f.mass == 19 then high19 (f.edge.key f.C) else word20 (f.edge.key f.C)

def accept (k : ℕ) :=
  let f := Facet.read k
  (f.mass == 19 || f.mass == 20) &&
    (mask f).testBit (pos f.x f.y f.O) &&
    f.orientations.any (fun g => g.code == cand f)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem accept0 : raw0.all accept = true := by decide +kernel
theorem accept1 : raw1.all accept = true := by decide +kernel
theorem accept2 : raw2.all accept = true := by decide +kernel
theorem accept3 : raw3.all accept = true := by decide +kernel
theorem accept4 : raw4.all accept = true := by decide +kernel
theorem accept5 : raw5.all accept = true := by decide +kernel
theorem accept6 : raw6.all accept = true := by decide +kernel
theorem accept7 : raw7.all accept = true := by decide +kernel
theorem accept8 : raw8.all accept = true := by decide +kernel
theorem accept9 : raw9.all accept = true := by decide +kernel
theorem accept10 : raw10.all accept = true := by decide +kernel
theorem accept11 : raw11.all accept = true := by decide +kernel
theorem accept12 : raw12.all accept = true := by decide +kernel
theorem accept13 : raw13.all accept = true := by decide +kernel
theorem accept14 : raw14.all accept = true := by decide +kernel
theorem accept15 : raw15.all accept = true := by decide +kernel
theorem accept16 : raw16.all accept = true := by decide +kernel
theorem accept17 : raw17.all accept = true := by decide +kernel
theorem accept18 : raw18.all accept = true := by decide +kernel
theorem accept19 : raw19.all accept = true := by decide +kernel
theorem accept20 : raw20.all accept = true := by decide +kernel
theorem accept21 : raw21.all accept = true := by decide +kernel
theorem accept22 : raw22.all accept = true := by decide +kernel
theorem accept23 : raw23.all accept = true := by decide +kernel
theorem accept24 : raw24.all accept = true := by decide +kernel
theorem accept25 : raw25.all accept = true := by decide +kernel
theorem accept26 : raw26.all accept = true := by decide +kernel
theorem accept27 : raw27.all accept = true := by decide +kernel
theorem accept28 : raw28.all accept = true := by decide +kernel
theorem accept29 : raw29.all accept = true := by decide +kernel
theorem accept30 : raw30.all accept = true := by decide +kernel
theorem accept31 : raw31.all accept = true := by decide +kernel
theorem accept32 : raw32.all accept = true := by decide +kernel
theorem accept33 : raw33.all accept = true := by decide +kernel
theorem accept34 : raw34.all accept = true := by decide +kernel
theorem accept35 : raw35.all accept = true := by decide +kernel
theorem accept36 : raw36.all accept = true := by decide +kernel
theorem accept37 : raw37.all accept = true := by decide +kernel
theorem accept38 : raw38.all accept = true := by decide +kernel
theorem accept39 : raw39.all accept = true := by decide +kernel
theorem accept40 : raw40.all accept = true := by decide +kernel
theorem accept41 : raw41.all accept = true := by decide +kernel
theorem accept42 : raw42.all accept = true := by decide +kernel
theorem accept43 : raw43.all accept = true := by decide +kernel
theorem accept44 : raw44.all accept = true := by decide +kernel
theorem accept45 : raw45.all accept = true := by decide +kernel
theorem accept46 : raw46.all accept = true := by decide +kernel
theorem accept47 : raw47.all accept = true := by decide +kernel
theorem accept48 : raw48.all accept = true := by decide +kernel
theorem accept49 : raw49.all accept = true := by decide +kernel
theorem accept50 : raw50.all accept = true := by decide +kernel
theorem accept51 : raw51.all accept = true := by decide +kernel
theorem accept52 : raw52.all accept = true := by decide +kernel
theorem accept53 : raw53.all accept = true := by decide +kernel
theorem accept54 : raw54.all accept = true := by decide +kernel
theorem accept55 : raw55.all accept = true := by decide +kernel
theorem accept56 : raw56.all accept = true := by decide +kernel
theorem accept57 : raw57.all accept = true := by decide +kernel
theorem accept58 : raw58.all accept = true := by decide +kernel
theorem accept59 : raw59.all accept = true := by decide +kernel
theorem accept60 : raw60.all accept = true := by decide +kernel
theorem accept61 : raw61.all accept = true := by decide +kernel
theorem accept62 : raw62.all accept = true := by decide +kernel
theorem accept63 : raw63.all accept = true := by decide +kernel
theorem accept64 : raw64.all accept = true := by decide +kernel
theorem accept65 : raw65.all accept = true := by decide +kernel
theorem accept66 : raw66.all accept = true := by decide +kernel
theorem accept67 : raw67.all accept = true := by decide +kernel
theorem accept68 : raw68.all accept = true := by decide +kernel
theorem accept69 : raw69.all accept = true := by decide +kernel
theorem accept70 : raw70.all accept = true := by decide +kernel
theorem accept71 : raw71.all accept = true := by decide +kernel
theorem accept72 : raw72.all accept = true := by decide +kernel
theorem accept73 : raw73.all accept = true := by decide +kernel
theorem accept74 : raw74.all accept = true := by decide +kernel
theorem accept75 : raw75.all accept = true := by decide +kernel
theorem accept76 : raw76.all accept = true := by decide +kernel
theorem accept77 : raw77.all accept = true := by decide +kernel
theorem accept78 : raw78.all accept = true := by decide +kernel
theorem accept79 : raw79.all accept = true := by decide +kernel
theorem accept80 : raw80.all accept = true := by decide +kernel
theorem accept81 : raw81.all accept = true := by decide +kernel
theorem accept82 : raw82.all accept = true := by decide +kernel
theorem accept83 : raw83.all accept = true := by decide +kernel
theorem accept84 : raw84.all accept = true := by decide +kernel
theorem accept85 : raw85.all accept = true := by decide +kernel
theorem accept86 : raw86.all accept = true := by decide +kernel
theorem accept87 : raw87.all accept = true := by decide +kernel
theorem accept88 : raw88.all accept = true := by decide +kernel
theorem accept89 : raw89.all accept = true := by decide +kernel
theorem accept90 : raw90.all accept = true := by decide +kernel
theorem accept91 : raw91.all accept = true := by decide +kernel
theorem accept92 : raw92.all accept = true := by decide +kernel
theorem accept93 : raw93.all accept = true := by decide +kernel

theorem catalog : inputs.all (fun l => l.all accept) = true := by
  simp only [inputs,List.all_cons,List.all_nil,accept0,accept1,accept2,accept3,accept4,accept5,accept6,accept7,accept8,accept9,accept10,accept11,accept12,accept13,accept14,accept15,accept16,accept17,accept18,accept19,accept20,accept21,accept22,accept23,accept24,accept25,accept26,accept27,accept28,accept29,accept30,accept31,accept32,accept33,accept34,accept35,accept36,accept37,accept38,accept39,accept40,accept41,accept42,accept43,accept44,accept45,accept46,accept47,accept48,accept49,accept50,accept51,accept52,accept53,accept54,accept55,accept56,accept57,accept58,accept59,accept60,accept61,accept62,accept63,accept64,accept65,accept66,accept67,accept68,accept69,accept70,accept71,accept72,accept73,accept74,accept75,accept76,accept77,accept78,accept79,accept80,accept81,accept82,accept83,accept84,accept85,accept86,accept87,accept88,accept89,accept90,accept91,accept92,accept93,Bool.and_self]

assert_kernel_only catalog
end Zakharov.Actual
