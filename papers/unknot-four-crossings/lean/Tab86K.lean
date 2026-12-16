import Tab86B000
import Tab86B001
import Tab86B002
import Tab86B003
import Tab86B004
import Tab86B005
import Tab86B006
import Tab86B007
import Tab86B008
import Tab86B009
import Tab86B010
import Tab86B011
import Tab86B012
import Tab86B013
import Tab86B014
import Tab86B015
import Tab86B016
import Tab86B017
import Tab86B018
import Tab86B019
import Tab86B020
import Tab86B021
import Tab86B022
import Tab86B023
import Tab86B024
import Tab86B025
import Tab86B026
import Tab86B027
import Tab86B028
import Tab86B029
import Tab86B030
import Tab86B031
import Tab86B032
import Tab86B033
import Tab86B034
import Tab86B035
import Tab86B036
import Tab86B037
import Tab86B038
import Tab86B039
import Tab86B040
import Tab86B041
import Tab86B042
import Tab86B043
import Tab86B044
import Tab86B045
import Tab86B046
import Tab86B047
import Tab86B048
import Tab86B049
import Tab86B050
import Tab86B051
import Tab86B052
import Tab86B053
import Tab86B054
import Tab86B055
import Tab86B056
import Tab86B057
import Tab86B058
import Tab86B059
import Tab86B060
import Tab86B061
import Tab86B062
import Tab86B063
import Tab86B064
import Tab86B065
import Tab86B066
import Tab86B067
import Tab86B068
import Tab86B069
import Tab86B070
import Tab86B071
import Tab86B072
import Tab86B073
import Tab86B074
import Tab86B075
import Tab86B076
import Tab86B077
import Tab86B078
import Tab86B079
import Tab86B080
import Tab86B081
import Tab86B082
import Tab86B083
import Tab86B084
import Tab86B085
import Tab86B086
import Tab86B087
import Tab86B088
import Tab86B089
import Tab86B090
import Tab86B091
import Tab86B092
import Tab86B093
import Tab86B094
import Tab86B095
import Tab86B096
import Tab86B097
import Tab86B098
import Tab86B099
import Tab86B100
import Tab86B101
import Tab86B102
import Tab86B103
import Tab86B104
import Tab86B105
import Tab86B106
import Tab86B107
import Tab86B108
import Tab86B109
import Tab86B110
import Tab86B111
import Tab86B112
import Tab86B113
import Tab86B114
import Tab86B115
import Tab86B116
import Tab86B117
import Tab86B118
import Tab86B119
import Tab86B120
import Tab86B121
import Tab86B122
import Tab86B123
import Tab86B124
import Tab86B125
import Tab86B126
import Tab86B127
import Tab86B128
import Tab86B129
import Tab86B130
import Tab86B131
import Tab86B132
import Tab86W00
import Tab86W01
import Tab86W02
import Tab86W03
import Tab86W04
import Tab86W05
import Tab86W06
import Tab86W07
import Tab86W08
import Tab86W09
import Tab86W10
import Tab86W11
import Tab86W12
import Tab86W13
import Tab86W14
import Tab86W15
import Tab86W16
import Tab86W17
import Tab86W18
import Tab86W19
import Tab86W20
import Tab86W21
import Tab86W22
import Tab86W23
import Tab86W24
import Tab86W25
import Tab86W26
import Tab86W27
import RootScan

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- All parts together, with the wide root statement.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
theorem down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val) :=
  split partDown0 (split partDown1 (split partDown2 (split partDown3 (split partDown4 (split partDown5 (split partDown6 (split partDown7 (split partDown8 (split partDown9 (split partDown10 (split partDown11 (split partDown12 (split partDown13 (split partDown14 (split partDown15 (split partDown16 (split partDown17 (split partDown18 (split partDown19 (split partDown20 (split partDown21 (split partDown22 (split partDown23 (split partDown24 (split partDown25 (split partDown26 (split partDown27 (split partDown28 (split partDown29 (split partDown30 (split partDown31 (split partDown32 (split partDown33 (split partDown34 (split partDown35 (split partDown36 (split partDown37 (split partDown38 (split partDown39 (split partDown40 (split partDown41 (split partDown42 (split partDown43 (split partDown44 (split partDown45 (split partDown46 (split partDown47 (split partDown48 (split partDown49 (split partDown50 (split partDown51 (split partDown52 (split partDown53 (split partDown54 (split partDown55 (split partDown56 (split partDown57 (split partDown58 (split partDown59 (split partDown60 (split partDown61 (split partDown62 (split partDown63 (split partDown64 (split partDown65 (split partDown66 (split partDown67 (split partDown68 (split partDown69 (split partDown70 (split partDown71 (split partDown72 (split partDown73 (split partDown74 (split partDown75 (split partDown76 (split partDown77 (split partDown78 (split partDown79 (split partDown80 (split partDown81 (split partDown82 (split partDown83 (split partDown84 (split partDown85 (split partDown86 (split partDown87 (split partDown88 (split partDown89 (split partDown90 (split partDown91 (split partDown92 (split partDown93 (split partDown94 (split partDown95 (split partDown96 (split partDown97 (split partDown98 (split partDown99 (split partDown100 (split partDown101 (split partDown102 (split partDown103 (split partDown104 (split partDown105 (split partDown106 (split partDown107 (split partDown108 (split partDown109 (split partDown110 (split partDown111 (split partDown112 (split partDown113 (split partDown114 (split partDown115 (split partDown116 (split partDown117 (split partDown118 (split partDown119 (split partDown120 (split partDown121 (split partDown122 (split partDown123 (split partDown124 (split partDown125 (split partDown126 (split partDown127 (split partDown128 (split partDown129 (split partDown130 (split partDown131 (partDown132))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem sides : ∀ r∈table, SideClosed table r :=
  split partSides0 (split partSides1 (split partSides2 (split partSides3 (split partSides4 (split partSides5 (split partSides6 (split partSides7 (split partSides8 (split partSides9 (split partSides10 (split partSides11 (split partSides12 (split partSides13 (split partSides14 (split partSides15 (split partSides16 (split partSides17 (split partSides18 (split partSides19 (split partSides20 (split partSides21 (split partSides22 (split partSides23 (split partSides24 (split partSides25 (split partSides26 (split partSides27 (split partSides28 (split partSides29 (split partSides30 (split partSides31 (split partSides32 (split partSides33 (split partSides34 (split partSides35 (split partSides36 (split partSides37 (split partSides38 (split partSides39 (split partSides40 (split partSides41 (split partSides42 (split partSides43 (split partSides44 (split partSides45 (split partSides46 (split partSides47 (split partSides48 (split partSides49 (split partSides50 (split partSides51 (split partSides52 (split partSides53 (split partSides54 (split partSides55 (split partSides56 (split partSides57 (split partSides58 (split partSides59 (split partSides60 (split partSides61 (split partSides62 (split partSides63 (split partSides64 (split partSides65 (split partSides66 (split partSides67 (split partSides68 (split partSides69 (split partSides70 (split partSides71 (split partSides72 (split partSides73 (split partSides74 (split partSides75 (split partSides76 (split partSides77 (split partSides78 (split partSides79 (split partSides80 (split partSides81 (split partSides82 (split partSides83 (split partSides84 (split partSides85 (split partSides86 (split partSides87 (split partSides88 (split partSides89 (split partSides90 (split partSides91 (split partSides92 (split partSides93 (split partSides94 (split partSides95 (split partSides96 (split partSides97 (split partSides98 (split partSides99 (split partSides100 (split partSides101 (split partSides102 (split partSides103 (split partSides104 (split partSides105 (split partSides106 (split partSides107 (split partSides108 (split partSides109 (split partSides110 (split partSides111 (split partSides112 (split partSides113 (split partSides114 (split partSides115 (split partSides116 (split partSides117 (split partSides118 (split partSides119 (split partSides120 (split partSides121 (split partSides122 (split partSides123 (split partSides124 (split partSides125 (split partSides126 (split partSides127 (split partSides128 (split partSides129 (split partSides130 (split partSides131 (partSides132))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem glue {P : Block → Prop} {a b : List Block} (x : ∀ e∈a, P e) (y : ∀ e∈b, P e) : ∀ e∈a++b, P e := by
  intro e he
  rcases List.mem_append.mp he with m|m
  · exact x e m
  · exact y e m
theorem menus : menu0++(menu1++(menu2++(menu3++(menu4++(menu5++(menu6++(menu7++(menu8++(menu9++(menu10++(menu11++(menu12++(menu13++(menu14++(menu15++(menu16++(menu17++(menu18++(menu19++(menu20++(menu21++(menu22++(menu23++(menu24++(menu25++(menu26++(menu27)))))))))))))))))))))))))))=KT84.RootScan.menu := by decide +kernel
theorem known : ∀ b∈KT84.RootScan.menu, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) := by
  rw [← menus]
  exact glue rootKnown0 (glue rootKnown1 (glue rootKnown2 (glue rootKnown3 (glue rootKnown4 (glue rootKnown5 (glue rootKnown6 (glue rootKnown7 (glue rootKnown8 (glue rootKnown9 (glue rootKnown10 (glue rootKnown11 (glue rootKnown12 (glue rootKnown13 (glue rootKnown14 (glue rootKnown15 (glue rootKnown16 (glue rootKnown17 (glue rootKnown18 (glue rootKnown19 (glue rootKnown20 (glue rootKnown21 (glue rootKnown22 (glue rootKnown23 (glue rootKnown24 (glue rootKnown25 (glue rootKnown26 (rootKnown27)))))))))))))))))))))))))))
theorem root : KT84.Wide.RootWide table := KT84.Wide.wide KT84.RootScan.covered known
#print axioms down
#print axioms sides
#print axioms menus
#print axioms root
end KT84.Tab86
