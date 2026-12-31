import Solver.Place

open Solve

namespace AnyFiles

def bg1 : Batch := ⟨plan 1 2 0 center, "bg",
  "abd abe abf abg abh acd ace acf acg ach ade adf adg adh aef aeg aeh afg afh agh bcd bce bcf bcg bch bde bdf bdg bdh bef beg beh bfg bfh bgh cdf cdg cdh cef ceg ceh cfg cfh cgh deg deh dfg dfh dgh efg efh egh - a b c d e f g h ab ac ad ae af ag ah bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem bg1_ok : bg1.ok 2 = true := by native_decide

end AnyFiles
