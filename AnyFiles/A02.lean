import Solver.Place
import AnyFiles.A01

open Solve

namespace AnyFiles

def ah1 : Batch := ⟨plan 1 2 0 center, "ah",
  "abc abd abe abf abg abh acd ace acf acg ach ade adf adg adh aef aeg aeh afg afh agh bce bcf bcg bch bde bdf bdg bdh bef beg beh bfg bfh bgh cdf cdg cdh cef ceg ceh cfg cfh cgh deg deh dfg dfh dgh efh egh fgh - a b c d e f g h ab ac ad ae af ag ah bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem ah1_ok : ah1.ok 2 = true := by native_decide

end AnyFiles
