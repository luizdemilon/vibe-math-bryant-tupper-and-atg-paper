import BryantTupper.All
import Lean.Util.CollectAxioms
open Lean Elab Command

set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`BryantTupper).isPrefixOf m then
      for n in data.constNames do
        if isPrivateName n || n.isInternal then continue
        let some c := env.find? n | throwError "missing {n}"
        let ax ← Lean.collectAxioms n
        let tag := if c.isTheorem then "thm" else "def"
        let body := if c.isTheorem then 0 else hash c.value?
        IO.println s!"SIG\t{n}\t{m}\t{tag}\t{hash c.type}\t{hash c.levelParams}\t{body}\t{ax.toList}"
