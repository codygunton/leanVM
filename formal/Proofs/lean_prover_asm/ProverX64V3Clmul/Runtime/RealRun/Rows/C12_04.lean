module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.PKit
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# C12.04: the requests of the pinned prover's calls of `__rust_alloc_zeroed`, on a record

`Deployment.C12.Target.zeroedWrapperRequestAt`: at each of the places that reach a call of the wrapper (`Witness::prove`'s pads at directives `1945` and `1954`; the WHIR function's `vec![0; 1 << n]` at `4863`,
`7035`, `7525` and `5111`) the frame is mapped; from the WHIR function's entry, `WhirEntry` holds. Seven stops, each the first arrival at the directive of the function's ingested code.

**Variables**: `k` is the placement on the record's host; `st` is the state at the stop of the clause (the first arrival); `t i` is the state at the WHIR function's entry. `rt`, `σ₀`: the model's runtime, `σ₀ = Stop.σ`; `S`: the
stack that `standard` has, chosen as all the stack's mapped bytes below the entry's frame (`whirS`); `t`: the trace, a contract.

**Checked**: the placement and the code in memory, `Frame` at its stops, the `pc`s, and each part of `WhirEntry` but the runtime's invariant. **Not checked**: `standard`'s contract, `Trace`: contracts over all states.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The stack of `standard` at the WHIR function's entry, chosen: every mapped byte of the thread's stack below the function's frame (`7824`), 8 kept for the return address. -/
def whirS (s : Stop) : Nat := (s.reg .rsp).toNat - s.thread.stackLo - 7824 - 8

/-- `Frame m n`: `8 ≤ RSP`, `RSP + n ≤ 2^64`, the `n + 8` bytes from `RSP - 8` are data memory. -/
def frameB (s : Stop) (n : Nat) : Bool :=
  decide (8 ≤ (s.reg .rsp).toNat) && decide ((s.reg .rsp).toNat + n ≤ 2 ^ 64) && mappedAtB s (s.reg .rsp - 8#64) (n + 8)

/-- A premise on the state at several stops (the theorem's `st` is any of them): it fails if the check fails at a stop that the run reached, holds if it holds at one, is `not reached` if the run reached none. -/
def atStops (ids : List String) (name : String) (f : Stop → Bool) (values : Stop → String) : Premise :=
  { name, stops := ids, check := fun c ↦
    let rs := ids.map fun id ↦ c.at id fun s ↦ (verdictOf (f s) (values s), "")
    match rs.find? fun r ↦ match r.1 with | .fails _ => true | _ => false with
    | some r => r
    | none =>
      let held := (ids.zip rs).filterMap fun (id, r) ↦ if r.1 == .holds then some id else none
      if held.isEmpty then (.notReached ids, "")
      else (.holds, s!"the theorem's st is any of the stops; holds at {held}; the others of {ids.filter fun i ↦ !held.contains i} are not checked (not reached)") }

def wp := symOf ProverX64V3Clmul.KeccakGkr.WitnessProve.code
def wh := symOf ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code

/-- `st.pc = addrOf (k + d)` at the stop `id`, `k` the placement of `code`. -/
def pcAt (id name : String) (code : List Directive) (d : Nat) : Premise :=
  atHost id name (fun h s ↦ letI : Host := h; match placeOf code with | some k => pcB s (k + d) | none => false)
    (fun _ s ↦ s!"pc = {s.pc}") s!"k + {d}"

/-- **C12.04, `zeroedWrapperRequestAt`.** -/
def rowC12_04 : Row where
  id := "C12.04"
  thm := "Deployment.C12.Target.zeroedWrapperRequestAt"
  work := ["C12.04"]
  stops := [
    { id := "wp1945", sym := some wp, directive := some 1945 }, { id := "wp1954", sym := some wp, directive := some 1954 },
    { id := "wh4863", sym := some wh, directive := some 4863 }, { id := "wh7035", sym := some wh, directive := some 7035 },
    { id := "wh7525", sym := some wh, directive := some 7525 }, { id := "wh5111", sym := some wh, directive := some 5111 },
    { id := "whEntry", sym := some wh, directive := some 0 }]
  premises :=
    let atEntry := fun (name : String) (f : Stop → Bool) (why : String) ↦
      atStop "whEntry" name f (fun s ↦ s!"{why}; rsp = {(s.reg .rsp).toNat}") s!"S = rsp - stack lo - 7824 - 8"
    [RealRun.placedAt "c1:Placed" "wp1945" ProverX64V3Clmul.KeccakGkr.WitnessProve.code,
     atStops ["wp1945", "wp1954"] "c1:Frame" (frameB · 0) fun s ↦ s!"rsp = {(s.reg .rsp).toNat}",
     pcAt "wp1945" "c1:c1:pc" ProverX64V3Clmul.KeccakGkr.WitnessProve.code 1945,
     pcAt "wp1954" "c1:c2:pc" ProverX64V3Clmul.KeccakGkr.WitnessProve.code 1954,
     RealRun.placedAt "c2:Placed" "wh4863" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code,
     atStops ["wh4863", "wh7035", "wh7525"] "c2:c1:Frame" (frameB · 1920) fun s ↦ s!"rsp = {(s.reg .rsp).toNat}",
     pcAt "wh4863" "c2:c1:c1:pc" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 4863,
     pcAt "wh7035" "c2:c1:c2:pc" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 7035,
     pcAt "wh7525" "c2:c1:c3:pc" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 7525,
     .notChecked "c2:c2:forall" "a contract over all states",
     .notChecked "c2:c2:Trace" "a contract over all states",
     .notChecked "c2:c2:fsBase" "free: the thread pointer of the host, which the theorem takes as the thread's FS base: no record refutes it",
     .notChecked "+ hypothesis of the seventh way: WhirRun rt S k (t i).data t p σ₀ n σ" "no value on a record: it says that the function's own steps from the end of the prologue p to n write none of the runtime's memory, GOT slots or tables of standard and that each callee returns with CallOk; a record has states, not the steps between them",
     .notChecked "+ hypothesis of the seventh way: (t n).pc = addrOf (k + 4636) and 2 ≤ R10 at n" "a place n of the run that the conclusion's ∀ binds: the record has no state at 4636 that follows the entry, and R10 is read there",
     pcAt "whEntry" "c2:c2:pc" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 0,
     atEntry "c2:c2:WhirEntry.df" dfB "df is set",
     atEntry "c2:c2:WhirEntry.align" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) "rsp is not 8 mod 16",
     { name := "c2:c2:WhirEntry.rt", stops := ["whEntry"]
       check := fun c ↦ c.at "whEntry" fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (rtPreB c.rcd s (7824 + whirS s)) s!"RtPre fails; rsp = {(s.reg .rsp).toNat}", s!"S = {whirS s}; {s.σText c.rcd}") },
     { name := "c2:c2:WhirEntry.tables", stops := ["whEntry"]
       check := fun c ↦ c.at "whEntry" fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (tablesAtB s (7824 + whirS s) standardTables) "a table of `standard` is not at its label", s!"S = {whirS s}") },
     { name := "c2:c2:WhirEntry.regions", stops := ["whEntry"]
       check := fun c ↦ c.at "whEntry" fun s ↦ c.onHost fun h ↦ letI : Host := h
         (let rs := ProverAsm.Statement.tableRegions standardTables
          let n := 7824 + whirS s
          verdictOf (regionsRoAtB c.rcd s n [] rs)
            s!"a table is on the stack, the runtime's or on a GOT slot: {rs.length} tables; off stack {rs.all fun r ↦ offStackRangeB s n r.1 r.2}; not owned {rs.all fun r ↦ notOwnedB c.rcd s r.1 r.2}; off GOT {rs.all fun r ↦ gotApartB r.1 r.2}",
            s!"S = {whirS s}") },
     atStops ["wh5111"] "c2:c3:Frame" (frameB · 464) fun s ↦ s!"rsp = {(s.reg .rsp).toNat}",
     pcAt "wh5111" "c2:c3:pc" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 5111]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
