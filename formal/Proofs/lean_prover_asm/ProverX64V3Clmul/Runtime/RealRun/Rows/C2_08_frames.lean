module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.KeccakF
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2_03
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2_04_normal
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2_06
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5_02
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5_03_complete
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateShim
public import Bridge.ProverAsm.Statement.TranscriptTier.Grind
public import ProverAsm.Commit.X64.Complete.Cuts

/-!
# C2.08: the callee's state at the stable Keccak calls, on a record

One row for each part of `Deployment.C2.Target.C208CallMatrix` but the placed calls (`C2_08.lean`).

- `C2.08:noOther` (`C208NoOtherCall`): a statement on the pinned code, no state.
- `C2.08:new` (`C208ConstructorFrame`): the entry of `MerkleBuilder::new`. Its state premises are those of the row C5.02; the text also asks a zero block of 136 bytes before the data. The conclusion is checked at the next entry of `keccak_f` on the thread.
- `C2.08:leaf` (`C208LeafHasherFrames`): the entry of `LeafHasher::hash`, with the premises of the row C2.04:normal and a digest to write. The conclusion is checked at the next entry of `hash_many_from_state_uninit` on the thread.
- `C2.08:complete` (`C208CompleteFrames`): the entry of `complete` (`PreC`), with the checks of the row C5.03:complete, and the heads of its two climbs (44 and 147). The cuts' ghosts are not recorded.
- `C2.08:confined` (`C208ConfinedFrames`): the entries of the four callees, with the checks of the rows of `keccak_f`, C2.03, C2.04:normal and C2.06.
- `C2.08:grind` (`C208GrindFnCall`): `drain` with grind's job published: the first entry `x` of `drain` after the entry of `ProverState::grind`, on any thread of the pool, and on that thread the states `u` at the first quotient (40, after the 32-bit division; 35 is the 64-bit one) and at a later one (77; 71); the other threads stand still from `x` to 77: one of them may take all tasks, or move the counter after this thread has read it. The job is the text's `grindJob`: 512 tasks and the vtable `grindVtableLabel`. `v` is the counter's word at `u`, `T` is R12 over 4.

Variables: the stacks `S`, `Sr` and the runtime are the model's, as in the rows named above. `nl`, `rw`, `dw`, `lw` are RSI, RDX, RCX and R8; `staged`, `rowBytes` and `image` are read off the hasher.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Keccak

@[expose] public section

namespace C208

/-- The premises of `r` whose names begin with `old`, with `new` in its place. `DataRule` is one key here: the calling rule is checked, `rt.DataOk` is a free predicate. -/
def take (r : Row) (old new : String) : List Premise :=
  (r.premises.filter fun p ↦ p.name.startsWith old && !p.name.endsWith ".DataOk").map fun p ↦
    { p with name := (new ++ (p.name.drop old.length).toString).replace "DataRule.CallRule" "DataRule" }

def newCode : List Directive := ProverX64V3Clmul.Commit.MerkleBuilderNew.code
def leafCode : List Directive := ProverX64V3Clmul.Commit.LeafHasherHash.code
def completeCode : List Directive := ProverX64V3Clmul.Commit.MerkleBuilderComplete.code
def drainCode : List Directive := ProverX64V3Clmul.Pool.ParallelDrain.code
def grindClaim : List Directive := ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code
def grindShim : List Directive := ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateShim.code
def grindSym : String := "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState5grind"

def le' (id key : String) (f : Stop → Nat × Nat) : Premise :=
  atStop id key (fun s ↦ decide ((f s).1 ≤ (f s).2)) fun s ↦ s!"{(f s).1} > {(f s).2}"

/-- `S` of `C2.08:complete`: room for the frame, `hash_many_from_state_uninit` and a library of `libStackW2` bytes (`PreC.stack`). -/
def completeS : Nat := 8192

/-- What a `DataRule` line leaves out. -/
def noDataOk (c : String) : Premise := .notChecked s!"+ {c}DataRule: rt.DataOk" "free: a predicate of the model's runtime; the line of DataRule checks the calling rule alone"

/-- The next entry of `l` on the thread of `prev`. -/
def nextCall (l prev : String) : StopReq := { id := s!"{l}=<{prev}", sym := some l, after := some prev, sameThread := true }

end C208

open C208

def rowC2_08_noOther : Row where
  id := "C2.08:noOther"
  thm := "Deployment.C2.Target.C208NoOtherCall"
  work := ["C2.08"]
  stops := []
  premises := [.notChecked "mem" "a statement on the model: l is each of the five labels"]

def rowC2_08_new : Row :=
  let e := symOf newCode
  let c := nextCall keccakFSym e
  { id := "C2.08:new", thm := "Deployment.C2.Target.C208ConstructorFrame", work := ["C2.08"], stops := rowC5_02.stops ++ [c]
    premises := [placedPremise "Placed" newCode,
      .notChecked "le" "free: S and Sr, the model's stacks",
      .notChecked "MallocSpec" "a contract over all states", .notChecked "CallocSpec" "a contract over all states",
      atStop e "lt" (fun s ↦ decide (0 < (s.reg .rcx).toNat)) fun s ↦ s!"dw = {(s.reg .rcx).toNat}",
      le' e "le#2" fun s ↦ ((s.reg .rcx).toNat, (s.reg .rdx).toNat),
      le' e "le#3" fun s ↦ ((s.reg .rdx).toNat, (s.reg .r8).toNat),
      le' e "le#4" fun s ↦ (136, 8 * ((s.reg .r8).toNat - (s.reg .rcx).toNat)),
      retIsAt c.id "+ [conclusion] the next entry of keccak_f" newCode 83,
      atStop c.id "+ [conclusion] RDI = RSP + 136, and the state is zero" (fun s ↦ s.reg .rdi == s.reg .rsp + 136#64 && bytesB s (s.reg .rdi) (List.replicate 200 0)) argsText] ++
      take rowC5_02 "pre.NewPre." "NewPre." }

def rowC2_08_leaf : Row :=
  let e := symOf leafCode
  let c := nextCall hashManySym e
  { id := "C2.08:leaf", thm := "Deployment.C2.Target.C208LeafHasherFrames", work := ["C2.08"], stops := rowC2_04_normal.stops ++ [c]
    premises := [placedPremise "Placed" leafCode,
      leafHasherK e "LeafHasherAt",
      atStop e "lt" (fun s ↦ decide (0 < (s.reg .r8).toNat)) fun s ↦ s!"r8 = {(s.reg .r8).toNat}",
      .notChecked "MemsetSpec" "a contract over all states", .notChecked "MemcpySpec" "a contract over all states", noDataOk "",
      { name := "+ [conclusion] the next entry of hash_many: R8 is the digests, RCX the hasher's state, by its tag", stops := [e, c.id]
        check := fun x ↦ x.at e fun s ↦ x.at c.id fun a ↦
          let staged := decide (wordVal s (s.reg .rdi) 4 = 1)
          (verdictOf (a.reg .r8 == s.reg .rcx && (if staged then a.reg .rdi == a.reg .rsp + 208#64 else a.reg .rdi == s.reg .rsi && a.reg .rsi == s.reg .rdx))
            s!"entry: {argsText s}; call: {argsText a}", s!"staged = {staged}") }] ++
      take rowC2_04_normal "pre.LeafHashPre." "LeafHashPre." }

def rowC2_08_complete : Row :=
  let e := symOf completeCode
  let h1 := { afterD "climb1" completeCode 44 e with id := s!"{e}@44=<{e}" }
  let h2 := { afterD "climb2" completeCode 147 e with id := s!"{e}@147=<{e}" }
  let cut := fun (k : String) (q : StopReq) (d : Nat) ↦ [
    atHost q.id s!"{k}.pc" (fun h s ↦ letI : Host := h; match placeOf completeCode with
      | some k => decide (Int64.ofNat s.pc = Host.addrOf (k + d)) | none => false) fun _ s ↦ s!"pc {s.pc}"] ++
    (["fixed", "wf", "m", "kept", "frame", "outer", "born", "p"].map fun f ↦ .notChecked s!"{k}.{f}" "open: the cut's ghosts g are not recorded")
  let rs := fun (key : String) (f : Host → Stop → List (BitVec 64 × Nat) → Bool) ↦ ({ name := key, stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦
    let v := bviewAt (·.reg .rdi) s
    (verdictOf (f h s (ProverAsm.Contract.Commit.Merkle.builderRegions (s.reg .rdi) v.np v.up v.ups v.fp v.st)) (argsText s), s!"S = {completeS}; {bviewText v}") } : Premise)
  let one := fun old new ↦ take rowC5_03_complete s!"pre.CompletePre.{old}" s!"PreC.{new}"
  { id := "C2.08:complete", thm := "Deployment.C2.Target.C208CompleteFrames", work := ["C2.08"], stops := rowC5_03_complete.stops ++ [h1, h2]
    premises := [placedPremise "Placed" completeCode] ++
      one "BuilderAt" "b" ++ one "Mapped" "pmap" ++ one "NodesBound" "nodesBound" ++
      [callRuleK e "PreC.data", noDataOk "PreC.data, ",
      atStop e "PreC.stackOk" (fun s ↦ stackB s completeS) argsText s!"S = {completeS}",
      atHost e "PreC.tables" (fun h s ↦ letI : Host := h; tablesAtB s completeS ProverAsm.Contract.Commit.Merkle.absorbTables) (fun _ ↦ argsText) s!"S = {completeS}",
      rs "PreC.offRs" fun _ s r ↦ r.all fun x ↦ offStackRangeB s completeS x.1 x.2,
      rs "PreC.pw" fun _ _ r ↦ decide (r.Pairwise fun a b ↦ apartB a.1 a.2 b.1 b.2 = true),
      rs "PreC.apartTables" fun h _ r ↦ letI : Host := h; r.all fun x ↦ ProverAsm.Contract.Commit.Merkle.absorbTables.all fun t ↦ apartB x.1 x.2 (addrOf t.1) t.2.length,
      rs "PreC.got" fun h s r ↦ letI : Host := h; gotAtB s completeS r ["memcpy"],
      { name := "PreC.stack", check := fun _ ↦ (verdictOf (decide (ProverAsm.Commit.X64.Complete.fsz + hashManyStack libStackW2 ≤ completeS)) "", s!"S = {completeS}, S0 = {libStackW2}") }] ++ cut "c1:At2" h1 44 ++ cut "c2:At2" h2 147 }

def rowC2_08_confined : Row :=
  { id := "C2.08:confined", thm := "Deployment.C2.Target.C208ConfinedFrames", work := ["C2.08"]
    stops := keccakFRow.stops ++ rowC2_03.stops ++ rowC2_04_normal.stops ++ rowC2_06.stops
    premises := [placedPremise "Placed" ProverX64V3Clmul.Keccak.Keccak256KeccakF.code,
      placedPremise "Placed#2" ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code,
      placedPremise "Placed#3" leafCode, placedPremise "Placed#4" ProverX64V3Clmul.Keccak.WitnessXor.code,
      .notChecked "c2:le" "free: rt.budget and S, chosen by the row", .notChecked "c3:le" "free: rt.budget and S, chosen by the row", noDataOk "c2: ", noDataOk "c3: "] ++
      take keccakFRow "pre.KeccakFPre." "c1:pre.KeccakFPre." ++ take rowC2_03 "pre.HashManyPre." "c2:HashManyPre." ++
      take rowC2_04_normal "pre.LeafHashPre." "c3:LeafHashPre." ++ take rowC2_06 "pre.LinearPre." "c4:LinearPre." }

def rowC2_08_grind : Row :=
  let d := symOf drainCode
  let x : StopReq := { id := s!"{d}<{grindSym}", sym := some d, after := some grindSym }
  let u1 := { afterD "u1" drainCode 40 x.id with id := s!"{d}@40=<{x.id}", alone := true }
  let u2 := { afterD "u2" drainCode 77 x.id with id := s!"{d}@77=<{x.id}", alone := true }
  let job := fun (s : Stop) (o : Nat) ↦ wordVal s (s.reg .rdi + BitVec.ofNat 64 (poolJob + o)) 8
  let at' := fun (us : List String) (key : String) (f : Host → Stop → Stop → Bool) (v : Stop → Stop → String) ↦
    ({ name := key, stops := x.id :: us
       check := fun c ↦ c.at x.id fun s ↦
         let rs := us.map fun i ↦ (c.at i fun u ↦ c.onHost fun h ↦ (verdictOf (f h s u) s!"{i}: {v s u}", "")).1
         ((rs.find? fun r ↦ match r with | .holds => false | _ => true).getD .holds, if us.length = 1 then "u: the state at 40" else "u: the states at 40 and at 77") } : Premise)
  let two := at' [u1.id, u2.id]
  let first := at' [u1.id]
  let tasks : Nat := 512
  let vt := fun (h : Host) ↦ letI : Host := h; addrOf ProverAsm.Statement.TranscriptTier.grindVtableLabel
  let atPc := fun (q key : String) (i : Nat) ↦ atHost q key (fun h s ↦ letI : Host := h; match placeOf drainCode with
    | some k => decide (Int64.ofNat s.pc = Host.addrOf (k + i)) | none => false) fun _ s ↦ s!"pc {s.pc}"
  let show' := fun (s u : Stop) ↦ s!"x: {argsText s}; u: rsp {u.reg .rsp} rbx {u.reg .rbx} r12 {u.reg .r12} r14 {u.reg .r14} r15 {u.reg .r15} rcx {u.reg .rcx} rax {u.reg .rax}"
  let ctr := fun (s u : Stop) ↦ wordVal u (s.reg .rdi + BitVec.ofNat 64 poolCounter) 8
  { id := "C2.08:grind", thm := "Deployment.C2.Target.C208GrindFnCall", work := ["C2.08"]
    stops := [{ id := grindSym, sym := some grindSym }, x, u1, u2]
    premises := [placedPremise "Placed" drainCode, placedPremise "Placed#2" grindClaim, placedPremise "Placed#3" grindShim,
      { name := "Ne", check := fun c ↦ c.onHost fun h ↦ letI : Host := h
          (match placeOf grindClaim, placeOf grindShim with
            | some a, some b => (verdictOf (decide (Host.addrOf a ≠ Host.addrOf b)) "one address", "")
            | _, _ => (.fails "not placed", "")) },
      atStop x.id "Geo.low" (fun s ↦ decide (80 ≤ (s.reg .rsp).toNat)) argsText,
      atStop x.id "Geo.top" (fun s ↦ decide ((s.reg .rsp).toNat + 8 ≤ 2 ^ 64)) argsText,
      atStop x.id "Geo.pool" (fun s ↦ noWrapB (s.reg .rdi) poolBytes) argsText,
      atStop x.id "Geo.apart" (fun s ↦ apartB (s.reg .rsp - 80#64) 88 (s.reg .rdi) poolBytes) argsText,
      two "Frm.Mapped" (fun _ s u ↦ mappedAtB u (s.reg .rsp - 80#64) 88) show',
      two "Frm.Mapped#2" (fun _ s u ↦ mappedAtB u (s.reg .rdi) poolBytes) show',
      two "At.rsp" (fun _ s u ↦ u.reg .rsp == s.reg .rsp - 72#64) show',
      two "At.rbx" (fun _ s u ↦ u.reg .rbx == s.reg .rdi) show',
      two "At.r12" (fun _ _ u ↦ decide ((u.reg .r12).toNat % 4 = 0) && decide (0 < (u.reg .r12).toNat)) fun _ u ↦ s!"r12 {u.reg .r12}",
      two "At.r14" (fun _ s u ↦ decide ((u.reg .r14).toNat = job s 0)) show',
      two "At.r15" (fun _ s u ↦ decide ((u.reg .r15).toNat = tasks ∧ job s 16 = tasks)) show',
      two "At.df" (fun _ _ u ↦ dfB u) fun _ _ ↦ "df is set",
      two "At.ctr" (fun _ s u ↦ mappedAtB u (s.reg .rdi + BitVec.ofNat 64 poolCounter) 8) show',
      two "At.saves" (fun _ s u ↦ [(32, Reg64.rbx), (40, .r12), (48, .r13), (56, .r14), (64, .r15), (72, .rbp)].all (fun p ↦ wordAtB u (s.reg .rsp - 80#64 + BitVec.ofNat 64 p.1) 8 (s.reg p.2).toNat) &&
        wordVal u (s.reg .rsp) 8 == wordVal s (s.reg .rsp) 8) show',
      two "Quot.lt" (fun _ s u ↦ decide (ctr s u < tasks)) fun s u ↦ s!"counter {ctr s u}, tasks {tasks}",
      two "Quot.rcx" (fun _ s u ↦ decide ((u.reg .rcx).toNat = tasks - ctr s u)) fun s u ↦ s!"{show' s u}; counter {ctr s u}, tasks {tasks}",
      two "Quot.rax" (fun _ s u ↦ decide ((u.reg .rax).toNat ≤ tasks - ctr s u)) show',
      two "Quot.pos" (fun _ s u ↦ decide ((u.reg .r12).toNat ≤ tasks - ctr s u → 1 ≤ (u.reg .rax).toNat)) show',
      atPc u1.id "c1:Or" 40,
      first "c1:reg" (fun h s u ↦ u.reg .r13 == vt h && decide (job s 8 = (vt h).toNat)) fun s u ↦ s!"r13 {u.reg .r13}, the pool's vtable {job s 8}",
      first "c1:VtableSlotAt" (fun h _ u ↦ letI : Host := h; wordAtB u (vt h + 40#64) 8 (Kraken.label! ProverAsm.Statement.TranscriptTier.grindClaimSym).toBitVec.toNat && noWrapB (vt h) 48) show',
      first "c1:Apart" (fun h s _ ↦ apartB (s.reg .rsp - 80#64) 88 (vt h + 40#64) 8) show',
      first "c1:Apart#2" (fun h s _ ↦ apartB (s.reg .rdi) poolBytes (vt h + 40#64) 8) show',
      atPc u2.id "c2:Or" 77,
      atHost u2.id "c2:reg" (fun h s ↦ letI : Host := h; s.reg .r13 == (Kraken.label! ProverAsm.Statement.TranscriptTier.grindClaimSym).toBitVec) fun _ s ↦ s!"r13 {s.reg .r13}",
      atStop u2.id "c2:reg#2" (fun s ↦ s.reg .rbp == 1#64) fun s ↦ s!"rbp {s.reg .rbp}"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
