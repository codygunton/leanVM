module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_01_delayedSum
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import ProverAsm.Keccak.X64.FirstNonce.Inv
public import ProverAsm.Keccak.X64.FirstNonce.Cuts

/-!
# C2.02 on a record: `first_nonce` from the rounds' end to the test

The theorem (`Deployment.C2.Target.C202NonceProjection`): `Placed LanesFirstNonce.code k`, `StackOk m0 firstNonceStack`,
`At2 k m0 24 Out0 H0 post (fact m0 23) g st`.

**Two stops** of one thread; the other threads stand still from the first to the second:
- `fn_entry`: `first_nonce`'s entry (directive 0), the first arrival: `m0`, the call's state (template at RDI, `at` RSI, range
  RDX..RCX, mask R8);
- `fn_post`: directive 626 (`FirstNonce.post`, the rounds' end, before the test), the first arrival after it: `st`. The first
  batch: its first nonce is `startOf m0`, so `Base.res` holds by `rfl` there.

**Ghosts.** `k`: the directive of `first_nonce`'s first label on the record's host. `g`: of it the row reads what the cut `post` has in a register: `g 23` is RSP (the aligned frame's base), `firstG` RDX, `r9G` R9. The 100 lanes and
the parities are not decoded, so the cut's match of the state (`At2.m` and what needs all regions) and `RoundF` are open.

`At2.p` is `fact m0 23 g st.data`, which is `Base m0 g st.data` and `RoundF m0 22 true g`. The `+ Base.` checks are its parts that the two states decide.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Statement.Keccak

@[expose] public section

/-- `first_nonce`'s symbol. -/
def firstNonceSym : String := symOf ProverX64V3Clmul.Keccak.LanesFirstNonce.code

/-- `alignedBase m0`. -/
def nonceBase (s0 : Stop) : BitVec 64 := ((s0.reg .rsp - BitVec.ofNat 64 24) &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 2624

/-- **C2.02.** -/
def c202 : Row where
  id := "C2.02"
  thm := "Deployment.C2.Target.C202NonceProjection"
  work := ["C2.02"]
  stops := [
    { id := "fn_entry", sym := some firstNonceSym, directive := some 0 },
    { id := "fn_post", sym := some firstNonceSym, directive := some ProverAsm.Keccak.X64.FirstNonce.post.i, after := some "fn_entry", sameThread := true, alone := true }]
  premises :=
    let open_ := fun (k : String) ↦ Premise.notChecked k "open: needs g decoded from the cut post (the 100 lanes, the parities, the regions' bases)"
    let regsText := fun (s : Stop) ↦ s!"rsp {s.reg .rsp} rdx {s.reg .rdx} rcx {s.reg .rcx} rsi {s.reg .rsi} r9 {s.reg .r9}"
    let on2 := fun (k : String) (f : Stop → Stop → Bool) ↦ at2 k "fn_entry" "fn_post" (fun _ ↦ f) fun _ s0 s ↦ s!"{regsText s0}; {regsText s}"
    [ RealRun.placedAt "Placed" "fn_entry" ProverX64V3Clmul.Keccak.LanesFirstNonce.code,
      atStop "fn_entry" "StackOk" (fun s ↦ stackB s firstNonceStack) regsText,
      atHost "fn_post" "At2.pc" (fun h s ↦ letI : Host := h; (placeOf ProverX64V3Clmul.Keccak.LanesFirstNonce.code).any fun k ↦ pcB s (k + ProverAsm.Keccak.X64.FirstNonce.post.i)) fun _ s ↦ s!"pc {s.pc}",
      open_ "At2.fixed", open_ "At2.wf", open_ "At2.m",
      on2 "At2.kept" fun s0 s ↦ fits s.dataRegions && s0.dataRegions.all fun r ↦ mappedB s.dataRegions (BitVec.ofNat 64 r.base) r.size,
      open_ "At2.frame",
      .notChecked "At2.outer" "a statement on the model: Out0 is empty by its definition",
      open_ "At2.born", open_ "At2.p",
      on2 "+ Base.frame: memory is the entry's outside the call's stack" fun s0 s ↦ sameOutsideF s0 s [(s0.reg .rsp - BitVec.ofNat 64 firstNonceStack, firstNonceStack)],
      atStop "fn_post" "+ Base.df" dfB regsText,
      on2 "+ Base.base: RSP is the aligned frame's base" fun s0 s ↦ decide (s.reg .rsp = nonceBase s0),
      on2 "+ Base.lt: the batch's first nonce is below the stop" fun s0 s ↦ decide ((s.reg .rdx).toNat < (s0.reg .rcx).toNat),
      on2 "+ Base.res: the first batch" fun s0 s ↦ decide (s.reg .rdx = s0.reg .rdx),
      on2 "+ Base.r9" fun s0 s ↦ decide (s.reg .r9 = s.reg .rsp + BitVec.ofNat 64 (896 + 32 * (s0.reg .rsi).toNat)),
      atStop "fn_entry" "+ Base.pos" (fun s ↦ decide ((s.reg .rsi).toNat < 25)) regsText ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
