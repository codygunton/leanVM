module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.LaneA
public import ProverAsm.Keccak.X64.FirstNonce.Inv
public import ProverAsm.Keccak.X64.FirstNonce.Cuts

/-!
# C2.02 on a record: `first_nonce` from the rounds' end to the test

The theorem (`Deployment.C2.Target.C202NonceProjection`): `Placed LanesFirstNonce.code k`, `StackOk m0 firstNonceStack`,
`At2 k m0 24 Out0 H0 post (fact m0 23) g st`.

**Two stops** of one thread:
- `entry`: `first_nonce`'s entry (directive 0), the first arrival: `m0`, the call's state (template at RDI, `at` RSI, range
  RDX..RCX, mask R8);
- `post`: directive 626 (`FirstNonce.post`, the rounds' end, before the test), the first arrival after `entry` of the same
  thread: `st`. The first batch: its first nonce is `startOf m0`, so `Base.res` holds by `rfl` there (a later batch would
  ask the search's model over the nonces before it).

**Ghosts.** `k`: the directive of `first_nonce`'s first label on the record's host. `g`: decoded from `post` by `cutGhosts post
k` (each `.var` of the cut's state read off the stop where the cut puts it: the 100 lanes `laneG i l` in vector registers and
stack slots, the parities, `g 23` the aligned frame's base, `firstG`, `r9G`).

**Per premise**: below. `At2.p` is `fact m0 23 g st.data`, that is `Base m0 g d ∧ RoundF m0 22 true g`, one key; two of `Base`'s
fields, `df` and `pos`, have `+` checks of their own.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Statement.Keccak

@[expose] public section

/-- `first_nonce`'s symbol. -/
def firstNonceSym : String := "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce"

/-- **C2.02.** -/
def c202 : Row where
  id := "C2.02"
  thm := "Deployment.C2.Target.C202NonceProjection"
  stops := [
    { id := "fn_entry", sym := some firstNonceSym, directive := some 0 },
    { id := "fn_post", sym := some firstNonceSym, directive := some ProverAsm.Keccak.X64.FirstNonce.post.i, after := some "fn_entry",
      sameThread := true }]
  premises := placedAt "Placed" ProverX64V3Clmul.Keccak.LanesFirstNonce.code firstNonceSym "fn_entry" ++ [
    atStop "fn_entry" "StackOk" (fun s ↦ stackB s firstNonceStack) fun s ↦ s!"rsp = {(s.reg .rsp).toNat}",
    byChoice "At2.pc" "st is the stop fn_post, directive FirstNonce.post.i of first_nonce's placement k",
    needs "At2.fixed" "Fixed m0 24 g: cutGhosts post k for g, against m0's registers",
    needs "At2.wf" "(envAt k g st.data).WFRo: cutGhosts post k, mappedAtB",
    needs "At2.m" "Match (envAt k g st.data) S st.data: cutGhosts post k",
    needs "At2.kept" "KeptRel none m0.dmem st.data.dmem: the two stops' memory",
    needs "At2.frame" "SameOutside m0 st outside the cut's dirty areas, H0, Out0: sameOutsideB of two stops",
    needs "At2.outer" "the regions of g not born apart from Out0: cutGhosts post k",
    needs "At2.born" "the born regions in Out0 or unmapped at m0: cutGhosts post k",
    needs "At2.p" "fact m0 23 g st.data = Base m0 g ∧ RoundF m0 22 true g: cutGhosts post k, and bytesOfB for the template (Base.df and Base.pos are checked below)",
    atStop "fn_post" "+ At2.p: Base.df, st.df = false" dfB fun _ ↦ "DF set",
    atStop "fn_entry" "+ At2.p: Base.pos, posOf m0 < 25" (fun s ↦ decide ((s.reg .rsi).toNat < 25)) fun s ↦ s!"rsi = {(s.reg .rsi).toNat}"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
