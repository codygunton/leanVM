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

**Per premise**: below. `fact m0 23 g d` is `Base m0 g d ∧ RoundF m0 22 true g`; `Base` is split into its fields.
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
  premises := placedAt "Placed Keccak.LanesFirstNonce.code k" ProverX64V3Clmul.Keccak.LanesFirstNonce.code firstNonceSym "fn_entry" ++ [
    { name := "StackOk m0 firstNonceStack", stops := ["fn_entry"], check := fun c ↦ c.at "fn_entry" fun s ↦
      (verdictOf (stackB s firstNonceStack) s!"rsp = {(s.reg .rsp).toNat}", "") },
    needs "At2 k m0 24 Out0 H0 post _ g st (pc, Fixed m0 24 g, WFRo, Match, KeptRel, frame, outer, born)"
      "cutGhosts post k for g, at2B with Out0/H0",
    needs "fact: Base.frame, StackFrame m0 st (same memory outside the stack)" "sameOutsideB of two stops",
    { name := "fact: Base.df, st.df = false", stops := ["fn_post"], check := fun c ↦ c.at "fn_post" fun s ↦ (verdictOf (dfB s) "DF set", "") },
    needs "fact: Base.base, g 23 = alignedBase m0" "cutGhosts post k",
    needs "fact: Base.al, g 19, 20, 21, 23 32-aligned" "cutGhosts post k",
    needs "fact: Base.tpl, the template's lanes, g (tG i) = (tplOf m0)[i]" "cutGhosts post k, and bytesOfB (bytesOf by byteAt)",
    needs "fact: Base.lt, firstOf g < stopOf m0" "cutGhosts post k",
    needs "fact: Base.res, firstOf g = startOf m0 (the first batch)" "cutGhosts post k",
    needs "fact: Base.r9, g r9G = g 23 + 896 + 32 * posOf m0" "cutGhosts post k",
    { name := "fact: Base.pos, posOf m0 < 25", stops := ["fn_entry"], check := fun c ↦ c.at "fn_entry" fun s ↦
      (verdictOf (decide ((s.reg .rsi).toNat < 25)) s!"rsi = {(s.reg .rsi).toNat}", "") },
    needs "fact: RoundF m0 22 true g, the four states after 22 rounds and their parities"
      "cutGhosts post k, and bytesOfB for the template"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
