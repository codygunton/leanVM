module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.PKit
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Bridge.ProverAsm.Statement.Runtime.Once

/-!
# C12.14: `Once::call`'s two contracts on a record

`onceCall_spec` and `onceCallState_spec`: where `Once::call` is placed, `OnceCallSpec rt S`, and `OnceCallStateSpec rt S` for a closure that
writes the word. The premise on the call is `OncePre rt S σ f m ∧ P m` at the entry `m`, inside the conclusion's `SpecOrStopIn`. One stop: the
entry of `Once::call` (the first arrival).

**Ghosts**: `rt` (free), `S = libStack`, `σ = Stop.σ`, `f` the word at `RDX + 32` (the vtable's `call_mut`). `Stp`, `P`, `Q` are the caller's.
`P m` and the closure's contract, which the theorem takes as a hypothesis of the caller, are contracts over all states.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The stack of `OncePre`: the closure's `S` and the frame of `Once::call`. -/
def onceStack : Nat := libStack + onceFrame

/-- The word `3` or `0` at the register. -/
def onceWordB (s : Stop) (a : BitVec 64) : Bool := wordAtB s a 4 3 || wordAtB s a 4 0

/-- **`OnceErrnoSlot`** at the stop. -/
def onceErrnoB [Kraken.Labels] (s : Stop) (S : Nat) : Bool :=
  mappedAtB s (gotAddr "__errno_location") 8 && noWrapB (gotAddr "__errno_location") 8 &&
    offStackB s S [(gotAddr "__errno_location", 8)]

end

public section

theorem onceWord_of {s : Stop} {a : BitVec 64} (h : onceWordB s a = true) :
    WordAt s.data.dmem a 4 3 ∨ WordAt s.data.dmem a 4 0 := by
  simp only [onceWordB, Bool.or_eq_true] at h
  exact h.imp wordAt_of wordAt_of

theorem onceErrno_of [Kraken.Labels] {s : Stop} {S : Nat} (h : onceErrnoB s S = true) : OnceErrnoSlot S s.data := by
  simp only [onceErrnoB, Bool.and_eq_true] at h
  refine ⟨mappedAt_of h.1.1, noWrap_of h.1.2, fun i hi hs ↦ ?_⟩
  exact offStack_of h.2 _ ⟨_, List.mem_singleton_self _, inRange_add (by omega) hi⟩ hs

/-- **`OncePre` from its checks**, the runtime's invariant of the chosen state given. -/
theorem oncePre_of [Kraken.Labels] {R : Rec} {s : Stop} {rt : Runtime} {f : Int64}
    (hrt : rtPreB R s onceStack = true) (hinv : rt.Inv (s.σ R) s.data.dmem) (hdf : dfB s = true)
    (hsp : decide ((s.reg .rsp).toNat % 16 = 8) = true) (hw : onceWordB s (s.reg .rdi) = true)
    (hnw : noWrapB (s.reg .rdi) 4 = true) (ho : ownedOffB R s onceStack (s.reg .rdi) 4 = true)
    (hg : gotApartB (s.reg .rdi) 4 = true)
    (hf : wordAtB s (s.reg .rdx + 32#64) 8 f.toBitVec.toNat = true) (hfnw : noWrapB (s.reg .rdx + 32#64) 8 = true)
    (hfo : offStackB s onceStack [(s.reg .rdx + 32#64, 8)] = true) (hfa : apartB (s.reg .rdx + 32#64) 8 (s.reg .rdi) 4 = true)
    (he : onceErrnoB s onceStack = true)
    (hap : apartB (s.reg .rdi) 4 (gotAddr "__errno_location") 8 = true) :
    OncePre rt libStack (s.σ R) f s.data := by
  have hrt' : RtPre rt (libStack + onceFrame) (s.σ R) s.data := rtPre_of hrt hinv
  refine ⟨hrt', df_of hdf, ?_, onceWord_of hw, noWrap_of hnw, ownedOff_of ho,
    gotApart_of hg, wordAt_of hf, noWrap_of hfnw, fun p hp ↦ ⟨offStack_of hfo p ⟨_, List.mem_singleton_self _, hp⟩, ?_⟩,
    onceErrno_of he, apart_of hap⟩
  · simpa [Stop.rsp_data] using hsp
  · intro hin
    have := apart_of hfa
    have w := noWrap_of hfnw
    have w' := noWrap_of hnw
    have e := inRange_toNat w hp
    have e' := inRange_toNat w' hin
    unfold Apart at this
    omega

/-- The premises of `OncePre rt S σ f m` at the stop `st`, for `S = libStack`. -/
def oncePrePremises (st : String) : List Premise :=
  let rdi := ["rdi"]
  [{ name := "OncePre: RtPre rt (S + onceFrame) σ m (but rt.Inv σ)", stops := [st]
     check := fun c ↦ c.at st fun s ↦ c.onHost fun h ↦ letI : Host := h
       (verdictOf (rtPreB c.rcd s onceStack) s!"rsp = {(s.reg .rsp).toNat}, live: {s.live.isSome}",
         s!"S = {libStack}; {s.σText c.rcd}") },
   dfAt st "OncePre",
   rspModAt st "OncePre" 16 8,
   onStop st "OncePre: WordAt m.dmem rdi 4 3 ∨ WordAt m.dmem rdi 4 0" ["rdi"] fun s ↦ onceWordB s (reg64 s "rdi"),
   noWrapAt st "OncePre" "rdi" 4,
   { name := "OncePre: ∀ p, InRange rdi 4 p → ¬ σ.own p ∧ ¬ scratchRet m (S + onceFrame) p", stops := [st]
     check := fun c ↦ c.at st fun s ↦
       (verdictOf (ownedOffB c.rcd s onceStack (reg64 s "rdi") 4) (showRegs s ["rdi", "rsp"]), s!"S = {libStack}") },
   gotApartAt st "OncePre" "rdi" 4,
   { name := "OncePre: WordAt m.dmem (rdx + 32) 8 f", stops := [st]
     check := fun c ↦ c.at st fun s ↦
       let a := reg64 s "rdx" + 32#64
       (verdictOf (wordAtB s a 8 (wordVal s a 8) && wordBelowB s a 8) (showRegs s ["rdx"]), s!"f = {wordVal s a 8}") },
   { name := "OncePre: NoWrap (rdx + 32) 8", stops := [st]
     check := fun c ↦ c.at st fun s ↦ (verdictOf (noWrapB (reg64 s "rdx" + 32#64) 8) (showRegs s ["rdx"]), "") },
   { name := "OncePre: ∀ p, InRange (rdx + 32) 8 p → ¬ scratchRet m (S + onceFrame) p ∧ ¬ InRange rdi 4 p", stops := [st]
     check := fun c ↦ c.at st fun s ↦
       let a := reg64 s "rdx" + 32#64
       (verdictOf (offStackB s onceStack [(a, 8)] && apartB a 8 (reg64 s "rdi") 4) (showRegs s ["rdx", "rdi", "rsp"]),
         s!"S = {libStack}") },
   { name := "OncePre: OnceErrnoSlot (S + onceFrame) m", stops := [st]
     check := fun c ↦ c.at st fun s ↦ c.onHost fun h ↦ letI : Host := h
       (verdictOf (onceErrnoB s onceStack) s!"the slot is at {(gotAddr "__errno_location").toNat}, rsp {(s.reg .rsp).toNat}", "") },
   { name := "OncePre: Apart rdi 4 (gotAddr __errno_location) 8", stops := [st]
     check := fun c ↦ c.at st fun s ↦ c.onHost fun h ↦ letI : Host := h
       (verdictOf (apartB (reg64 s "rdi") 4 (gotAddr "__errno_location") 8) (showRegs s rdi), "") }]

/-- **C12.14, `onceCall_spec`.** -/
def c1214 : Row where
  id := "C12.14"
  thm := "Deployment.C12.Target.onceCall_spec"
  stops := [entryStop ProverX64V3Clmul.Isa.OnceCall.code]
  premises :=
    [placedP "Placed Isa.OnceCall.code k" ProverX64V3Clmul.Isa.OnceCall.code,
     contract "∀ m, P m → SpecOrStopIn Stp f (OnceCallback rt S σ m) (OnceReturn σ m m1 m2 ∧ Q m m1 m2) (the closure's contract: the caller's premise)",
     model "P m (the caller's precondition on the entry)" "P is the caller's: chosen as True"] ++
    oncePrePremises "entry"

/-- **C12.14:onceCallState_spec.** The same entry: the premise is `P m ∧ OncePre rt S σ f m`, the closure's contract is `OnceStateCallback → OnceStateReturn`. -/
def c1214state : Row where
  id := "C12.14:onceCallState_spec"
  thm := "Deployment.C12.Target.onceCallState_spec"
  stops := [entryStop ProverX64V3Clmul.Isa.OnceCall.code]
  premises :=
    [placedP "Placed Isa.OnceCall.code k" ProverX64V3Clmul.Isa.OnceCall.code,
     contract "∀ m, P m → SpecOrStopIn Stp f (OnceStateCallback rt S σ m) (∃ w, OnceStateReturn σ w m m1 m2 ∧ Q m m1 m2) (the closure's contract: the caller's premise)",
     model "P m (the caller's precondition on the entry)" "P is the caller's: chosen as True"] ++
    oncePrePremises "entry"

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
