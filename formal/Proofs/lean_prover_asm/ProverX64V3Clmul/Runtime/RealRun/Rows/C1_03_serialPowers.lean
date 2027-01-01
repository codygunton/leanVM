module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Cb
public import ProverX64V3Clmul.Field.Powers.Contract
public import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers

/-!
# C1.03:serialPowers

`Deployment.C1.Target.powers_spec`: `field::powers`, placed anywhere, under `MallocSpec rt S`, from any state of `PowersPre rt S σ x` returns the buffer of powers or stops at a failed allocation. The row checks
`PowersPre` at the first arrival at the function's entry.

The variables:

- `k : ℕ`: where the function is placed (the host's); the row prints it.
- `rt : Runtime`: the model's runtime, free; its invariant `rt.Inv σ` is the one predicate that is never checked (`rtPre_of`).
- `S : ℕ`: chosen, 2048 (the stack of the C library's contract).
- `σ : RtState`: chosen from the record (`Stop.σ`).
- `x : F192`: the three words at `rsi`.

What the theorem claims: `MallocSpec` is a contract of the C library; `PowersPre` is in the conclusion.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64 ProverX64V3Clmul.Field.Powers

@[expose] public section

/-- `Area S σ m a n` at the stop, `σ` the chosen state. -/
def areaB (R : Rec) (s : Stop) (S : Nat) (a : BitVec 64) (n : Nat) : Bool :=
  mappedAtB s a n && noWrapB a n && apartB (s.reg .rsp - BitVec.ofNat 64 (S + powersFrame)) (S + powersFrame + 8) a n &&
    offRuntimeB R s a n

/-- `F192At` at the stop, of the element that the three words are. -/
def f192AtB (s : Stop) (a : BitVec 64) : Bool :=
  wordAtG s a (f192Of s a).c0 && wordAtG s (a + 8#64) (f192Of s a).c1 && wordAtG s (a + 16#64) (f192Of s a).c2

end

public section

theorem area_of {R : Rec} {s : Stop} {S : Nat} {a : BitVec 64} {n : Nat} (h : areaB R s S a n = true) :
    Area S (s.σ R) s.data a n := by
  simp only [areaB, Bool.and_eq_true] at h
  exact ⟨mappedAt_of h.1.1.1, noWrap_of h.1.1.2, by rw [Stop.rsp_data]; exact apart_of h.1.2, offRuntime_of h.2⟩

theorem f192At_of {s : Stop} {a : BitVec 64} (h : f192AtB s a = true) : F192At s.data.dmem a (f192Of s a) := by
  simp only [f192AtB, Bool.and_eq_true] at h
  exact ⟨wordAtG_of h.1.1, wordAtG_of h.1.2, wordAtG_of h.2⟩

end

namespace Rows

@[expose] public section

/-- The symbol of `field::powers`. -/
def powersSym : String := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6powers"

def rowC1_03_serialPowers : Row :=
  let e := powersSym
  let S := 2048
  let regs := fun (s : Stop) ↦ s!"rdi {s.reg .rdi} rsi {s.reg .rsi} rdx {s.reg .rdx} rsp {s.reg .rsp}"
  let g := fun (R : Rec) (s : Stop) ↦ s!"S = {S}; {s.σText R}"
  let ga := fun (_ : Rec) (_ : Stop) ↦ s!"S = {S}"
  { id := "C1.03:serialPowers"
    thm := "Deployment.C1.Target.powers_spec"
    work := ["C1.03:serialPowers"]
    stops := [{ id := e, sym := some e }]
    premises := [
      placedPremise "Placed" ProverX64V3Clmul.Field.FieldPowers.code,
      codeAt e e,
      .notChecked "MallocSpec" "a contract of the C library over all states",
      { name := "pre.PowersPre.rt", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
        (verdictOf (rtPreB c.rcd s (S + powersFrame)) (regs s ++ s!", live: {s.live.isSome}"), g c.rcd s) },
      atStop e "pre.PowersPre.df" dfB regs,
      atStop e "pre.PowersPre.rsp16" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) regs,
      atStop e "pre.PowersPre.nLt" (fun s ↦ decide ((s.reg .rdx).toNat < 2 ^ 58)) regs,
      atRec e "pre.PowersPre.out" (fun R _ s ↦ areaB R s S (s.reg .rdi) 24) regs g,
      atHost e "pre.PowersPre.outGot" (fun h s ↦ letI : Host := h; gotApartC (s.reg .rdi) 24) (fun _ s ↦ regs s),
      atRec e "pre.PowersPre.xp" (fun R _ s ↦ areaB R s S (s.reg .rsi) 24) regs ga,
      atStop e "pre.PowersPre.x" (fun s ↦ f192AtB s (s.reg .rsi)) regs "x = the three words at rsi",
      atRec e "pre.PowersPre.one" (fun R h s ↦ letI : Host := h; areaB R s S (addrOf oneLabel) 4) regs ga,
      atHost e "pre.PowersPre.oneBytes" (fun h s ↦ letI : Host := h; bytesB s (addrOf oneLabel) [1, 0, 0, 0]) (fun _ s ↦ regs s),
      atRec e "pre.PowersPre.spill" (fun R h s ↦ letI : Host := h; areaB R s S (addrOf spillLabel) 16) regs ga,
      atHost e "pre.PowersPre.spillBytes" (fun h s ↦ letI : Host := h; bytesB s (addrOf spillLabel) spillBytes) (fun _ s ↦ regs s),
      atHost e "pre.PowersPre.spill16" (fun h _ ↦ letI : Host := h; decide ((addrOf spillLabel).toNat % 16 = 0)) (fun _ s ↦ regs s),
      atStop e "pre.PowersPre.outX" (fun s ↦ apartB (s.reg .rdi) 24 (s.reg .rsi) 24) regs,
      atHost e "pre.PowersPre.outOne" (fun h s ↦ letI : Host := h; apartB (s.reg .rdi) 24 (addrOf oneLabel) 4) (fun _ s ↦ regs s),
      atHost e "pre.PowersPre.outSpill" (fun h s ↦ letI : Host := h; apartB (s.reg .rdi) 24 (addrOf spillLabel) 16) (fun _ s ↦ regs s)] }

end

end Rows

end ProverX64V3Clmul.Runtime.RealRun
