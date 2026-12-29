module

public import ProverAsm.Runtime.DispatchRt
public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# Part of `InitEntry` (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.DispKit.InitEntry`:
`HeadW`, `KeepU`, `AtInlU`, `AtPoolU`, `exists_set`, `leaf_postU`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero add_ofInt_zero get?_of_unwritten
  apart_of_not_inRange apart_symm)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The bytes the head's walk writes**: `IN_TASK`, the frame's lowest `16` bytes and the site's
slots (`DispW` but the pool's memory and the callees' stack). -/
def HeadW (K : DispSite) (c : DispCtx) (q : BitVec 64) : Prop :=
  q = c.X.it ∨ InRange c.base 16 q ∨ ∃ s ∈ K.slots, InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 q

/-- **What the head's walk did to memory** from the head's `d0` to `d` (`PubKeep` without the
pool's memory): data memory kept; changed only at `IN_TASK` and the frame; the frame but `HeadW`
kept; `IN_TASK` set; the head's slots written. -/
structure KeepU (K : DispSite) (c : DispCtx) (d0 : MachineData) (d : DataMem) : Prop where
  kept : Kept d0.dmem d
  same : SameOutside d0.dmem d (fun q ↦ q = c.X.it ∨ InRange c.base K.fsz q)
  it : d.get? c.X.it = some 1
  frame : ∀ q, ¬ HeadW K c q → InRange c.base K.fsz q → d.get? q = d0.dmem.get? q
  slots : ∀ s ∈ K.hslots, WordAt d (c.base + BitVec.ofNat 64 s.1) s.2.1 (s.2.2.eval c d0).toNat

end

section
variable [Host]

/-- **At the inline path's head before the pool's setup**: `AtInl` with `KeepU`. -/
structure AtInlU (K : DispSite) (k : Nat) (c : DispCtx) (rs : List (Reg64 × Sym))
    (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.inl)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : KeepU K c d0 st.data.dmem
  regs : ∀ r ∈ rs, reg st.data r.1 = r.2.eval (K.headEnv c d0)

/-- **At `POOL`'s test before the pool's setup** (directive `s`), two tasks and two threads at
least: `AtPoolT` with `KeepU`, no pool yet. -/
structure AtPoolU (K : DispSite) (rs : List (Reg64 × Sym)) (k : Nat) (c : DispCtx) (s n : Nat)
    (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + s)
  n2 : 2 ≤ n
  T2 : 2 ≤ c.X.T
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : KeepU K c d0 st.data.dmem
  regs : ∀ r ∈ rs, reg st.data r.1 = r.2.eval (K.headEnv c d0)
  dat : ∀ r, K.dataR = some r → reg st.data r = K.e c

end

/-- **Memory with one byte set**: the byte at `a` is `v`, every other byte `d`'s. -/
theorem exists_set (d : DataMem) (a : BitVec 64) (v : UInt8) :
    ∃ d' : DataMem, d'.get? a = some v ∧ ∀ q, q ≠ a → d'.get? q = d.get? q :=
  ⟨d.insert a v, by simp, fun q hq ↦ by simp [Std.ExtHashMap.getElem?_insert, Ne.symm hq]⟩

end

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {n : Nat}

/-- **The head's leaves before the pool's setup** (`leaf_post` without the pool): from the head's
data `d`, a state that a leaf passing `leafOk` describes has RSP region `0`'s `16`, `KeepU` and the
registers `rs`. -/
theorem leaf_postU {d : MachineData} (hf : FrameOk K c) (hdf : d.df = false)
    (hit : K.itS.eval (K.headEnv c d) = c.X.it) (hwf : (K.headEnv c d).WFRo)
    {S : SState} (hok : leafOk K rs S = true) {d' : MachineData}
    (hm : Match (K.headEnv c d) S d') :
    rspOf d' = c.base + 16#64 ∧ d'.df = false ∧ KeepU K c d d'.dmem ∧
      ∀ r ∈ rs, reg d' r.1 = r.2.eval (K.headEnv c d) := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hrsp, hwi⟩, hwit⟩, hfw⟩, hsl⟩, hrs⟩ := hok
  set env := K.headEnv c d with henv
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  have hb1 : env.regions[1]? = some (c.X.it, 1) := rfl
  -- Off the frame and `IN_TASK`, memory is the head's.
  have hout : ∀ q, ¬ InRange c.base K.fsz q → q ≠ c.X.it → d'.dmem.get? q = d.dmem.get? q :=
    fun q h0 h1 ↦ get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb0] at hb; cases hb; exact h0 hin
      · rw [hb1] at hb; cases hb; exact h1 (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin)
  have htop := hf.top
  refine ⟨(hm.regs .rsp _ hrsp).trans (by
      show c.base + BitVec.ofInt 64 16 = c.base + 16#64
      rfl), hm.df.trans hdf, ⟨hm.kept_ro hwf, fun q hq ↦ ?_, ?_, fun q hq hin ↦ ?_, fun s hs ↦ ?_⟩,
    fun r hr ↦ hm.regs r.1 r.2 (hrs r hr)⟩
  · exact hout q (fun h0 ↦ hq (.inr h0)) fun h1 ↦ hq (.inl h1)
  · have := hm.bytesAt_write hb1 (o := 0) (n := 1) (by decide) (wroteAt_get hwit) 0 (by simp)
    simp only [BitVec.add_zero] at this
    rw [this, List.getElem_map, List.getElem_range]
    show some (Sym.byteOf (BitVec.ofNat 64 1) 0) = some 1
    decide
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    have := hm.mem 0 c.base K.fsz hb0 j hj
    unfold memByte at this
    rw [keepsOff_none hfw hj ?_] at this
    · exact this
    · intro ab hab hj'
      simp only [List.mem_cons, List.mem_map] at hab
      rcases hab with rfl | ⟨s, hs, rfl⟩
      · exact hq (.inr (.inl (by
          unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega)))
      · exact hq (.inr (.inr ⟨s, hs, inRange_of_off hj'.1 hj'.2 (by omega)⟩))
  · obtain ⟨⟨hle, hw8⟩, hwr⟩ := hsl s hs
    cases hv : s.2.2.headSym K with
    | none => rw [hv] at hwr; cases hwr
    | some v =>
      rw [hv] at hwr
      have hb := hm.bytesAt_write hb0 hle (wroteAt_get hwr)
      have := wordAt_of_bytesAt' hb (by
        rcases hw8 with h8 | hz
        · rw [h8]; exact (v.eval env).isLt
        · rw [hz] at hv; simp only [DVal.headSym, Option.some.injEq] at hv; subst hv
          show (BitVec.ofNat 64 0).toNat < _
          simp)
      rwa [DVal.headSym_eval hit hv] at this

end

end ProverX64V3Clmul.DispKit
