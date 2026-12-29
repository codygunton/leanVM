module

public import ProverX64V3Clmul.Execute.PopFail.Cuts
public import ProverX64V3Clmul.Execute.PopFail.Contract
public import ProverX64V3Clmul.Execute.ErrNew.Kit
import ProverX64V3Clmul.Execute.Pop
import Elf.X64.Sym.Cfg.RtPost

/-!
# `Stream::pop`'s failing paths (x86-64): what the cuts know, and the steps they share

- `NameP`: before a call of `format_inner`, the runtime as at the entry and the stream's name (ghosts 23 and 24);
- `StrP o`: after it, the message at frame offset `o`, its block handed out;
- `fmt_call`: a call of `format_inner`; `copy_byte`: a byte a leaf copies from the frame; `fault_done`: a leaf that
  returns the fault.
-/

namespace ProverX64V3Clmul.Execute.PopFail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.Fmt
open ProverAsm.Statement.TranscriptTier (LiveSwap NotOwned InRegions)
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegRun (StreamAt)
open ProverX64V3Clmul.Hints (HandedAll)

@[expose] public section

/-- The function gives its callees no memory of its own. -/
abbrev NoX : BitVec 64 → Prop := fun _ ↦ False

/-- The bytes left to the callees. -/
abbrev OutP (σ0 : RtState) (S : Nat) (m0 : MachineData) : BitVec 64 → Prop := Out σ0 S fsz NoX m0

/-- A cut of the function, the runtime's memory given up to the callees. -/
abbrev AtP [Host] (k : Nat) (m0 : MachineData) (σ0 : RtState) (S : Nat) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 fsz (OutP σ0 S m0) NoH A P g st (rtRel (Rl σ0 NoX))

/-- **A byte read only**: data memory at the entry, none of the runtime's, off the call's stack and return address, the run's to
read. -/
def RoByte (E : RunCfg) (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a ∧ RdLive E σ0 a

/-- The frame's byte `o`. -/
abbrev fr (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o

/-- **Before a call of `format_inner`**: the direction flag, the runtime and the hole as at the entry; the name's
bytes (ghosts 23 and 24), read only, not wrapping, few if the run needs it. -/
def NameP [Kraken.Labels] (E : RunCfg) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ RtIn rt σ0 m0 NoX σ0 d.dmem ∧ HoleKept m0 d ∧ NoWrap (g 23) (g 24).toNat ∧
    (∀ j < (g 24).toNat, RoByte E σ0 S m0 (g 23 + BitVec.ofNat 64 j)) ∧ (AnyStop E ∨ (g 24).toNat < 2 ^ 59)

/-- **After it**: the message, a `String` at frame offset `o`, its block `eb` handed out and live, the runtime at
some `σ1` with the entry's threads. -/
def StrP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (o : Nat)
    (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ ∃ σ1 eb cap ptr, RtIn rt σ0 m0 NoX σ1 d.dmem ∧
    WordAt d.dmem (fr m0 o) 8 cap ∧ WordAt d.dmem (fr m0 (o + 8)) 8 ptr ∧ cap < 2 ^ 63 ∧
    ((cap = 0 ∧ eb = []) ∨ (cap ≠ 0 ∧ eb = [(BitVec.ofNat 64 ptr, cap)])) ∧ LiveSwap σ0 σ1 [] eb ∧
    HandedAll S σ0 σ1 m0 d eb ∧ SameThreads σ0 σ1

/-- The entry's facts, apart from the entry at the cursor. -/
structure Entry [Kraken.Labels] (E : RunCfg) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  rtE : rt = E.rt
  rt : RtPre rt S σ0 m0
  df : m0.df = false
  align : (rspOf m0).toNat % 16 = 8
  out : OutOk σ0 m0 S (reg m0 .rdi) faultBytes
  stream : ∀ i < streamBytes, RoByte E σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i)
  noWrap : NoWrap (reg m0 .rsi) streamBytes
  apart : Apart (reg m0 .rdi) faultBytes (reg m0 .rsi) streamBytes
  name : StreamNameIn (RoByte E σ0 S m0) m0.dmem (reg m0 .rsi)
  consts : PopTemplatesAt σ0 m0 S
  stk : E.OnStk S m0
  outE : Owns E (InRange (reg m0 .rdi) faultBytes)
  consE : Reads E (InRegions errConstRegions)
  thaw : Thaw E σ0 S m0 fun _ ↦ False
  stkE : ∀ q, E.Stk q → ∀ d, E.Rd d q
  short : AnyStop E ∨ ∀ sl, WordAt m0.dmem (reg m0 .rsi + 8#64) 8 sl → sl < 2 ^ 59

/-- `format_inner`'s precondition at a call, and the run may read what it reads. -/
def FmtAt [Kraken.Labels] (E : RunCfg) (rt : Runtime) (S : Nat) (σ : RtState) (ps : List FmtPiece) (xs : List FmtArg) (ts : List (List UInt8))
    (m : MachineData) : Prop :=
  FormatInnerPre rt S σ ps xs ts m ∧ ∀ r ∈ fmtRegs ps xs m, ∀ q, InRange r.1 r.2 q → RdLive E σ q

/-- The return the contract asks for. -/
def Done [Host] (E : RunCfg) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    ∀ f, faultTag f = 5 → PopFailHolePost rt S σ0 f m0 st.data) ∨ E.Stp st

end

public section

/-! ## The frame -/

section
variable {S : Nat} {m0 : MachineData}

theorem fr_toNat (hs : StackOk m0 S) (hF : fsz ≤ S) {o : Nat} (ho : o < 312) :
    (fr m0 o).toNat = (rspOf m0).toNat - 304 + o := frame_toNat hs hF ho

theorem fr_add (o i : Nat) : fr m0 o + BitVec.ofNat 64 i = fr m0 (o + i) := by
  unfold fr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A byte of `n` from the frame's `o`. -/
theorem fr_range (hs : StackOk m0 S) (hF : fsz ≤ S) {o n : Nat} (h : o + n ≤ 312) (hn : 0 < n) {p : BitVec 64} :
    InRange (fr m0 o) n p ↔ (rspOf m0).toNat - 304 + o ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 304 + o + n := by
  have h0 := hs.1
  have h1 := hs.2.1
  have hF' : 304 ≤ S := hF
  rw [inRange_iff (by rw [fr_toNat hs hF (by omega)]; omega), fr_toNat hs hF (by omega)]

theorem fr_scr (hs : StackOk m0 S) (hF : fsz ≤ S) {o : Nat} (ho : o < 312) : scratchRet m0 S (fr m0 o) := by
  have h0 := hs.1
  have hF' : 304 ≤ S := hF
  rw [scratchRet_iff hs, fr_toNat hs hF ho]
  omega

/-- What a walk writes in the frame is on the stack. -/
theorem lim_scratch [Host] {k : Nat} {σ0 : RtState} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hs : StackOk m0 S)
    (hF : fsz ≤ S) (hA : AtP k m0 σ0 S A P g st) (h0 : A.rs[0]? = some (17, 312))
    {q : BitVec 64} (h : InLim (A.envAt k g st.data) [(0, 0, fsz)] q) : scratch m0 S q := by
  obtain ⟨x, hx, b, sz, hbr, h1, h2⟩ := h
  rw [List.mem_singleton] at hx
  subst hx
  rw [reg0 hA h0, Option.some.injEq, Prod.mk.injEq] at hbr
  obtain ⟨rfl, rfl⟩ := hbr
  have h3 := hs.1
  have h4 : fsz = 304 := rfl
  have hbt := fr_toNat hs hF (o := 0) (by decide)
  rw [show fr m0 0 = rspOf m0 - BitVec.ofNat 64 fsz from BitVec.add_zero _] at hbt
  dsimp only at h1 h2
  rw [scratch_iff hs]
  omega

@[inherit_doc lim_scratch]
theorem lim_scr [Host] {k : Nat} {σ0 : RtState} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hs : StackOk m0 S)
    (hF : fsz ≤ S) (hA : AtP k m0 σ0 S A P g st) (h0 : A.rs[0]? = some (17, 312))
    {q : BitVec 64} (h : InLim (A.envAt k g st.data) [(0, 0, fsz)] q) : scratchRet m0 S q := scratch_ret hs (lim_scratch hs hF hA h0 h)

/-- A read-only byte is off the bytes left to the callees. -/
theorem ro_not_out {E : RunCfg} {σ0 : RtState} (hs : StackOk m0 S) (hF : fsz ≤ S) {p : BitVec 64} (h : RoByte E σ0 S m0 p) :
    ¬OutP σ0 S m0 p := by
  obtain ⟨h1, h2, h3, -⟩ := h
  rintro (h | h | h | h)
  · exact h2 h
  · rw [below_iff hs hF] at h
    exact h3 ((scratchRet_iff hs).mpr (by omega))
  · exact h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at h1
    cases h1

end

section
variable [Kraken.Labels] {E : RunCfg} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- A byte of the frame is not left to the callees. -/
theorem fr_not_out (hrt : RtPre rt S σ0 m0) (hF : fsz ≤ S) {o : Nat} (ho : o < 312) : ¬OutP σ0 S m0 (fr m0 o) := by
  have h1 := ProverAsm.Bus.X64.LayoutTables.rtPre_stack_ok hrt (fr_scr hrt.1 hF ho)
  have h0 := hrt.1.1
  have hF' : 304 ≤ S := hF
  rintro (h | h | h | h)
  · exact h1.2 h
  · rw [below_iff hrt.1 hF, fr_toNat hrt.1 hF ho] at h
    have : fsz = 304 := rfl
    omega
  · exact h
  · have h2 := h1.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at h2
    cases h2

/-- The result's bytes are the function's. -/
theorem Entry.own_out (he : Entry E rt S σ0 m0) (hF : fsz ≤ S) : Own σ0 S fsz NoX m0 (reg m0 .rdi, 72) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := he.out
  have hro : ∀ i < 72, RoByte E σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨h1 i hi, h3 _ ⟨_, List.mem_singleton_self _, inRange_add hi⟩, ErrNew.not_scr_of_apart he.rt.1 h2 h5 hi,
      .inl fun d ↦ (he.outE d _ (inRange_add hi)).1⟩
  exact ⟨Nat.succ_pos 71, h2, fun i hi ↦ ⟨ro_not_out he.rt.1 hF (hro i hi), (hro i hi).2.2.1⟩⟩

theorem Entry.own_stream (he : Entry E rt S σ0 m0) (hF : fsz ≤ S) :
    Own σ0 S fsz NoX m0 (reg m0 .rsi, 40) :=
  ⟨Nat.succ_pos 39, he.noWrap, fun i hi ↦ ⟨ro_not_out he.rt.1 hF (he.stream i hi), (he.stream i hi).2.2.1⟩⟩

/-- A constant of the templates' list: its bytes, read only. -/
theorem Entry.const (he : Entry E rt S σ0 m0) {l : Label} {bs : List UInt8} (h : (l, bs) ∈ popTemplates) :
    BytesAt m0.dmem (addrOf l) bs ∧ NoWrap (addrOf l) bs.length ∧
      ∀ i < bs.length, RoByte E σ0 S m0 (addrOf l + BitVec.ofNat 64 i) := by
  obtain ⟨hb, hc⟩ := he.consts _ h
  have hm : Mapped m0.dmem (addrOf l) bs.length := fun j hj ↦ by rw [hb j hj]; rfl
  exact ⟨hb, hc.1, fun i hi ↦ ⟨hm i hi, hc.2.2 i hi, ErrNew.not_scr_of_apart he.rt.1 hc.1 hc.2.1 hi,
    .inl fun d ↦ he.consE d _ ⟨_, List.mem_map_of_mem (List.mem_of_mem_drop h), inRange_add hi⟩⟩⟩

theorem digits_pop : (fmtDigitsLabel, fmtDigits) ∈ popTemplates := by simp [popTemplates, errConsts]

theorem vt_pop : (strWriteVtLabel, strWriteVtBytes) ∈ popTemplates := by simp [popTemplates, errConsts]

end

/-! ## Copies -/

section
variable [Kraken.Labels]

/-- **A byte a leaf copied from region 0.** -/
theorem copy_byte {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) (hwf : env.WFRo) {r j src : Nat}
    {b b0 : BitVec 64} {n n0 : Nat} (hb : env.regions[r]? = some (b, n)) (hb0 : env.regions[0]? = some (b0, n0))
    (hj : j < n) (hs : src < n0) (h : copied Sy.mem r j src = true) :
    d.dmem.get? (b + BitVec.ofNat 64 j) = env.mem0.get? (b0 + BitVec.ofNat 64 src) := by
  rw [hm.mem r b n hb j hj]
  unfold memByte
  unfold copied at h
  split at h
  · rename_i o w t hf
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    rw [hf]
    show some (Sym.byteOf (env.load 0 o w) t) = _
    rw [byteOf_load h1 h2, Env.base_eq hb0, h3]
    have := hwf.mapped 0 b0 n0 hb0 src hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp this
    rw [hx]
    rfl
  · cases h

/-- A word a leaf copied from region 0. -/
theorem copy_word {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) (hwf : env.WFRo) {r j src v : Nat}
    {b b0 : BitVec 64} {n n0 : Nat} (hb : env.regions[r]? = some (b, n)) (hb0 : env.regions[0]? = some (b0, n0))
    (hj : j + 8 ≤ n) (hs : src + 8 ≤ n0) (h : ∀ i < 8, copied Sy.mem r (j + i) (src + i) = true)
    (hw : WordAt env.mem0 (b0 + BitVec.ofNat 64 src) 8 v) : WordAt d.dmem (b + BitVec.ofNat 64 j) 8 v := by
  have e : ∀ i < 8, d.dmem.get? (b + BitVec.ofNat 64 j + BitVec.ofNat 64 i) =
      env.mem0.get? (b0 + BitVec.ofNat 64 src + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add, addr_add]
    exact copy_byte hm hwf hb hb0 (by omega) (by omega) (h i hi)
  refine ⟨fun i hi ↦ by rw [e i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2]
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [e i (List.mem_range.mp hi)]

omit [Kraken.Labels] in
theorem copied16_spec {ws : List Write} {r j src : Nat} (h : copied16 ws r j src = true) {i : Nat} (hi : i < 16) :
    copied ws r (j + i) (src + i) = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

end

/-- A word of a leaf's memory, written or known at the cut. -/
theorem known_word [Host] {env : Env} {Sy : SState} {d : MachineData}
    (hm : Match env Sy d) {r o n : Nat} {b : BitVec 64}
    (hb : env.regions[r]? = some (b, n)) (ho : o + 8 ≤ n) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) (Sy.mem ++ Sy.known) = some (v, i)) :
    WordAt d.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  ProverAsm.Runtime.X64.Reserve.wordAt_at (S' := { Sy with mem := Sy.mem ++ Sy.known }) hm.withKnownMemory hb ho hw

/-! ## The steps -/

section
variable [Host] {k : Nat} {E : RunCfg} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData} {A B : Cut2} {Sy : SState}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- **The message moves with a leaf** that writes the frame. -/
theorem StrP.leaf (he : Entry E rt S σ0 m0) (hF : fsz ≤ S)
    (hA : AtP k m0 σ0 S A (StrP rt S σ0 m0 120) g st) (h0 : A.rs[0]? = some (17, 312))
    (hb : A.born = []) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy [(0, 0, fsz)] = true) (hl : limOk [] A [(0, 0, fsz)] = true)
    (hc : copied16 Sy.mem 0 36 120 = true) (g' : Nat → BitVec 64) : StrP rt S σ0 m0 36 g' st1.data := by
  obtain ⟨hdf, hh, σ1, eb, cap, ptr, hrt, hcap, hptr, h63, heb, hls, hha, hth⟩ := hA.p
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  have hr0 := reg0 hA h0
  refine ⟨hm.df.trans hdf, hh.trans (HoleKept.of_sameOutside hso fun p h ↦ kept_out (fun _ h ↦ h) hA.kept
    (lim_ok he.rt hF hA h0 hb (W := []) (fun _ h ↦ by cases h) hl h).1), σ1, eb, cap, ptr,
    rtIn_leaf he.rt hF (fun _ h ↦ h) hA h0 hb (W := []) (fun _ h ↦ by cases h) hm hw hl hrt,
    copy_word hm hA.wf hr0 hr0 (by decide) (by decide) (fun i hi ↦ copied16_spec hc (by omega)) hcap,
    copy_word hm hA.wf hr0 hr0 (by decide) (by decide) (fun i hi ↦ ?_) hptr, h63, heb, hls,
    fun b hb ↦ ?_, hth⟩
  · have := copied16_spec hc (i := 8 + i) (by omega)
    rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
  · obtain ⟨h1, h2, h3⟩ := hha b hb
    exact ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3⟩

/-- **A leaf that returns the fault.** -/
theorem fault_done (he : Entry E rt S σ0 m0) (hF : fsz ≤ S) {o : Nat} (ho : o + 16 ≤ 312)
    (hA : AtP k m0 σ0 S A (StrP rt S σ0 m0 o) g st) (h0 : A.rs[0]? = some (17, 312))
    (h1 : A.rs[1]? = some (5, 72)) (hb : A.born = []) (hd : A.dirty = [(0, 0, fsz)])
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : st1.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hl : limOk [1] A [(1, 0, 72)] = true) (hok : faultOk A Sy o = true) : Done E rt S σ0 m0 st1 := by
  obtain ⟨hdf, hh, σ1, eb, cap, ptr, hrt, hcap, hptr, h63, heb, hls, hha, hth⟩ := hA.p
  unfold faultOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hex, htag⟩, hc⟩ := hok
  have hw : writesWithin Sy [(1, 0, 72)] = true := by
    simp only [exitOk, Bool.and_eq_true] at hex
    exact hex.2
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  have hr0 := reg0 hA h0
  have hr1 := reg1 hA h1
  have hgot : ∀ r ∈ [1], ∀ q n, (A.regions g)[r]? = some (q, n) → GotApart q n := by
    intro r hr q n hq
    rw [List.mem_singleton] at hr
    subst hr
    have h := hr1.symm.trans hq
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact he.out.2.2.2.1
  have hrt1 := rtIn_leaf he.rt hF (fun _ h ↦ h) hA h0 hb hgot hm hw hl hrt
  obtain ⟨e1, e2, e3, e4⟩ := exitR he.rt hF hA h0 h1 hm hpc hex (by rw [hd]; decide)
  have hhk : HoleKept m0 st1.data := hh.trans (HoleKept.of_sameOutside hso fun p h ↦ kept_out (fun _ h ↦ h) hA.kept
    (lim_ok he.rt hF hA h0 hb hgot hl h).1)
  have hown := he.own_out hF
  have w0 : WordAt st1.data.dmem (reg m0 .rdi) 4 5 := by
    have h := ErrNew.wordAt_wr hm hr1 (o := 0) (n := 4) (v := .lit 5) (by decide) (fun i hi ↦ by
      have := List.all_eq_true.mp htag i (List.mem_range.mpr hi)
      rw [Nat.zero_add]
      exact beq_iff_eq.mp this) (by show 5 % 2 ^ 64 < 256 ^ 4; decide)
    rw [BitVec.add_zero] at h
    exact h
  have w8 := copy_word hm hA.wf hr1 hr0 (j := 8) (src := o) (by decide) (by show o + 8 ≤ 304 + 8; omega)
    (fun i hi ↦ copied16_spec hc (by omega)) hcap
  have w16 := copy_word hm hA.wf hr1 hr0 (j := 16) (src := o + 8) (by decide)
    (by show o + 8 + 8 ≤ 304 + 8; omega) (fun i hi ↦ by
    have := copied16_spec hc (i := 8 + i) (by omega)
    rwa [← Nat.add_assoc, ← Nat.add_assoc] at this) hptr
  refine .inl ⟨e1, e2, fun f hf ↦ ⟨⟨hm.df.trans hdf, σ1, eb, ⟨e3, hrt1.1.1.1, hrt1.1.1.2.1, e4.mono fun p h ↦ ?_,
    fun p hp ↦ ?_, hrt1.1.1.2.2, hth⟩, fun p ⟨r, hr, hp⟩ ho ↦ ?_, by rw [hf]; exact w0,
    ⟨cap, ptr, w8, h63, ?_, heb⟩, hls, fun b hb ↦ ?_⟩, hhk⟩⟩
  · exact h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left fun h ↦ h.elim id False.elim
  · exact (hrt1.2 p hp).imp_right fun h ↦ h.elim .inl fun h ↦ h.elim
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := InRange.offset hp
    exact (hown.2.2 i hi).1 ((hrt1.2 _ ho).elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h))) False.elim)
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact w16
  · obtain ⟨h1, h2, h3⟩ := hha b hb
    exact ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3⟩

/-- **A call of `format_inner`** whose result is the 24 bytes at the frame's `o`. -/
theorem fmt_call (he : Entry E rt S σ0 m0) (hS : Sr + fsz ≤ S) (hE : E.Ok) (hfmt : FormatInnerFn E rt Sr)
    (hA : AtP k m0 σ0 S A (NameP E rt S σ0 m0) g st) (h0 : A.rs[0]? = some (17, 312))
    (hb : A.born = []) (hd0 : A.dirty = [(0, 0, fsz)]) (hm : Match (A.envAt k g st.data) Sy st1.data) {i o : Nat} (ho : o + 24 ≤ 304)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call fmtInnerLabel i)) (hi : B.i = i)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : reg st1.data .rdi = fr m0 o)
    (hw : writesWithin Sy [(0, 0, fsz)] = true) (hl : limOk [] A [(0, 0, fsz)] = true)
    (hok : callOk2 [] [] [] A B B.rs.length Sy [(0, 0, fsz)] [(0, o, o + 24)] [] = true) (hal : B.aliases = [])
    (hbd : B.bounds = [])
    (hcov : (A.dirty ++ [(0, 0, fsz)] ++ [(0, o, o + 24)]).all (covered [] (exOf [] []) A B) = true)
    {ps : List FmtPiece} {args : List FmtArg} {ts : List (List UInt8)}
    (hpre : FmtAt E rt Sr σ0 ps args ts st1.data) (hlen : AnyStop E ∨ (fmtTemplate ps).length + (args.map FmtArg.maxLen).sum ≤ 2 ^ 60) :
    Eventually E.tr (fun st2 ↦ (∃ g', AtP k m0 σ0 S B (StrP rt S σ0 m0 o) g' st2) ∨
      E.Stp st2) st1 := by
  have hF : fsz ≤ S := by omega
  obtain ⟨hdf, hrt, hh, -⟩ := hA.p
  have hs := he.rt.1
  have hr0 := reg0 hA h0
  have hso := hm.sameOutside_within hA.wf hw
  have hk1 := hA.kept.trans (hm.kept_ro hA.wf)
  have hd := rsp_leaf hA h0 hm hrsp
  have hh1 : HoleKept m0 st1.data := hh.trans (HoleKept.of_sameOutside hso fun p h ↦ kept_out (fun _ h ↦ h) hA.kept
    (lim_ok he.rt hF hA h0 hb (W := []) (fun _ h ↦ by cases h) hl h).1)
  have hfs : ∀ {o n : Nat} {q : BitVec 64}, o + n ≤ 304 → InRange (fr m0 o) n q → scratch m0 S q := fun hon hq ↦ by
    obtain ⟨j, hj, rfl⟩ := InRange.offset hq
    have h0 := hs.1
    have hF' : 304 ≤ S := hF
    rw [scratch_iff hs, fr_add, fr_toNat hs hF (by omega)]
    omega
  have hT : Thaw E σ0 Sr st1.data fun q ↦ InRange (reg st1.data .rdi) 24 q ∨ scratchRet st1.data Sr q := by
    refine he.thaw.call ((hA.frame.trans hso).mono fun q hq ↦ ?_) fun q hq ↦ ?_
    · rcases hq with (hq | hq | (hq | hq | hq | hq) | hq) | hq
      · rw [hd0] at hq
        exact .inr (.inl (lim_scratch hs hF hA h0 hq))
      · exact hq.elim
      · exact .inl hq
      · refine .inr (.inl ((scratch_iff hs).mpr ?_))
        rw [below_iff hs hF] at hq
        omega
      · exact hq.elim
      · exact .inr (.inr (.inr hq))
      · exact .inr (.inr (.inr hq))
      · exact .inr (.inl (lim_scratch hs hF hA h0 hq))
    · have hcal : scratchRet st1.data Sr q → scratch m0 S q := fun h ↦ by
        obtain ⟨h1, h2⟩ := ProverAsm.Bus.X64.LayoutTables.rtPre_callee_stack he.rt hS hd h
        rw [scratchRet_iff hs] at h1
        rw [scratch_iff hs]
        have : fsz = 304 := rfl
        have := hs.1
        omega
      rcases hq with hq | hq | (hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl (hcal (scratch_ret hpre.1.1.1 hq)))
      · rw [hrdi] at hq
        exact .inr (.inl (hfs ho hq))
      · exact .inr (.inl (hcal hq))
      · exact (old_of_none hk1 hq).elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h))) False.elim
  have hE24 : Owns E (InRange (reg st1.data .rdi) 24) := fun d q hq ↦ by
    rw [hrdi] at hq
    obtain ⟨j, hj, rfl⟩ := InRange.offset hq
    rw [fr_add]
    exact hE.stk d _ (he.stk _ (fr_scr hs hF (by omega)))
  have hstk : E.OnStk Sr st1.data := fun q hq ↦
    he.stk q (ProverAsm.Bus.X64.LayoutTables.rtPre_callee_stack he.rt hS hd hq).1
  refine Eventually.monoR (call1 (fun _ h ↦ h) hA hb hm hpc (hfmt σ0 ps args ts) ⟨⟨hpre.1, hstk, hE24, hpre.2, hT⟩, hlen.imp_right (FmtShort.of_args hpre.1.2.2.2.2.2.2.2.1)⟩ hi hok hal hbd hcov (P' := StrP rt S σ0 m0 o)
    (fun d2 hq ↦ ?_) fun d2 hq ↦ ?_) fun st2 h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  · obtain ⟨-, σ1, eb, cap, ptr, hpost, -⟩ := hq
    refine ⟨hpost.1.1, fun p hp ↦ hpost.1.2 p fun h ↦ hp (.inl (h.resolve_right id)), hpost.2.2.2.1.mono fun p h ↦ ?_⟩
    rcases h with h | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (ProverAsm.Bus.X64.LayoutTables.rtPre_callee_scratch he.rt hS hd h).1))
    · rw [hrdi, fr_range hs hF (by omega) (by decide)] at h
      have hbt := fr_toNat hs hF (o := 0) (by decide)
      have hz : fr m0 0 = rspOf m0 - BitVec.ofNat 64 fsz := BitVec.add_zero _
      rw [hz] at hbt
      exact .inl ⟨_, List.mem_singleton_self _, _, _, hr0, by dsimp only; omega, by dsimp only; omega⟩
    · exact .inr (out_of_old (fun _ h ↦ h) (old_of_none hk1 h))
  · obtain ⟨hdf2, σ1, eb, cap, ptr, hpost, hno, ⟨w0, w8, -, -, h63, -, -⟩, heb, hlv, hhd, hhk⟩ := hq
    rw [hrdi] at w0 w8
    have hown : ∀ p, σ1.own p → σ0.own p ∨ Unm m0 p ∨ NoX p := fun p hp ↦ by
      rcases hpost.2.2.2.2.1 p hp with h | h | h
      · exact .inl h
      · exact old_of_none hk1 h
      · exact absurd hp (hno p h)
    refine ⟨hdf2, hh1.trans hhk, σ1, eb, cap, ptr.toNat, ⟨⟨hpost.rtAt, hpost.threads⟩, hown⟩, w0, ?_,
      h63, ?_, fun b ↦ ?_, fun b hb ↦ ?_, hpost.threads⟩
    · rw [← fr_add]
      exact w8
    · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact heb
    · rw [hlv, List.mem_append]
      exact ⟨fun h ↦ h.elim .inr fun h ↦ .inl ⟨h, List.not_mem_nil⟩, fun h ↦ h.elim (fun h ↦ .inr h.1) .inl⟩
    · obtain ⟨h1, h2, h3⟩ := hhd b hb
      refine ⟨h1, h2, fun i hi ↦ ?_⟩
      have h4 : σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) :=
        (h3 i hi).1.elim .inl fun h ↦ h.elim (fun h ↦ (old_of_none hk1 h).imp_right fun h ↦ h.resolve_right id) False.elim
      exact ⟨h4.imp_right .inl, (h3 i hi).2.1,
        own_off he.rt (Y := NoX) (fun _ h ↦ h.elim) (h4.imp_right .inl)⟩

end

end

end ProverX64V3Clmul.Execute.PopFail
