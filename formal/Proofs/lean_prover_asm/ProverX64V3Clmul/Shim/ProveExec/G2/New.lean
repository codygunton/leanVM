module

public import ProverX64V3Clmul.Shim.ProveExec.G2.Drop
public import ProverX64V3Clmul.Shim.ProveExec.G2.Refine
public import ProverAsm.Transcript.X64Tier.AddRoot.Entry
public import NativeProver.Transcript.Bytes
public import ProverAsm.Keccak.X64.ScalarCut
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# G2: `FiatShamirState::new` (B2.7)

`g2_new`: from the join of `committed_size` (`c2950`, `NewIn`), `FiatShamirState::new` writes the ground's tag `0`,
the program's IV and the public input's four low limbs into the lanes of the state at `480(%rsp)` (`stA`), zeros to
the count (`rawFsAt_of`, from the walk's writes `w2950_raw`), and calls `duplex(1344(%rsp), 480(%rsp))`
(`DuplexRawSpec`); on its return the state is the sponge `seeded iv pid` (`NewOut` at `c2982`, through `c2982r`
and `c2982_of_r`: its count and ground, the call's memory results, are `0`).
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open NativeProver.Transcript (groundBytes_none lanesBytes_seedInput length_digestBytes)
open ProverAsm.Runtime.X64.FinishGrow (unm_of_kept word_of_bytes)
open ProverX64V3Clmul.Shim.ProveExec.G0 (Hyp Framed)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Kraken.Labels]

/-- The state at `480(%rsp)`. -/
def stA (m0 : MachineData) : BitVec 64 := base m0 + BitVec.ofNat 64 488

/-- The challenge's slot at `1344(%rsp)`. -/
def outA (m0 : MachineData) : BitVec 64 := base m0 + BitVec.ofNat 64 1352

/-- **The program's IV** (`fiat_shamir_iv`, the 32 bytes at `184` of the program at `p`) is `iv`'s bytes. -/
def IvAt (d : DataMem) (p : BitVec 64) (iv : Digest256) : Prop :=
  ∀ t < 32, d.get? (p + BitVec.ofNat 64 (184 + t)) = some ((digestBytes iv).getD t 0)

/-- **The public input's four low limbs** (at `0`, `8`, `24` and `32` of the two halves at `p`) are `pid`'s bytes,
the words of `public_input_bytes`. -/
def PiAt (d : DataMem) (p : BitVec 64) (pid : Digest256) : Prop :=
  ∀ t < 32, d.get? (p + BitVec.ofNat 64 ([0, 8, 24, 32].getD (t / 8) 0 + t % 8)) = some ((digestBytes pid).getD t 0)

/-- **At the join of `committed_size`**: G2's base facts; the IV and the public input's limbs; the round constants,
apart from the call stack. -/
def NewIn (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (fr : List (BitVec 64 × Nat))
    (R : DataMem → Prop) (σ1 : RtState) (iv pid : Digest256) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d ↦ G2Base rt σ0 S m0 fr R σ1 g d ∧ IvAt d.dmem (g 18) iv ∧ PiAt d.dmem (g 19) pid ∧ RcAt d.dmem ∧
    Commit.X64.OffStack m0 S TranscriptTier.rcAddr rcSize

/-- **After `FiatShamirState::new`**: G2's base facts; the round constants, apart from the call stack; the state at
`480(%rsp)` the sponge `seeded iv pid`. -/
def NewOut (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (fr : List (BitVec 64 × Nat))
    (R : DataMem → Prop) (σ1 : RtState) (iv pid : Digest256) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d ↦ G2Base rt σ0 S m0 fr R σ1 g d ∧ RcAt d.dmem ∧ Commit.X64.OffStack m0 S TranscriptTier.rcAddr rcSize ∧
    FsAt d.dmem (stA m0) (seeded iv pid)

end

/-! ## Bytes -/

/-- A byte of an append, by its index. -/
theorem getD_split (l1 l2 : List UInt8) (i : Nat) :
    (l1 ++ l2).getD i 0 = if i < l1.length then l1.getD i 0 else l2.getD (i - l1.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega)]

/-- A byte of zeros. -/
theorem getD_replicate0 (n i : Nat) : (List.replicate n (0 : UInt8)).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- **A byte of a raw state of the seed**: the tag's zeros, the spare bytes, the IV, the public input, zeros. -/
theorem seed_getD (iv pid : LeanVM.Protocol.Digest256) (spare : List UInt8) (hs : spare.length = 24) (i : Nat)
    (hi : i < 240) :
    (groundBytes none spare ++ lanesBytes (seedInput iv pid) ++ wordBytes (0 : Nat).toUInt64).getD i 0 =
      if i < 8 then 0 else if i < 32 then spare.getD (i - 8) 0 else if i < 64 then (digestBytes iv).getD (i - 32) 0
      else if i < 96 then (digestBytes pid).getD (i - 64) 0 else 0 := by
  rw [NativeProver.Transcript.groundBytes_none, NativeProver.Transcript.lanesBytes_seedInput,
    show wordBytes (0 : Nat).toUInt64 = List.replicate 8 0 from rfl,
    show wordBytes (0 : UInt64) = List.replicate 8 0 from rfl]
  have h1 := NativeProver.Transcript.length_digestBytes iv
  have h2 := NativeProver.Transcript.length_digestBytes pid
  simp only [digestSize] at h1 h2
  simp only [getD_split, List.length_append, List.length_replicate, hs, h1, h2, getD_replicate0]
  by_cases a : i < 8 <;> by_cases b : i < 32 <;> by_cases c : i < 64 <;> by_cases e : i < 96 <;>
    simp only [a, b, c, e, ite_true, ite_false] <;> split_ifs <;> first | omega | rfl

/-- The bytes of `0`. -/
theorem byteOf_zero (t : Nat) : Sym.byteOf (BitVec.ofNat 64 0) t = 0 := by
  simp [Sym.byteOf]

/-- The bytes of a list, by `getD`. -/
theorem bytesAt_of_getD {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ i < bs.length, d.get? (a + BitVec.ofNat 64 i) = some (bs.getD i 0)) : BytesAt d a bs := fun i hi ↦ by
  rw [h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

section
variable [Kraken.Labels]

/-- **The raw state `FiatShamirState::new` writes**: the walk wrote the ground's tag `0`, the IV's and the public
input's words and zeros (`rawW`) into the state `488` bytes into region `0`; it is `RawFsAt` of the seed's lanes,
nothing waiting, the spare bytes as they were. -/
theorem rawFsAt_of {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WFRo)
    {b : BitVec 64} {n : Nat} (hb : env.regions[0]? = some (b, n)) (hn : 728 ≤ n) {iv pid : Digest256}
    (hfw : ∀ j < 240, findWrite 0 (488 + j) S.mem = rawW j)
    (hiv : ∀ t < 32, Sym.byteOf ((Sym.load 1 (184 + t / 8 * 8) 8).eval env) (t % 8) = (digestBytes iv).getD t 0)
    (hpi : ∀ t < 32, Sym.byteOf ((Sym.load 2 ([0, 8, 24, 32].getD (t / 8) 0) 8).eval env) (t % 8) =
      (digestBytes pid).getD t 0) :
    RawFsAt m.dmem (b + BitVec.ofNat 64 488) none (seedInput iv pid) 0 := by
  let spare := (List.range 24).map fun i ↦ (env.mem0.get? (b + BitVec.ofNat 64 (496 + i))).getD 0
  have hsl : spare.length = 24 := by simp [spare]
  have hl : (groundBytes none spare ++ lanesBytes (seedInput iv pid) ++ wordBytes (0 : Nat).toUInt64).length = 240 := by
    rw [NativeProver.Transcript.groundBytes_none, NativeProver.Transcript.lanesBytes_seedInput,
      show wordBytes (0 : Nat).toUInt64 = List.replicate 8 0 from rfl,
      show wordBytes (0 : UInt64) = List.replicate 8 0 from rfl]
    simp [hsl, NativeProver.Transcript.length_digestBytes, digestSize]
  refine ⟨spare, hsl, bytesAt_of_getD fun i hi ↦ ?_⟩
  rw [hl] at hi
  rw [seed_getD iv pid spare hsl i hi, addr_add,
    hm.mem 0 b n hb (488 + i) (by omega)]
  unfold memByte
  rw [hfw i (by omega)]
  unfold rawW
  by_cases a : i < 8
  · simp only [a, ite_true, Sym.eval, byteOf_zero]
  by_cases c : i < 32
  · simp only [a, c, ite_true, ite_false]
    have hmap := hwf.mapped 0 b n hb (488 + i) (by omega)
    simp only [spare]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, show 496 + (i - 8) = 488 + i by omega]
    revert hmap
    cases env.mem0.get? (b + BitVec.ofNat 64 (488 + i)) with
    | none => simp
    | some v => intro _; rfl
  by_cases e : i < 64
  · simp only [a, c, e, ite_true, ite_false]
    have := hiv (i - 32) (by omega)
    rw [show (i - 32) % 8 = i % 8 by omega] at this
    rw [this]
  by_cases f : i < 96
  · simp only [a, c, e, f, ite_true, ite_false]
    have := hpi (i - 64) (by omega)
    rw [show (i - 64) % 8 = i % 8 by omega] at this
    rw [this]
  · simp only [a, c, e, f, ite_false, Sym.eval, byteOf_zero]

end

/-- A state with nothing waiting: its count's word is `0`. -/
theorem word_count {d : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s) (hp : s.pending = []) :
    word d (a + BitVec.ofNat 64 232) = 0#64 := by
  obtain ⟨B, hB, hat⟩ := h
  have hd := NativeProver.Transcript.drop_count hB
  rw [hp] at hd
  have hd' : B.drop 232 = List.replicate 8 0 := by rw [hd]; rfl
  have hl := NativeProver.Transcript.length_stateBytes hB
  apply ProverAsm.Runtime.X64.FinishGrow.word_of_bytes
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hat (232 + i) (by rw [hl]; simp [stateSize]; omega)]
  have : B[232 + i]'(by rw [hl]; simp [stateSize]; omega) = (B.drop 232)[i]'(by simp [hl, stateSize]; omega) := by
    simp
  rw [this]
  simp only [hd', List.getElem_replicate]
  rw [byteOf_zero]

/-- A state with no ground: its tag's word is `0`. -/
theorem word_tag {d : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s) (hg : s.ground = none) :
    word d a = 0#64 := by
  obtain ⟨B, hB, hat⟩ := h
  have ht := NativeProver.Transcript.take_tag hB hg
  have ht' : B.take 8 = List.replicate 8 0 := by rw [ht]; rfl
  have hl := NativeProver.Transcript.length_stateBytes hB
  apply ProverAsm.Runtime.X64.FinishGrow.word_of_bytes
  intro i hi
  rw [hat i (by rw [hl]; simp [stateSize]; omega)]
  have : B[i]'(by rw [hl]; simp [stateSize]; omega) = (B.take 8)[i]'(by simp [hl, stateSize]; omega) := by
    simp
  rw [this]
  simp only [ht', List.getElem_replicate]
  rw [byteOf_zero]

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 σ1 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)} {R : DataMem → Prop} {iv pid : Digest256}

/-- `RegsEnt` reads only the ghosts `18` to `22`. -/
theorem RegsEnt.congr {g g' : Nat → BitVec 64} (h : RegsEnt σ0 S m0 fr g) (he : ∀ j, j < 23 → g' j = g j) :
    RegsEnt σ0 S m0 fr g' := by
  unfold RegsEnt at *
  rw [he 18 (by omega), he 19 (by omega), he 20 (by omega), he 21 (by omega), he 22 (by omega)]
  exact h

/-- **The round constants are off the call's stack.** -/
theorem rc_off (hst : StackOk m0 S) (hrc : Commit.X64.OffStack m0 S TranscriptTier.rcAddr rcSize) {j : Nat}
    (hj : j < rcSize) : ¬scratchRet m0 S (TranscriptTier.rcAddr + BitVec.ofNat 64 j) := fun hs ↦ by
  obtain ⟨hnw, hap⟩ := hrc
  have hlo := ProverAsm.Runtime.X64.FinishGrow.rsp_sub (x := rspOf m0) hst.1
  unfold scratchRet at hs
  rw [inRange_iff (by rw [hlo]; have := hst.1; have := hst.2.1; omega), hlo] at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [hlo] at hap
  have : (TranscriptTier.rcAddr + BitVec.ofNat 64 j).toNat = TranscriptTier.rcAddr.toNat + j :=
    toNat_add_ofNat _ _ (by have : rcSize = 192 := rfl; omega)
  omega

/-- **`FiatShamirState::new`**: from the join of `committed_size` to the state's move. -/
theorem g2_new (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hdup : DuplexRawSpec)
    (hSdup : duplexStack + frameSize ≤ S) (hR : Framed σ0 S m0 fr R) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c2950 (NewIn rt σ0 S m0 fr R σ1 iv pid) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c2982
      (NewOut rt σ0 S m0 fr R σ1 iv pid) g' st2) st := by
  obtain ⟨⟨hregs, hdf, hhole, hRd, hrt⟩, hiv, hpi, hrc, hrcOff⟩ := hA.p
  have h17 := g17 hA
  have he : (c2950.envAt k g st.data).regions = (g 17, frameSize + 8) :: (g 18, 216) :: (g 19, 48) ::
      (g 20, 16) :: (g 21, 8) :: (g 22, 8) :: [] := regions_mk ..
  have he0 : (c2950.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8) := by rw [he, h17]; rfl
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id h.rt
  have hfs : frameSize = 2944 := rfl
  have hb := base_toNat (m0 := m0) (by have := h.hS0; omega)
  have hdS : duplexStack = 296 := rfl
  have hss : stateSize = 240 := rfl
  have hscs : scalarSize = 24 := rfl
  have hfent : ∀ i < frameSize + 8, Ent σ0 S m0 fr (base m0 + BitVec.ofNat 64 i) :=
    fun i hi ↦ ent_frame h.rt h.hS0 h.frStack hi
  have hfstack : ∀ i < frameSize + 8, scratchRet m0 S (base m0 + BitVec.ofNat 64 i) :=
    fun i hi ↦ scratchRet_frame h.rt h.hS0 hi
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w2950 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hrdi, hrsi, hrsp, hok⟩ := w2950_dup
  have hframe : ∀ a, InLim (c2950.envAt k g st.data) limF a → ∃ i < frameSize, a = base m0 + BitVec.ofNat 64 i := by
    rintro a ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [limF, dFrame, List.mem_singleton] at hq
    subst hq
    dsimp only at hbq h1 h2
    rw [he0, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    exact addr_of_range (by omega) h2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf (ProverAsm.Bus.X64.LayoutTables.callOk2_within hok)
  have hW1 : ∀ a, InLim (c2950.envAt k g st.data) limF a → scratchRet m0 S a := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := hframe a ha
    exact hfstack i (by omega)
  have hrsp1 : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (c2950.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq he0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = outA m0 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 1352) hrdi]
    show (c2950.envAt k g st.data).base 0 + BitVec.ofInt 64 1352 = _
    rw [Env.base_eq he0]
    rfl
  have hrsi1 : reg st1.data .rsi = stA m0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 488) hrsi]
    show (c2950.envAt k g st.data).base 0 + BitVec.ofInt 64 488 = _
    rw [Env.base_eq he0]
    rfl
  have hrt1 : RtAt rt σ0 m0 fr σ1 st1.data := rtAt_stack h hrt hso1 hk1 hW1
  -- the raw state
  have hb1 : (c2950.envAt k g st.data).base 1 = g 18 := Env.base_eq (n := 216) (by rw [he]; rfl)
  have hb2 : (c2950.envAt k g st.data).base 2 = g 19 := Env.base_eq (n := 48) (by rw [he]; rfl)
  have hraw : RawFsAt st1.data.dmem (stA m0) none (seedInput iv pid) 0 := by
    unfold stA
    refine rawFsAt_of hm hA.wf he0 (by omega) w2950_raw (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · show Sym.byteOf ((c2950.envAt k g st.data).load 1 _ 8) _ = _
      rw [byteOf_load (Nat.mod_lt _ (by decide)) (by decide), hb1, show 184 + t / 8 * 8 + t % 8 = 184 + t by omega]
      exact congrArg (·.getD 0) (hiv t ht) |>.trans rfl
    · show Sym.byteOf ((c2950.envAt k g st.data).load 2 _ 8) _ = _
      rw [byteOf_load (Nat.mod_lt _ (by decide)) (by decide), hb2]
      exact congrArg (·.getD 0) (hpi t ht) |>.trans rfl
  -- the round constants, kept
  have hrcB : ∀ (d d' : DataMem) (W : BitVec 64 → Prop), SameOutside d d' W → (∀ a, W a → scratchRet m0 S a) →
      RcAt d → RcAt d' := fun d d' W hso hW hrcd i hi ↦ by
    rw [hso _ fun hw ↦ rc_off h.rt.1 hrcOff (by
      have := ProverAsm.Keccak.X64.Scalar.rcBytes_length
      have : rcSize = 192 := rfl
      omega) (hW _ hw)]
    exact hrcd i hi
  have hrc1 : RcAt st1.data.dmem := hrcB _ _ _ hso1 hW1 hrc
  -- the regions `duplex` takes
  have hstA : (stA m0).toNat = (base m0).toNat + 488 := toNat_add_ofNat _ _ (by omega)
  have houtA : (outA m0).toNat = (base m0).toNat + 1352 := toNat_add_ofNat _ _ (by omega)
  have hsbase : (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat = (base m0).toNat - 296 := by
    rw [hrsp1, ProverAsm.Runtime.X64.FinishGrow.rsp_sub (by omega)]
  have hrcnw := hrcOff.1
  have hrcap := hrcOff.2
  unfold Apart at hrcap
  unfold NoWrap at hrcnw
  rw [ProverAsm.Runtime.X64.FinishGrow.rsp_sub hS0] at hrcap
  have hrcS : rcSize = 192 := rfl
  have hPc : DuplexRawPre none (seedInput iv pid) 0 st1.data := by
    refine ⟨hm.df.trans hdf, (rtpre_callee h.rt hSdup h.frStack hrsp1 hk01 hrt1).1, hrc1,
      by rw [hrsi1]; exact hraw, ?_, ?_⟩
    · rw [hrdi1]
      intro i hi
      unfold outA
      rw [addr_add]
      exact hk01 _ (hfent _ (by simp only [scalarSize] at hi; omega)).1
    · rw [hrdi1, hrsi1]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, stackRegion,
          NoWrap, hsbase, hstA, houtA, stateSize, scalarSize]
        omega
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          List.Pairwise.nil, and_true, false_implies, implies_true, stackRegion, Apart, hsbase, hstA, houtA,
          stateSize, scalarSize]
        omega
  -- the callee's footprint: its stack
  let Rc : BitVec 64 → Prop := scratch st1.data duplexStack
  have hRcS : ∀ a, Rc a → scratchRet m0 S a := fun a ha ↦
    scratchRet_callee h.rt hSdup hrsp1 (G0.scratch_ret' ha)
  have hRc : ∀ a, Rc a → Out σ0 S m0 fr a ∨ Unm m0 a := fun a ha ↦ .inl (scratch_out h.rt hSdup hrsp1 ha)
  have hnotRc : ∀ (r : Nat) (b : BitVec 64) (nn : Nat), (c2950.envAt k g st.data).regions[r]? = some (b, nn) →
      ∀ i < nn, ¬Rc (b + BitVec.ofNat 64 i) := fun r b nn hr i hi hrc' ↦
    (regions_ent h hregs h17 he hr i hi).2 (scratch_out h.rt hSdup hrsp1 hrc')
  let Mid : (Nat → BitVec 64) → MachineData → Prop := fun g d ↦
    NewOut rt σ0 S m0 fr R σ1 iv pid g d ∧ g 60 = 0#64 ∧ g 61 = 0#64
  refine Eventually.mono (At2.call (l := duplexSym) hA hm hpc (hdup none (seedInput iv pid) 0) hPc rfl
    (B := c2982r) (H' := NoH) (P' := Mid) (σ := []) (res := []) (resM := [(0, 720, 60), (0, 488, 61)]) (p := 6)
    (lim := limF) (clim := [(0, 488, 728), (0, 1352, 1376)]) (cp := []) (Rc := Rc) hok ?_)
    fun st2 h2 ↦ ⟨_, At2.mapP (c2982_of_r h2 h2.p.2.1 h2.p.2.2) fun hp ↦ hp.1⟩
  rintro st2 ⟨hout, hfs2, hso2, hsv, hdf2⟩
  rw [hrdi1] at hout
  rw [hrsi1] at hfs2
  rw [hrdi1, hrsi1] at hso2
  -- the callee's writes: the state, the challenge, its stack
  have hinState : ∀ a, InRange (stA m0) stateSize a → ∃ i, 488 ≤ i ∧ i < 728 ∧ a = base m0 + BitVec.ofNat 64 i :=
    fun a ha ↦ by
      rw [inRange_iff (by rw [hstA]; simp only [stateSize]; omega), hstA] at ha
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := 728) (by omega) (by omega)
      exact ⟨i, by
        have : (base m0 + BitVec.ofNat 64 i).toNat = (base m0).toNat + i := toNat_add_ofNat _ _ (by omega)
        omega, hi, rfl⟩
  have hinOut : ∀ a, InRange (outA m0) scalarSize a → ∃ i, 1352 ≤ i ∧ i < 1376 ∧ a = base m0 + BitVec.ofNat 64 i :=
    fun a ha ↦ by
      rw [inRange_iff (by rw [houtA]; simp only [scalarSize]; omega), houtA] at ha
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := 1376) (by omega) (by omega)
      exact ⟨i, by
        have : (base m0 + BitVec.ofNat 64 i).toNat = (base m0).toNat + i := toNat_add_ofNat _ _ (by omega)
        omega, hi, rfl⟩
  have hW2 : ∀ a, (InRange (stA m0) stateSize a ∨ InRange (outA m0) scalarSize a ∨ scratch st1.data duplexStack a) →
      scratchRet m0 S a := fun a ha ↦ by
    rcases ha with ha | ha | ha
    · obtain ⟨i, -, hi, rfl⟩ := hinState a ha
      exact hfstack i (by omega)
    · obtain ⟨i, -, hi, rfl⟩ := hinOut a ha
      exact hfstack i (by omega)
    · exact hRcS a ha
  have hinLim : ∀ i, 488 ≤ i → i < 728 ∨ 1352 ≤ i ∧ i < 1376 →
      InLim (c2950.envAt k g st.data) [(0, 488, 728), (0, 1352, 1376)] (base m0 + BitVec.ofNat 64 i) := by
    intro i h1 h2
    have ht : (base m0 + BitVec.ofNat 64 i).toNat = (base m0).toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases h2 with h2 | h2
    · exact ⟨(0, 488, 728), by simp, base m0, frameSize + 8, he0, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0, 1352, 1376), by simp, base m0, frameSize + 8, he0, by dsimp only; omega, by dsimp only; omega⟩
  have hcov := c2950_cov
  refine ⟨⟨hso2.mono fun a ha ↦ ?_, hRc, hnotRc, hsv.2, hsv.1⟩, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    (fun q hq ↦ by cases hq), (fun q hq ↦ bounds0_of (env := c2982r.envAt k (gC [] [] [(0, 720, 60), (0, 488, 61)]
      (c2950.envAt k g st.data) st2.data) st2.data) hA rfl rfl rfl q hq),
    fun a h' ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcov (h'.elim id False.elim)), ?_⟩
  · rcases ha with ha | ha | ha
    · obtain ⟨i, h1, h2, rfl⟩ := hinState a ha
      exact .inl (hinLim i h1 (.inl h2))
    · obtain ⟨i, h1, h2, rfl⟩ := hinOut a ha
      exact .inl (hinLim i (by omega) (.inr ⟨h1, h2⟩))
    · exact .inr (.inl ha)
  -- `Mid` after the call
  have hg : ∀ j, j < 23 → gC [] [] [(0, 720, 60), (0, 488, 61)] (c2950.envAt k g st.data) st2.data j = g j := by
    intro j hj
    have h60 : (60 == j) = false := by simp; omega
    have h61 : (61 == j) = false := by simp; omega
    simp only [gC, List.find?, h60, h61]
    rfl
  have hseed : FsAt st2.data.dmem (stA m0) (seeded iv pid) := hfs2
  refine ⟨⟨⟨hregs.congr hg, hdf2, ?_, ?_, rtAt_stack h hrt1 hso2 hsv.2 hW2⟩, hrcB _ _ _ hso2 hW2 hrc1, hrcOff,
    hseed⟩, ?_, ?_⟩
  · exact hhole.trans ((holeKept_stack h hA.kept hso1 hW1).trans (holeKept_stack h hk01 hso2 hW2))
  · refine hR st.data.dmem st2.data.dmem hRd fun a hent hnf ↦ ?_
    have hnf' : ∀ i < frameSize + 8, a ≠ base m0 + BitVec.ofNat 64 i := fun i hi he' ↦
      hnf (he' ▸ inRange_add hi)
    have e2 : st2.data.dmem.get? a = st1.data.dmem.get? a := hso2 a fun hw ↦ by
      rcases hw with hw | hw | hw
      · obtain ⟨i, -, hi, rfl⟩ := hinState a hw
        exact hnf' i (by omega) rfl
      · obtain ⟨i, -, hi, rfl⟩ := hinOut a hw
        exact hnf' i (by omega) rfl
      · exact hent.2 (scratch_out h.rt hSdup hrsp1 hw)
    have e1 : st1.data.dmem.get? a = st.data.dmem.get? a := hso1 a fun hw ↦ by
      obtain ⟨i, hi, rfl⟩ := hframe a hw
      exact hnf' i (by omega) rfl
    exact e2.trans e1
  · show word st2.data.dmem ((c2950.envAt k g st.data).base 0 + BitVec.ofNat 64 720) = 0#64
    rw [Env.base_eq he0, show base m0 + BitVec.ofNat 64 720 = stA m0 + BitVec.ofNat 64 232 by
      unfold stA; rw [addr_add]]
    exact word_count hseed rfl
  · show word st2.data.dmem ((c2950.envAt k g st.data).base 0 + BitVec.ofNat 64 488) = 0#64
    rw [Env.base_eq he0]
    exact word_tag hseed rfl

end

end

#guard_axioms g2_new

end ProverX64V3Clmul.Shim.ProveExec.G2
