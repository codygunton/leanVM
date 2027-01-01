module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): the `free`s after the run, and the return

- `Gives`, `free_gives`: what `drop_call` asks of a callee, and `free` of a block of the function's;
- `vec_step`: a `Vec`'s drop: the test of its capacity, then `free` of its buffer;
- `end_streams` (2916 to 2922), `end_gpow` (2974 to 3005), `end_plan` (3005 to 3023): the buffers of the streams, of the
  g-power table and of the plan (`at`, the hints' lists, `hint_streams`) given back;
- `once_ret`: the return: the runtime with the blocks `keep` still the function's (the result's and the `Vec`'s), the
  result, the `Vec`, the bytes read and those blocks as at `d1`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (inRange_addr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)

@[expose] public section

/-- The block `b` a `Vec` of capacity `z` owns: none without capacity. -/
def capBlock (z : BitVec 64) (b : Region) : List Region := if z = 0 then [] else [b]

/-- **What `drop_call` asks of a callee** entered in `d`, the runtime at `σ'`: a contract that holds there and
gives back the blocks `fb`. -/
def Gives [Host] (c : Call) (Lr : Others) (l : Label) (σ' : RtState) (fb : List Region) (d : MachineData) : Prop :=
  ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
    Spec (Kraken.label! l) Pc Qc ∧ Pc d ∧ ∀ m', Qc d m' → m'.df = false ∧
      HoleKept d m' ∧ ∃ σ'', RtPostRel Lr.rt c.S σ' σ'' (InBlocks fb) (InBlocks fb) d m' ∧ σ''.live = eraseAll fb σ'.live

/-- `cmpq $0` on a capacity, ghost `j`. -/
def capZero (j : Nat) : SBool := .cmp .eq .W64 (.var j) (.lit 0)

/-- The plan's blocks: `at`'s (`n1` bytes), the hints' lists' (`n2`), `hint_streams`' (`n3`). -/
def planBlk (g0 : Nat → BitVec 64) (n1 n2 n3 : Nat) (keep : List Region) : List Region :=
  capBlock (g0 31) (g0 32, n1) ++ (capBlock (g0 35) (g0 34, n2) ++ (capBlock (g0 69) (g0 70, n3) ++ keep))

/-- `GPow`'s five buffers from the `i`th on (`strides`, the two `Index`es' slots and tags), then the rest. -/
def gpowBlk (g0 : Nat → BitVec 64) (i n1 n2 n3 n4 n5 : Nat) (rest : List Region) : List Region :=
  let r4 := capBlock (g0 226) (g0 227, n5) ++ rest
  let r3 := capBlock (g0 224) (g0 225, n4) ++ r4
  let r2 := capBlock (g0 222) (g0 223, n3) ++ r3
  let r1 := capBlock (g0 220) (g0 221, n2) ++ r2
  match i with
  | 0 => capBlock (g0 218) (g0 219, n1) ++ r1
  | 1 => r1
  | 2 => r2
  | 3 => r3
  | _ => r4

end

public section

theorem capZero_eval [Kraken.Labels] {E : Env} {j : Nat} :
    (capZero j).eval E = decide (E.vars j = 0#64) := by
  simp only [capZero, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr : Others} {bl' : List Region} {g0 : Nat → BitVec 64}
  {d1 : MachineData}

/-- A block the function holds: live, data memory, not wrapping, not null, not empty. -/
theorem RtX.block {σ' : RtState} {bl : List Region} {d : MachineData} (hrt : RtX c X Lr σ' bl d)
    {b : Region} (hb : b ∈ bl) :
    b ∈ σ'.live ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ 0 < b.2 := by
  have hl : b ∈ σ'.live := (hrt.live b).mpr (.inl hb)
  obtain ⟨h1, h2, h3, -, h5, -⟩ := hrt.at'.2.1.2.2 b hl
  exact ⟨hl, h1, h2, h3, h5⟩

/-- **`free` of a block of the function's**, at RDI. -/
theorem free_gives (he : Entry c) (hX : XOff c X R) (hfree : FreeSpec Lr.rt c.S) {σ' : RtState} {b : Region} {bl' : List Region}
    {d : MachineData} (hrt : RtX c X Lr σ' ([b] ++ bl') d) (hpre : RtPre Lr.rt c.S σ' d)
    (hdf : d.df = false) (hrsp : rspOf d = c.fr.base) (hrdi : reg d .rdi = b.1) : Gives c Lr "free" σ' [b] d := by
  obtain ⟨hl, hm, hn, h0, -⟩ := hrt.block (List.mem_append_left _ List.mem_cons_self)
  refine ⟨_, _, hfree σ' b.2, ⟨⟨hpre, .inr ?_⟩, (by have hsp1 : rspOf _ = rspOf c.m0 - BitVec.ofNat 64 frameSize := hrsp; call_rule hdf)⟩, fun m' hq ↦ ?_⟩
  · rw [hrdi]
    exact ⟨hl, hm, hn, fun i hi hs ↦ src_off_stack he hX (hrt.src b (List.mem_append_left _ List.mem_cons_self) i hi)
      (he.ok.scratch_sub hrsp hs)⟩
  · obtain ⟨⟨σ'', hcase, hh⟩, hdf'⟩ := hq
    rw [hrdi] at hcase
    have hG : InRange b.1 b.2 = InBlocks [b] := funext fun a ↦ propext
      ⟨fun h ↦ ⟨b, List.mem_singleton_self _, h⟩, fun ⟨_, hb, h⟩ ↦ by
        obtain rfl := List.mem_singleton.mp hb
        exact h⟩
    rcases hcase with ⟨h, -⟩ | ⟨-, hpost, hlive⟩
    · exact absurd h h0
    · rw [hG] at hpost
      exact ⟨hdf', hh, σ'', hpost, hlive⟩

/-- **A `Vec`'s drop**: `cmpq $0` on its capacity (ghost `z`), then `free` of its buffer (ghost `q`): from its
two leaves to the next cut, the buffer given back. -/
theorem vec_step (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hfree : FreeSpec Lr.rt c.S) {A B : Cut2}
    {p : Nat} (hT : DropA A) (hN : DropB B p) {z q n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X A (PX c X R Lr g0 d1 (capBlock (g0 z) (g0 q, n) ++ bl')) g st) {S0 S1 : SState}
    {cnd : SBool} (hcnd : cnd.eval (A.envAt k g st.data) = decide (g z = 0#64))
    (hk : edgeOk2 [] A B p S0 limE = true ∧ callOk2 [] [] [] A B p S1 limE [] [] = true)
    (hW : writesWithin S0 [(0, 0, 8)] = true ∧ writesWithin S1 [(0, 0, 8)] = true)
    (hr : S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .rdi = some (.var q)) (hz2 : z < 233 := by decide)
    (hq2 : q < 233 := by decide) :
    (∀ st', Match (A.envAt k g st.data) S0 st'.data → cnd.eval (A.envAt k g st.data) = true →
      st'.pc = Host.addrOf (k + B.i) → AtX k c X B (PX c X R Lr g0 d1 bl') g st') ∧
    ∀ st1, Match (A.envAt k g st.data) S1 st1.data → cnd.eval (A.envAt k g st.data) = false →
      Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i) →
      Eventually (step1 Host.exe) (fun st' ↦ AtX k c X B (PX c X R Lr g0 d1 bl') g st') st1 := by
  have hP : PX c X R Lr g0 d1 (capBlock (g0 z) (g0 q, n) ++ bl') g st.data := hA.p
  refine ⟨fun st' hm hc hpc ↦ ?_, fun st1 hm hc hpc ↦ ?_⟩
  · have hz : g0 z = 0 := (hP.ghosts z hz2).symm.trans (of_decide_eq_true (hcnd.symm.trans hc))
    have e : capBlock (g0 z) (g0 q, n) = [] := by
      unfold capBlock
      rw [ite_eq_left hz]
    rw [e] at hA
    exact drop_edge he hX hT hN hA hm hpc hk.1 hW.1
  · have hz : g0 z ≠ 0 := fun h ↦
      of_decide_eq_false (hcnd.symm.trans hc) ((hP.ghosts z hz2).trans h)
    have e : capBlock (g0 z) (g0 q, n) = [(g0 q, n)] := by
      unfold capBlock
      rw [ite_eq_right hz]
    rw [e] at hA
    have hP1 := PX.leaf he hX hT hA hm hW.2
    exact drop_call he hl hX hT hN (fb := [(g0 q, n)]) hA hm hpc rfl (clim := []) hk.2 hW.2 (by decide) hr.1
      fun _ hrt hpre ↦ free_gives he hX hfree hrt hpre hP1.df (drop_rsp hT.cutX hA hm hr.1) ((hm.regs .rdi _ hr.2).trans (hP.ghosts q hq2))

omit [Host] in
/-- A cut over `rs2`'s regions is one the drops reach. -/
theorem DropA.to {A : Cut2} (h : DropA A) (ha : A.aliases = []) : DropB A 12 where
  rs := ⟨[(52, 32), (156, 16)], h.rs⟩
  len := by rw [h.rs]; decide
  dirty := h.dirty
  aliases := ha
  bounds := .inr ⟨h.bounds, h.rs⟩

omit [Host] in
theorem dropB_ret : DropB ret 10 := ⟨⟨[], rfl⟩, by decide, rfl, rfl, .inl rfl⟩

/-- `streams`' buffer on the `Execution`'s path (2916 to 2922). -/
theorem end_streams (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R)
    (hfree : FreeSpec Lr.rt c.S) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X c2916 (PX c X R Lr g0 d1 (capBlock (g0 180) (g0 181, n) ++ bl')) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2922 (PX c X R Lr g0 d1 bl') g st') st := by
  have a1 : DropA c2916 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2 : DropA c2922 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have s1 := vec_step he hl hX hfree a1 (a2.to rfl) (z := 180) (q := 181) hA (cnd := capZero 180)
    capZero_eval ok_c2916 ⟨lim_gpow.1, lim_gpow.2.1⟩ call_c2916_1
  exact At2.walk hp hA wv2916 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s1.1 st' hm hc.1 hpc), fun st1 ⟨hm, hc, hpc⟩ ↦ s1.2 st1 hm hc.1 hpc,
      trivial⟩

/-- **`GPow`'s five buffers**, on the `Execution`'s path (2974 to 3005), where the paths join. -/
theorem end_gpow (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R)
    (hfree : FreeSpec Lr.rt c.S) {n1 n2 n3 n4 n5 : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X c2974 (PX c X R Lr g0 d1 (gpowBlk g0 0 n1 n2 n3 n4 n5 bl')) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c3005 (PX c X R Lr g0 d1 bl') g st') st := by
  have a2974 : DropA c2974 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2980 : DropA c2980 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2986 : DropA c2986 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2992 : DropA c2992 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2998 : DropA c2998 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a3005 : DropA c3005 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := lim_gpow
  have s1 := vec_step he hl hX hfree a2974 (a2980.to rfl) (z := 218) (q := 219) hA
    (cnd := capZero 218) capZero_eval ok_c2974 ⟨w1, w2⟩ call_c2974_1
  have e1 : Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2980 (PX c X R Lr g0 d1 (gpowBlk g0 1 n1 n2 n3 n4 n5
      bl')) g st') st :=
    At2.walk hp hA wv2974 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s1.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s1.2 st1 hm hc.1 hpc, trivial⟩
  refine e1.bind fun st2 hA2 ↦ ?_
  have s2 := vec_step he hl hX hfree a2980 (a2986.to rfl) (z := 220) (q := 221) hA2
    (cnd := capZero 220) capZero_eval ok_c2980 ⟨w3, w4⟩ call_c2980_1
  have e2 : Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2986 (PX c X R Lr g0 d1 (gpowBlk g0 2 n1 n2 n3 n4 n5
      bl')) g st') st2 :=
    At2.walk hp hA2 wv2980 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s2.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s2.2 st1 hm hc.1 hpc, trivial⟩
  refine e2.bind fun st3 hA3 ↦ ?_
  have s3 := vec_step he hl hX hfree a2986 (a2992.to rfl) (z := 222) (q := 223) hA3
    (cnd := capZero 222) capZero_eval ok_c2986 ⟨w5, w6⟩ call_c2986_1
  have e3 : Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2992 (PX c X R Lr g0 d1 (gpowBlk g0 3 n1 n2 n3 n4 n5
      bl')) g st') st3 :=
    At2.walk hp hA3 wv2986 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s3.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s3.2 st1 hm hc.1 hpc, trivial⟩
  refine e3.bind fun st4 hA4 ↦ ?_
  have s4 := vec_step he hl hX hfree a2992 (a2998.to rfl) (z := 224) (q := 225) hA4
    (cnd := capZero 224) capZero_eval ok_c2992 ⟨w7, w8⟩ call_c2992_1
  have e4 : Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2998 (PX c X R Lr g0 d1 (gpowBlk g0 4 n1 n2 n3 n4 n5
      bl')) g st') st4 :=
    At2.walk hp hA4 wv2992 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s4.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s4.2 st1 hm hc.1 hpc, trivial⟩
  refine e4.bind fun st5 hA5 ↦ ?_
  have s5 := vec_step he hl hX hfree a2998 (a3005.to rfl) (z := 226) (q := 227) hA5
    (cnd := capZero 226) capZero_eval ok_c2998 ⟨w9, w10⟩ call_c2998_1
  exact At2.walk hp hA5 wv2998 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s5.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s5.2 st1 hm hc.1 hpc, trivial⟩

/-- **The plan's drops**, where every path joins (3005 to 3023). -/
theorem end_plan (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R)
    (hfree : FreeSpec Lr.rt c.S) {n1 n2 n3 : Nat} {keep : List Region} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtX k c X c3005 (PX c X R Lr g0 d1 (planBlk g0 n1 n2 n3 keep)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X ret (PX c X R Lr g0 d1 keep) g st') st := by
  have a6 : DropA c3005 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a7 : DropA c3011 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a8 : DropA c3017 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, -, -, -, -, -, w8, w9, w10, w11, w12, w13⟩ := lim_drops
  have s1 := vec_step he hl hX hfree a6 (a7.to rfl) (z := 31) (q := 32) hA
    (cnd := .cmp .eq .W64 (.bin .and .W64 (.var 31) (.var 31)) (.lit 0)) zE ok_c3005 ⟨w8, w9⟩ call_c3005_1
  have e1 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c3011 (PX c X R Lr g0 d1
        (capBlock (g0 35) (g0 34, n2) ++ (capBlock (g0 69) (g0 70, n3) ++ keep))) g st') st :=
    At2.walk hp hA wv3005 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s1.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s1.2 st1 hm hc.1 hpc, trivial⟩
  refine e1.bind fun st2 hA2 ↦ ?_
  have s2 := vec_step he hl hX hfree a7 (a8.to rfl) (z := 35) (q := 34) hA2 (cnd := capZero 35)
    capZero_eval ok_c3011 ⟨w10, w11⟩ call_c3011_1
  have e2 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c3017 (PX c X R Lr g0 d1 (capBlock (g0 69) (g0 70, n3) ++ keep)) g st') st2 :=
    At2.walk hp hA2 wv3011 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s2.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s2.2 st1 hm hc.1 hpc, trivial⟩
  refine e2.bind fun st3 hA3 ↦ ?_
  have s3 := vec_step he hl hX hfree a8 dropB_ret (z := 69) (q := 70) hA3 (cnd := capZero 69)
    capZero_eval ok_c3017 ⟨w12, w13⟩ call_c3017_1
  exact At2.walk hp hA3 wv3017 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s3.1 st' hm hc.1 hpc), fun st1 ⟨hm, hc, hpc⟩ ↦ s3.2 st1 hm hc.1 hpc,
      trivial⟩

/-- **The return** (3023 on): as the contract asks, the blocks `keep` the function's, the result, the `Vec`, the
bytes read and those blocks as in `d1`. -/
theorem once_ret (hp : Placed code k) (he : Entry c) (hX : XOff c X R) {keep : List Region}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtX k c X ret (PX c X R Lr g0 d1 keep) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧
      SavedRel (relX c X) c.m0 st'.data ∧
      SameOutside c.m0.dmem st'.data.dmem (fun a ↦
        (InRange c.fr.base frameSize a ∨ InRange c.res 296 a ∨ InRange c.vec 24 a) ∨ c.fr.Heapish a ∨ (c.fr.Out a ∨ X a) ∨ Unm c.m0 a) ∧
      st'.data.df = false ∧ (∃ σ', RtX c X Lr σ' keep st'.data) ∧
      ∀ a, InRange c.res 296 a ∨ InRange c.vec 24 a ∨ R a ∨ InRegions keep a →
        st'.data.dmem.get? a = d1.dmem.get? a) st := by
  have hP : PX c X R Lr g0 d1 keep g st.data := hA.p
  obtain ⟨σ', hrt⟩ := hP.rt
  have hW : writesWithin wRet.S0 lim0 = true := by
    have h := ok_ret
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  refine At2.walk hp hA wRet ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hm : Match (ret.envAt k g st.data) wRet.S0 st'.data := hm
  obtain ⟨h1, h2, h3, h4⟩ := At2.exit hA hm hpc ok_ret
  have hfr : ∀ a, InLim (ret.envAt k g st.data) lim0 a → scratchRet c.m0 (c.S + frameSize) a := by
    rintro a ⟨q, hq, b, sz, hb, q1, q2⟩
    rw [lim0, List.mem_singleton] at hq
    subst hq
    rw [env_region0 (more := []) (List.append_nil _).symm, Option.some.injEq, Prod.mk.injEq,
      (hA.fixed.base_eq.trans rfl : g 17 = c.fr.base)] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
    refine he.ok.frame_scratch ?_
    show InRange c.fr.base (frameSize + 8) a
    rw [inRange_iff hfn]
    dsimp only at q1 q2
    exact ⟨q1, by omega⟩
  -- the return's dirty ranges
  have hdr : ∀ a, InLim (ret.envAt k g st.data) (ret.dirty ++ lim0) a →
      InRange c.fr.base frameSize a ∨ InRange c.res 296 a ∨ InRange c.vec 24 a := by
    rintro a ⟨q, hq, b, sz, hb, q1, q2⟩
    have hq : q = (0, 0, frameSize) ∨ q = (1, 0, 296) ∨ q = (4, 0, 24) := by
      rcases List.mem_append.mp hq with hq | hq
      · simpa [ret, retD] using hq
      · exact .inl (List.mem_singleton.mp hq)
    have hb' : (ret.regions g)[q.1]? = some (b, sz) := hb
    rcases hq with rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((show some (g 17, frameSize + 8) = _ from hb')))
      have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
      rw [(hA.fixed.base_eq.trans rfl : g 17 = c.fr.base)] at q1 q2
      unfold NoWrap at hfn
      dsimp only at q1 q2
      exact .inl ((inRange_iff (by omega)).mpr (by omega))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((show some (g Reg64.rdi.idx, 296) = _ from hb')))
      have hfn : NoWrap c.res 296 := he.res.2.1
      rw [show g Reg64.rdi.idx = c.res from hA.fixed.regs .rdi] at q1 q2
      unfold NoWrap at hfn
      dsimp only at q1 q2
      exact .inr (.inl ((inRange_iff (by omega)).mpr (by omega)))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((show some (g Reg64.r9.idx, 24) = _ from hb')))
      have hfn : NoWrap c.vec 24 := he.vec.2.1
      rw [show g Reg64.r9.idx = c.vec from hA.fixed.regs .r9] at q1 q2
      unfold NoWrap at hfn
      dsimp only at q1 q2
      exact .inr (.inr ((inRange_iff (by omega)).mpr (by omega)))
  have hs := hm.sameOutside_within hA.wf hW
  have harea : ∀ {b : BitVec 64} {n : Nat}, c.fr.Area b n → ∀ a, InRange b n a →
      ¬InLim (ret.envAt k g st.data) lim0 a := fun {b n} ha a hin ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact not_frame he (more := []) (List.append_nil _).symm (hA.fixed.base_eq.trans rfl) ha hi
  refine .done _ ⟨h1, h2, h3, h4.mono fun a h ↦ h.imp_left (hdr a), hm.df.trans hP.df,
    ⟨σ', hrt.leaf he hX hA.kept (hm.kept_ro hA.wf) hs fun a h ↦ .inl (hfr a h)⟩, fun a ha ↦ (hs a ?_).trans (hP.same a ?_)⟩
  · rcases ha with h | h | h | ⟨b, hb, h⟩
    · exact harea he.res a h
    · exact harea he.vec a h
    · exact fun hl ↦ (hX.read a h).2.1 (hfr a hl)
    · obtain ⟨i, hi, rfl⟩ := inRange_addr h
      exact fun hl ↦ src_off_stack he hX (hrt.src b hb i hi) (hfr _ hl)
  · rcases ha with h | h | h | h
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr h)))
    · exact .inr h

#guard_axioms end_streams
#guard_axioms end_gpow
#guard_axioms end_plan
#guard_axioms once_ret

end

end ProverX64V3Clmul.Execute.ExecOnce
