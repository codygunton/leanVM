module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Stat.Kit
public meta import ProverAsm.Runtime.X64.Topology.Stat.State
public import ProverAsm.Runtime.X64.Topology.Stat.CStrNewScan
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStringNew
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.CStringNew
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.CallRule
import all Kraken.X64.Semantics
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `CString::new` meets its contract

It copies the bytes to a new block with one byte more, looks for a zero byte in the caller's copy (`scan`), and gives
the block to `CString::_from_vec_unchecked`, or back in the error.

## The walks

The frame is 80 bytes. The cuts are the calls' returns, `17`, `24` and `76`, the search (`24` to `70`, `80` or `82`),
and the two stops, `96` and `98`.
-/

namespace ProverAsm.Runtime.Topo.Stat.CStrNew

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Spawn (Fn env Wins LimIn frm Wr ptr_frm frm_top wins_nil got_slot
  apart_got at0 offBlks_nil CStrFromVecSpec cstrFromVecLabel)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.CStringNew (code jumpTargets)

@[expose] public section

/-- What the GOT slots hold. -/
def slots : List Write := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "memcpy"⟩]

/-- A walk's state: the frame, the result, two GOT slots. -/
def cutN (regs : List (Reg64 × Sym)) : SState :=
  { init [88, 32, 8, 8] regs [(gotLabel "malloc", 2), (gotLabel "memcpy", 3)] with known := slots, roRegions := [2, 3] }

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .ptr 1 0)]

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [96] 0 (cutN [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)])
sym_walk w17 := run code jumpTargets [98] 17 (cutN body)
sym_walk w70 := run code jumpTargets [] 70 (cutN body)
sym_walk w76 := run code jumpTargets [] 76 (cutN body)
sym_walk w80 := run code jumpTargets [] 80 (cutN body)
sym_walk w82 := run code jumpTargets [] 82 (cutN body)
sym_walk w96 := run code jumpTargets [] 96 (cutN [(.rsp, .ptr 0 8)])
sym_walk w98 := run code jumpTargets [] 98 (cutN body)

@[expose] public section

/-- The result. -/
abbrev wsN (m0 : MachineData) : List Blk := [(reg m0 .rdi, 32)]

/-- The GOT slots. -/
abbrev rsN [Kraken.Labels] : List Blk := [(gotAddr "malloc", 8), (gotAddr "memcpy", 8)]

/-- The pushed registers. -/
def pu : List (Reg64 × Nat) := [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]

/-- The number of bytes. -/
abbrev len (m0 : MachineData) : Nat := (reg m0 .rdx).toNat

/-- What the registers hold through the body. -/
def kr0 (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.rbp, frm 80 m0 + BitVec.ofNat 64 72), (.rbx, reg m0 .rdi), (.r14, reg m0 .rdx),
    (.r15, reg m0 .rdx + BitVec.ofNat 64 1)]

/-- **A state of the body.** -/
abbrev M [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (d : Nat) (σ : RtState)
    (L : List Blk) (kr : List (Reg64 × BitVec 64)) (m : MachineData) : Prop :=
  Md rt S 80 σ0 [] (wsN m0) σ0.live m0 pu [] d σ L (kr0 m0 ++ kr) m

/-- The contract's precondition. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 [] m0
  out : OutOk σ0 S m0 (reg m0 .rdi) 32
  src : CallerBytes σ0 S m0 (reg m0 .rsi) (len m0)
  big : 23 ≤ len m0
  pool : CallerBytes σ0 S m0 poolA 16
  al : poolA.toNat % 16 = 0

/-- The result's words, for the block `q`. -/
def Res (m0 : MachineData) (q : BitVec 64) (d : DataMem) : Prop :=
  WordAt d (reg m0 .rdi + 8#64) 8 q.toNat ∧
    ((WordAt d (reg m0 .rdi) 8 (2 ^ 64 - 1) ∧ WordAt d (reg m0 .rdi + 16#64) 8 (len m0 + 1) ∧
        d.get? (q + BitVec.ofNat 64 (len m0)) = some 0) ∨ WordAt d (reg m0 .rdi) 8 (len m0 + 1))

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' q,
    Eff rt S σ0 σ' (InRange (reg m0 .rdi) 32) [] [(q, len m0 + 1)] m0 st.data ∧ len m0 + 1 < 2 ^ 63 ∧
      Res m0 q st.data.dmem) ∨ TopoStop st

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {L : List Blk} {m0 m m1 : MachineData}
  {kr : List (Reg64 × BitVec 64)} {ret : BitVec 64}

theorem Entry.fn (he : Entry rt S σ0 m0) (hS : 80 ≤ S) : Fn rt S 80 σ0 [] (wsN m0) rsN m0 where
  ok := he.ok
  hF := hS
  ws := fun w hw ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact ⟨he.out, Nat.zero_lt_succ _, offBlks_nil⟩
  wsA := List.pairwise_singleton _ _
  rs := fun r hr ↦ by
    simp only [rsN, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨(got_slot he.ok (l := "malloc") (by simp [runtimeSyms])).2.1, Nat.zero_lt_succ _, offBlks_nil⟩
    · exact ⟨(got_slot he.ok (l := "memcpy") (by simp [runtimeSyms])).2.1, Nat.zero_lt_succ _, offBlks_nil⟩
  wr := fun w hw r hr ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    simp only [rsN, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      exact apart_got he.out (Nat.zero_lt_succ _) (got_slot he.ok (by simp [runtimeSyms])).2.1 (by simp [runtimeSyms])

/-- **A walk's state.** -/
theorem cutN_ok (he : Entry rt S σ0 m0) (hS : 80 ≤ S) (hB : Body rt σ0 [] (Wr S (wsN m0) m0) σ0.live m0 σ L m)
    {regs : List (Reg64 × Sym)}
    (hr : AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (env 80 (wsN m0) [] rsN m0 (fun _ ↦ 0) ret m)) regs) :
    Match (env 80 (wsN m0) [] rsN m0 (fun _ ↦ 0) ret m) (cutN regs) m := by
  have hf := he.fn hS
  have g1 := hf.rs_word hB (r := (gotAddr "malloc", 8)) (by simp) (o := 0) (by simp)
    (at0 (got_slot he.ok (l := "malloc") (by simp [runtimeSyms])).1)
  have g2 := hf.rs_word hB (r := (gotAddr "memcpy", 8)) (by simp) (o := 0) (by simp)
    (at0 (got_slot he.ok (l := "memcpy") (by simp [runtimeSyms])).1)
  exact Spawn.cut_match (sizes := [88, 32, 8, 8]) (labs := [(gotLabel "malloc", 2), (gotLabel "memcpy", 3)])
    (bounds := []) (aliases := []) (known := slots) (ro := [2, 3]) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ hr
    ⟨rfl, rfl, trivial⟩ trivial trivial ⟨⟨_, _, rfl, rfl, g1⟩, ⟨_, _, rfl, rfl, g2⟩, trivial⟩

/-- The body's registers, as a walk has them. -/
theorem body_ok (hM : M rt S σ0 m0 8 σ L kr m) :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (env 80 (wsN m0) [] rsN m0 (fun _ ↦ 0) ret m)) body :=
  ⟨hM.rsp.trans (ptr_frm 8).symm, hM.kr.1.trans (ptr_frm 72).symm, hM.kr.2.1.trans (BitVec.add_zero _).symm, trivial⟩

/-- The result's bytes are not the runtime's nor in the function's zone. -/
theorem out_zone (he : Entry rt S σ0 m0) (hS : 80 ≤ S) {i : Nat} (hi : i < 32) :
    InBlks (wsN m0) (reg m0 .rdi + BitVec.ofNat 64 i) ∧ ¬ Zone σ0 [] m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  have h : InBlks (wsN m0) (reg m0 .rdi + BitVec.ofNat 64 i) := inBlks_single.mpr (inRange_at he.out.1.2.1 hi)
  exact ⟨h, ((he.fn hS).ws_byte h).2.1⟩

/-- The code's test of the successor's sign fails only for a long path. -/
theorem len_big {E : Env} (h : (SBool.msb .W64 (.bin .add .W64 (.reg .rdx) (.lit 1))).eval E = true)
    (hE : E.regs .rdx = reg m0 .rdx) : 2 ^ 61 ≤ len m0 := by
  have h1 : (reg m0 .rdx + BitVec.ofNat 64 1).msb = true := by
    simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, hE] at h
    exact h
  rw [BitVec.msb_eq_decide] at h1
  have h2 := of_decide_eq_true h1
  have h3 : (reg m0 .rdx + BitVec.ofNat 64 1).toNat ≤ (reg m0 .rdx).toNat + 1 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_le _ _
  show 2 ^ 61 ≤ (reg m0 .rdx).toNat
  omega

/-- **The count** after the code's test of its successor's sign: it does not wrap, for the bytes are off the stack. -/
theorem Entry.len_lt (he : Entry rt S σ0 m0) (hS : 80 ≤ S) {E : Env}
    (h : (SBool.msb .W64 (.bin .add .W64 (.reg .rdx) (.lit 1))).eval E = false) (hE : E.regs .rdx = reg m0 .rdx) :
    len m0 + 1 < 2 ^ 63 := by
  have h1 : (reg m0 .rdx + BitVec.ofNat 64 1).msb = false := by
    simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, hE] at h
    exact h
  rw [BitVec.msb_eq_decide] at h1
  have h2 := of_decide_eq_false h1
  have h3 := he.ok.1.1.1.1
  have h4 := he.ok.1.1.1.2.1
  have h5 := he.src.2.1
  have h6 : len m0 = (reg m0 .rdx).toNat := rfl
  unfold NoWrap at h5
  by_cases h7 : len m0 + 1 < 2 ^ 64
  · rw [toNat_add_of_lt (by omega)] at h2
    omega
  · -- The bytes would hold the return address.
    refine absurd ((scratchRet_iff h3 h4).mpr ?_) (he.src.2.2 ((rspOf m0).toNat - (reg m0 .rsi).toNat) (by omega)).2
    have h8 : (BitVec.ofNat 64 ((rspOf m0).toNat - (reg m0 .rsi).toNat)).toNat =
        (rspOf m0).toNat - (reg m0 .rsi).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [toNat_add_of_lt (by omega)]
    omega

omit [Kraken.Labels] in
/-- The count's successor. -/
theorem len_succ (h : len m0 + 1 < 2 ^ 63) : (reg m0 .rdx + BitVec.ofNat 64 1).toNat = len m0 + 1 := by
  have h1 : (reg m0 .rdx).toNat + 1 < 2 ^ 64 := Nat.lt_trans h (by decide)
  exact toNat_add_of_lt h1

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {L : List Blk} {m0 m : MachineData}
  {kr : List (Reg64 × BitVec 64)} {q : BitVec 64} {st : MachineState}

omit [Host] in
/-- What a walk writes. -/
theorem lim_ok : LimIn ((frm 80 m0, 80) :: (wsN m0 ++ [])) [(0, 0, 8), (1, 0, 32)] :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩

/-- **A return leaf.** -/
theorem ret_leaf (he : Entry rt S σ0 m0) (hS : 80 ≤ S) (hM : M rt S σ0 m0 8 σ [(q, len m0 + 1)] kr m) {Sy : SState}
    (hm : Match (env 80 (wsN m0) [] rsN m0 (fun _ ↦ 0) 0 m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsN m0) m0) σ0.live m0 σ [(q, len m0 + 1)] st.data)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (env 80 (wsN m0) [] rsN m0 (fun _ ↦ 0) 0 m)))
    (hd : Sy.reg .rsp = some (.ptr 0 88)) (hpo : HashSet.poppedOk pu Sy = true) (hn : len m0 + 1 < 2 ^ 63)
    (hr : Res m0 q st.data.dmem) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  obtain ⟨h1, h2, h3⟩ := hM.retn (he.fn hS) hm hB (.refl _) (.refl _) (fun p hp ↦ inBlks_single.mp hp) hpc hd hpo rfl
    (by decide +kernel)
  exact .done _ (.inl ⟨h1, h2, σ, q, h3, hn, hr⟩)

/-- **From `_from_vec_unchecked`'s return.** -/
theorem from76 (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 m0) (hS : 80 ≤ S) (hn : len m0 + 1 < 2 ^ 63)
    (hpc : st.pc = Host.addrOf (k + 76)) (hax : reg st.data .rax = q) (hdx : (reg st.data .rdx).toNat = len m0 + 1)
    (hz : st.data.dmem.get? (q + BitVec.ofNat 64 (len m0)) = some 0)
    (hM : M rt S σ0 m0 8 σ [(q, len m0 + 1)] kr st.data) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine (he.fn hS).step (vars := fun _ ↦ 0) (ret := 0) hp hM.body wins_nil w76 ⟨trivial, trivial⟩ hpc
    (cutN_ok he hS hM.body (body_ok hM)) [(0, 0, 8), (1, 0, 32)] lim_ok (by decide +kernel)
    ⟨fun st' hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have w8 := out_val hm (r := 1) (sz := 32) (o := 8) rfl (by decide) (.reg .rax) (by decide +kernel) hax
  have w16 := out_val hm (r := 1) (sz := 32) (o := 16) (x := reg st.data .rdx) rfl (by decide) (.reg .rdx)
    (by decide +kernel) rfl
  rw [hdx] at w16
  refine ret_leaf he hS hM hm hB hpc' rfl (by decide +kernel) hn ⟨w8, .inl ⟨out_lit hm (r := 1) (sz := 32) rfl
    (by decide) (by decide) (by decide +kernel), w16, ?_⟩⟩
  -- The walk writes nothing in the block.
  have hL : (q, len m0 + 1) ∈ [(q, len m0 + 1)] := List.mem_singleton_self _
  have hnw := (hM.body.at_.2.1.2.2 _ (hM.body.mem_live hL)).2.1
  exact ((he.fn hS).zone_keep (wins_nil (L := [])) lim_ok hs
    (hM.body.zone _ ⟨_, hL, inRange_at hnw (Nat.lt_succ_self _)⟩)
    not_inBlks_nil).trans hz

/-- A call that stops at a failed allocation only. -/
private theorem call_alloc {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {st : MachineState}
    (h : X64.Fmt.SpecOr (step1 Host.exe) AllocStop entry P Q) (hpc : st.pc = entry) (hp : P st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      Q st.data st'.data) ∨ TopoStop st') st :=
  (ProverAsm.Runtime.Spawn.call_orR h hpc hp).mono fun _ h ↦ h.imp_right AllocStop.topo

/-- **No zero byte**: the call of `_from_vec_unchecked`. -/
theorem from70 (hp : NativeRustcX64.Placed code k) (hcs : CStrFromVecSpec rt S0) (he : Entry rt S σ0 m0) (hS : 80 + S0 ≤ S)
    (hn : len m0 + 1 < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 70))
    (hM : M rt S σ0 m0 8 σ [(q, len m0 + 1)] [(.r12, q)] st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 80 ≤ S := by omega
  have hf := he.fn hS'
  obtain ⟨rbp, rbx, r14, r15, r12, -⟩ := hM.kr
  refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 76)).toBitVec) hp hM.body wins_nil w70 ⟨rfl, trivial⟩ hpc
    (cutN_ok he hS' hM.body (body_ok hM)) [(0, 0, 32)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ [(q, len m0 + 1)] [] st'.data := hM.leaf hf wins_nil hm hB hs
    ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 32) rfl rfl rfl rfl ⟨(hm.regs .rbp (.ptr 0 72) rfl).trans (ptr_frm 72),
      (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _), (hm.regs .r14 (.reg .r14) rfl).trans r14,
      (hm.regs .r15 (.reg .r15) rfl).trans r15, trivial⟩
  have hrsp := hM1.rsp.trans (BitVec.add_zero _)
  have hdi : reg st'.data .rdi = frm 80 m0 + BitVec.ofNat 64 8 := (hm.regs .rdi (.ptr 0 8) rfl).trans (ptr_frm 8)
  have wd : ∀ (o : Nat) (r : Reg64) (x : BitVec 64), o + 8 ≤ 88 → reg st.data r = x →
      (∀ i < 8, findWrite 0 (o + i) w70.S0.mem = some (.reg r, i)) →
      WordAt st'.data.dmem (frm 80 m0 + BitVec.ofNat 64 o) 8 x.toNat := fun o r x ho hx hw ↦
    out_val hm (r := 0) (a := frm 80 m0) (sz := 88) rfl ho (.reg r) hw hx
  have v1 := wd 8 .r15 _ (by decide) r15 (by decide +kernel)
  have v2 := wd 16 .r12 _ (by decide) r12 (by decide +kernel)
  have v3 := wd 24 .r14 _ (by decide) r14 (by decide +kernel)
  rw [len_succ hn] at v1
  rw [show 16 = 8 + 8 from rfl, ← addr_add] at v2
  rw [show 24 = 8 + 16 from rfl, ← addr_add] at v3
  have hL0 : bufBlk q (len m0 + 1) = [(q, len m0 + 1)] := ite_eq_right (Nat.succ_ne_zero _)
  have hfo := hf.frm_out hM1.body hrsp hS (o := 8) (n := 24) (by decide) (by decide)
  refine Eventually.bind (call_alloc (hcs σ q (len m0 + 1) (len m0)) hpc'.1 (by
    rw [hdi, hL0]
    exact ⟨hM1.callOk hf hS (by decide) (L' := []) (.refl _), hfo.1.1, hfo.2, ⟨v1, v2, v3, Nat.le_succ _⟩, hn⟩))
    fun st2 h ↦ ?_
  rcases h with ⟨h1, h2, σ1, ef, h3, h4, -⟩ | h
  rotate_left
  · exact .done _ (.inr h)
  rw [hL0] at ef
  exact from76 hp he hS' hn (h1.trans hpc'.2) rfl h3 h4 (hM1.call (kr := kr0 m0) hf ef h2 hS (L' := []) (.refl _)
    (fun _ h ↦ h.elim) (fun _ _ _ h ↦ h) (b := 32) rfl rfl rfl)

/-- **A zero byte found**: the block back in the error. -/
theorem from82 (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 m0) (hS : 80 ≤ S) (hn : len m0 + 1 < 2 ^ 63)
    (hpc : st.pc = Host.addrOf (k + 80) ∨ st.pc = Host.addrOf (k + 82))
    (hM : M rt S σ0 m0 8 σ [(q, len m0 + 1)] [(.r12, q)] st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  obtain ⟨-, -, -, r15, r12, -⟩ := hM.kr
  rcases hpc with hpc | hpc
  · refine (he.fn hS).step (vars := fun _ ↦ 0) (ret := 0) hp hM.body wins_nil w80 ⟨trivial, trivial⟩ hpc
      (cutN_ok he hS hM.body (body_ok hM)) [(0, 0, 8), (1, 0, 32)] lim_ok (by decide +kernel)
      ⟨fun st' hh hB _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    have w0 := out_val0 hm (r := 1) (sz := 32) rfl (by decide) (.reg .r15) (by decide +kernel) r15
    have w8 := out_val hm (r := 1) (sz := 32) (o := 8) rfl (by decide) (.reg .r12) (by decide +kernel) r12
    rw [len_succ hn] at w0
    exact ret_leaf he hS hM hm hB hpc' rfl (by decide +kernel) hn ⟨w8, .inr w0⟩
  · refine (he.fn hS).step (vars := fun _ ↦ 0) (ret := 0) hp hM.body wins_nil w82 ⟨trivial, trivial⟩ hpc
      (cutN_ok he hS hM.body (body_ok hM)) [(0, 0, 8), (1, 0, 32)] lim_ok (by decide +kernel)
      ⟨fun st' hh hB _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    have w0 := out_val0 hm (r := 1) (sz := 32) rfl (by decide) (.reg .r15) (by decide +kernel) r15
    have w8 := out_val hm (r := 1) (sz := 32) (o := 8) rfl (by decide) (.reg .r12) (by decide +kernel) r12
    rw [len_succ hn] at w0
    exact ret_leaf he hS hM hm hB hpc' rfl (by decide +kernel) hn ⟨w8, .inr w0⟩

/-- **From `memcpy`'s return**: the search. -/
theorem from24 (hp : NativeRustcX64.Placed code k) (hcs : CStrFromVecSpec rt S0) (he : Entry rt S σ0 m0) (hS : 80 + S0 ≤ S)
    (hn : len m0 + 1 < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 24))
    (hM : M rt S σ0 m0 8 σ [(q, len m0 + 1)] [(.r12, q), (.r13, reg m0 .rsi)] st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  obtain ⟨rbp, rbx, r14, r15, r12, r13, -⟩ := hM.kr
  have hk := hM.body.kept
  refine Eventually.bind (scan hp (p := reg m0 .rsi) (n := len m0) ⟨congrArg BitVec.toNat r14,
    ⟨fun i hi ↦ hk _ (not_zone he.src (fun _ _ ↦ not_inBlks_nil) i hi) (he.src.1 i hi), he.src.2.1⟩, ⟨fun i hi ↦ hk _ (not_zone he.pool (fun _ _ ↦ not_inBlks_nil) i hi) (he.pool.1 i hi), he.pool.2.1⟩, he.al,
    he.big⟩ r13 hpc) fun st' ⟨hkp, hd⟩ ↦ ?_
  have hM1 : M rt S σ0 m0 8 σ [(q, len m0 + 1)] [(.r12, q)] st'.data := hM.kp hkp rfl rfl
    ⟨(hkp.regs .rbp rfl).trans rbp, (hkp.regs .rbx rfl).trans rbx, (hkp.regs .r14 rfl).trans r14,
      (hkp.regs .r15 rfl).trans r15, (hkp.regs .r12 rfl).trans r12, trivial⟩
  rcases hd with hd | hd
  · exact from70 hp hcs he hS hn hd hM1
  · exact from82 hp he (by omega) hn hd hM1

/-- **From `malloc`'s return**: a stop, or the call of `memcpy`. -/
theorem from17 (hp : NativeRustcX64.Placed code k) (hcpy : MemcpySpec rt S0) (hcs : CStrFromVecSpec rt S0) (he : Entry rt S σ0 m0)
    (hS : 80 + S0 ≤ S) (hn : len m0 + 1 < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 17))
    (hM : M rt S σ0 m0 8 σ (if reg st.data .rax = 0 then [] else [(reg st.data .rax, len m0 + 1)])
      [(.r13, reg m0 .rsi)] st.data) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 80 ≤ S := by omega
  have hf := he.fn hS'
  obtain ⟨rbp, rbx, r14, r15, r13, -⟩ := hM.kr
  refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 24)).toBitVec) hp hM.body wins_nil w17
    ⟨trivial, rfl, trivial⟩ hpc (cutN_ok he hS' hM.body (body_ok hM)) [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
  · -- `handle_error`.
    refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 102)).toBitVec) hp hB wins_nil w98 ⟨rfl, trivial⟩ hpc'
      (cutN_ok he hS' hB ⟨hm.regs .rsp (.ptr 0 8) rfl, hm.regs .rbp (.ptr 0 72) rfl, hm.regs .rbx (.ptr 1 0) rfl,
        trivial⟩) [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st2 hh2 _ _ ↦ ?_, trivial⟩
    exact TopoStop.done (.of_call .pathCopy hp hh2.2.2 (one_ne (hh2.1.regs .rdi (.lit 1) rfl)))
  -- `memcpy`.
  have hrax : reg st.data .rax ≠ 0 := fun h ↦ of_decide_eq_false (eq64.symm.trans hcd.1) (and64.trans h)
  rw [ite_eq_right hrax] at hM hB
  generalize hq : reg st.data .rax = q at hM hB hrax
  have hL : (q, len m0 + 1) ∈ [(q, len m0 + 1)] := List.mem_singleton_self _
  have hM1 : M rt S σ0 m0 0 σ [(q, len m0 + 1)] [(.r12, q), (.r13, reg m0 .rsi)] st'.data := hM.leaf hf wins_nil hm hB
    hs ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 32) rfl rfl rfl rfl ⟨(hm.regs .rbp (.ptr 0 72) rfl).trans (ptr_frm 72),
      (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _), (hm.regs .r14 (.reg .r14) rfl).trans r14,
      (hm.regs .r15 (.reg .r15) rfl).trans r15, (hm.regs .r12 (.reg .rax) rfl).trans hq,
      (hm.regs .r13 (.reg .r13) rfl).trans r13, trivial⟩
  have hrsp := hM1.rsp.trans (BitVec.add_zero _)
  have hdi : reg st'.data .rdi = q := (hm.regs .rdi (.reg .rax) rfl).trans hq
  have hsi : reg st'.data .rsi = reg m0 .rsi := (hm.regs .rsi (.reg .r13) rfl).trans r13
  have hdx : reg st'.data .rdx = reg m0 .rdx := (hm.regs .rdx (.reg .r14) rfl).trans r14
  have hcb := hB.blk hf.pre hf.take_off hrsp hS hL
  have hlt : ∀ {p : BitVec 64}, InRange q (len m0) p → InRange q (len m0 + 1) p := fun h ↦ Nat.lt_succ_of_lt h
  have hcb' : CallerBytes σ S0 st'.data q (len m0) := by
    have := hcb.2.1
    refine ⟨fun i hi ↦ hcb.1 i (by omega), ?_, fun i hi ↦ hcb.2.2 i (by omega)⟩
    unfold NoWrap at this ⊢
    omega
  have hsrc := hB.callerBytes hf.pre hrsp hS he.src fun _ _ ↦ not_inBlks_nil
  have hzn : ∀ p, InRange q (len m0) p → Zone σ0 [] m0 p := fun p hp ↦ hB.zone p ⟨_, hL, hlt hp⟩
  have hga : GotApart q (len m0 + 1) := hB.at_.2.2.2.1 _ (hB.mem_live hL)
  have hbig := he.big
  refine Eventually.bind (memcpy_call (rt := rt) (σ := σ) (n := len m0) hcpy hpc'.1
    (hM1.callOk hf hS (by decide) (tk := []) (L' := [(q, len m0 + 1)]) (.refl _)) (congrArg BitVec.toNat hdx)
    (by rw [hdi]; exact hcb') (by rw [hsi]; exact hsrc) (fun i hi h ↦ ?_) (.inl (by omega))
    (by rw [hdi]; exact fun l hl i hi h ↦ hga l hl i hi (hlt h))) fun st2 ⟨h1, h2, ef⟩ ↦ ?_
  · rw [hdi, hsi] at h
    exact not_zone he.src (fun _ _ ↦ not_inBlks_nil) i hi (hzn _ h)
  rw [hdi] at ef
  exact from24 hp hcs he hS hn (h1.trans hpc'.2) (hM1.call hf ef h2 hS (L' := [(q, len m0 + 1)]) (.refl _)
    (fun p hp ↦ .inr ⟨_, hL, hlt hp⟩) (fun o _ ho h ↦ hf.scr_zone (hf.frm_scr ho) (hzn _ h)) (b := 32) rfl rfl rfl)

/-- **`CString::new` meets its contract**, with 80 bytes of stack besides its calls' `S0`. -/
theorem cstr_new_spec (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hcpy : MemcpySpec rt S0)
    (hcs : CStrFromVecSpec rt S0)
    (hS : 80 + S0 ≤ S) : CStrNewSpec rt S := by
  rintro σ0 m0 ⟨h1, h2, h3, h4, h5, h6⟩
  rw [show Kraken.label! cstrNewLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have he : Entry rt S σ0 m0 := ⟨h1, h2, h3, h4, h5, h6⟩
  have hS' : 80 ≤ S := by omega
  have hf := he.fn hS'
  have hB0 : Body rt σ0 [] (Wr S (wsN m0) m0) σ0.live m0 σ0 [] m0 := Body.start hf.pre (.refl _)
  refine hf.step (vars := fun _ ↦ 0) (st := ⟨m0, Host.addrOf (k + 0)⟩) (ret := (Host.addrOf (k + 17)).toBitVec) hp hB0
    wins_nil wEntry ⟨trivial, rfl, trivial⟩ rfl (cutN_ok he hS' hB0 ⟨((ptr_frm 80).trans (frm_top 80 m0)).symm,
      (BitVec.add_zero _).symm, trivial⟩) [(0, 0, 80)] ⟨⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
  · -- `capacity_overflow`.
    refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 98)).toBitVec) hp hB wins_nil w96 ⟨rfl, trivial⟩ hpc'
      (cutN_ok he hS' hB ⟨hm.regs .rsp (.ptr 0 8) rfl, trivial⟩) [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩
      (by decide +kernel) ⟨fun st2 hh2 hB2 _ ↦ ?_, trivial⟩
    have hbig := len_big (cond_of hcd (c := .msb .W64 (.bin .add .W64 (.reg .rdx) (.lit 1))) (v := true) (by decide +kernel)) rfl
    exact TopoStop.done (.of_call .pathSize hp hh2.2.2 (.of hbig
      (fun i hi ↦ hB2.kept _ (not_zone he.src (fun _ _ h ↦ not_inBlks_nil h) i hi) (he.src.1 i hi)) he.src.2.1))
  -- `malloc`.
  have hn : len m0 + 1 < 2 ^ 63 := he.len_lt hS'
    (cond_of hcd (c := .msb .W64 (.bin .add .W64 (.reg .rdx) (.lit 1))) (v := false) (by decide +kernel)) rfl
  have hM1 : M rt S σ0 m0 0 σ0 [] [(.r13, reg m0 .rsi)] st'.data := Md.start hf hB0 wins_nil h1.1.2.1 hm hB hs
    ⟨⟨_, rfl, rfl⟩, trivial⟩ rfl rfl (by decide +kernel) rfl ⟨(hm.regs .rbp (.ptr 0 72) rfl).trans (ptr_frm 72),
      (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _), hm.regs .r14 (.reg .rdx) rfl,
      hm.regs .r15 (.bin .add .W64 (.reg .rdx) (.lit 1)) rfl, hm.regs .r13 (.reg .rsi) rfl, trivial⟩
  have hdi : (reg st'.data .rdi).toNat = len m0 + 1 := by
    rw [show reg st'.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.reg .rdx) (.lit 1)) rfl]
    exact len_succ hn
  have hok := hM1.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)
  refine Eventually.bind (Spec.apply (hmal σ0) hpc'.1 ⟨hok.1.1, by rw [hdi]; omega, (by call_rule hM1.df)⟩)
    fun st2 ⟨g1, g2, ⟨σ1, ha⟩, g4⟩ ↦ ?_
  rw [hdi] at ha
  have ef := Eff.of_allocated ha g4
  have hM2 := hM1.call hf ef g2 hS (L' := []) (.refl _) (fun _ h ↦ h.elim) (fun _ _ _ h ↦ h) (b := 32) rfl rfl rfl
  rw [List.append_nil] at hM2
  exact from17 hp hcpy hcs he hS hn (g1.trans hpc'.2) hM2

#guard_axioms cstr_new_spec

end

end

end ProverAsm.Runtime.Topo.Stat.CStrNew
