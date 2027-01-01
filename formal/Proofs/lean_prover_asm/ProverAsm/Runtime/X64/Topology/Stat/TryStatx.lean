module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Stat.Kit
public meta import ProverAsm.Runtime.X64.Topology.Stat.State
public import Bridge.ProverX64V3Clmul.Code.Runtime.TryStatx
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.TryStatx
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `try_statx` meets its contract

It calls `statx`, or the system call where the C library has no `statx`, on 256 bytes of its frame, and fills the result
from them. After an error it asks once whether the kernel has the call, with a null path and a null buffer. It keeps
what it found in `STATX_SAVED_STATE`; its value does not matter here.

## The walks

The frame is 304 bytes. The cuts are the calls' returns, `34` and `112`, `116`, `148` and `160`, and the two ways to
make each call: `27` and `105`, `142` and `151`.
-/

namespace ProverAsm.Runtime.Topo.Stat.TryStatx

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Spawn (Fn frm Wr ptr_frm frm_top wins_nil leaf_same)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.TryStatx (code jumpTargets)

@[expose] public section

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 296), (.rbx, .ptr 1 0)]

/-- The registers after the question whether the kernel has the call. -/
def body2 : List (Reg64 × Sym) := body ++ [(.r12, .label hrkOsTable), (.r14, .ptr 17 0)]

/-- The code's test of `statx`'s address. -/
def sx0 : SBool := .cmp .eq .W64 (.var 0) (.lit 0)

/-- The buffer's word at `88` of the frame is at a multiple of `16`. -/
def al : List (Sym × Nat) := [alignFactAt 0 88 16]

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [27, 105] 0 (stS 304 [176] [] [(.rsp, .ptr 0 304), (.rdi, .ptr 1 0)])
sym_walk w27 := run code jumpTargets [] 27 (stS 304 [176] [] body)
sym_walk w105 := run code jumpTargets [] 105 (stS 304 [176] [] body)
sym_walk w34 := run code jumpTargets [] 34 (stS 304 [176] [] body al)
sym_walk w112 := run code jumpTargets [] 112 (stS 304 [176] [] body al)
sym_walk w116 := run code jumpTargets [142, 151] 116 (stS 304 [176] [] (body ++ [(.rax, .ptr 17 0)]) [] [] true)
sym_walk w142 := run code jumpTargets [] 142 (stS 304 [176] [] body)
sym_walk w151 := run code jumpTargets [] 151 (stS 304 [176] [] body)
sym_walk w148 := run code jumpTargets [] 148 (stS 304 [176] [] body2 [] [] true)
sym_walk w160 := run code jumpTargets [] 160 (stS 304 [176] [] body2 [] [] true)

@[expose] public section

/-- The result. -/
abbrev ou (m0 : MachineData) : Option Blk := some (reg m0 .rdi, 176)

/-- The pushed registers, and the callee-saved one the code leaves alone. -/
def pu : List (Reg64 × Nat) := [(.rbx, 264), (.r12, 272), (.r14, 280), (.r15, 288), (.rbp, 296)]
@[inherit_doc pu]
def cs : List Reg64 := [.r13]

/-- What the registers hold through the body. -/
def kr0 (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.rbp, frm 304 m0 + BitVec.ofNat 64 296), (.rbx, reg m0 .rdi)]

/-- **A state of the body.** -/
abbrev M [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (d : Nat) (σ : RtState)
    (kr : List (Reg64 × BitVec 64)) (m : MachineData) : Prop :=
  Md rt S 304 σ0 [] (wsF (ou m0)) σ0.live m0 pu cs d σ [] kr m

/-- The contract's precondition. -/
structure Entry [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData) :
    Prop where
  io : IoOk rt S σ0 tb [] m0
  out : OutN σ0 S tb m0 (reg m0 .rdi) 176
  path : CStrAt σ0 S m0 (reg m0 .rdx)

/-- The result's words. -/
def Res [Host] (d : DataMem) (a : BitVec 64) : Prop :=
  WordAt d a 8 (2 ^ 64 - 1) ∨ WordAt d a 8 1 ∨
    (WordAt d a 8 2 ∧ ∃ v, OsErr d v ∧ WordAt d (a + 8#64) 8 v.toNat)

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ',
    Eff rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 176 p ∨ IoG p) [] [] m0 st.data ∧
      Res st.data.dmem (reg m0 .rdi)) ∨ TopoOut st

/-- The path, at a state of the body. -/
def Path (S : Nat) (σ0 : RtState) (m0 m : MachineData) : Prop :=
  ∃ n, CallerBytes σ0 S m0 (reg m0 .rdx) (n + 1) ∧ m.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 n) = some 0

end

public section

section
variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {tb : BitVec 64} {m0 m m1 : MachineData}
  {kr : List (Reg64 × BitVec 64)} {ret a b : BitVec 64} {e : Option (BitVec 64)}

theorem Entry.fn (he : Entry rt S σ0 tb m0) (hS : 304 ≤ S) : Fn rt S 304 σ0 [] (wsF (ou m0)) rsI m0 :=
  io_fn he.io (fun o ho ↦ by
    cases ho
    exact ⟨he.out, Nat.zero_lt_succ _⟩) hS

/-- The body's registers, as a walk has them. -/
theorem body_ok (hM : M rt S σ0 m0 8 σ (kr0 m0 ++ kr) m) :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (EI 304 (ou m0) none e m0 a b ret m)) body :=
  ⟨hM.rsp.trans (ptr_frm 8).symm, hM.kr.1.trans (ptr_frm 296).symm, hM.kr.2.1.trans (BitVec.add_zero _).symm, trivial⟩

/-- The frame's alignment. -/
theorem al_ok (hf : Fn rt S 304 σ0 [] (wsF (ou m0)) rsI m0) :
    AllOf (fun q ↦ (q.1.eval (EI 304 (ou m0) none e m0 a b ret m)).toNat < q.2) al := by
  refine ⟨?_, trivial⟩
  have h1 := hf.ok.1.2.2
  have h2 := hf.frm_at (o := 88) (by decide)
  have h3 : ((alignFactAt 0 88 16).1.eval (EI 304 (ou m0) none e m0 a b ret m)) =
      (frm 304 m0 + BitVec.ofNat 64 88) &&& BitVec.ofNat 64 15 := by
    show BinOp.apply .and .W64 ((Sym.ptr 0 ((88 : Nat) : Int)).eval (EI 304 (ou m0) none e m0 a b ret m))
      (BitVec.ofNat 64 15) = _
    rw [ptr_frm 88]
    simp only [BinOp.apply, low_W64, ext_W64]
  have h4 := hf.pre.1.1
  have h5 := hf.hF
  show ((alignFactAt 0 88 16).1.eval (EI 304 (ou m0) none e m0 a b ret m)).toNat < 1
  rw [h3, BitVec.toNat_and, h2, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- An error's words. -/
theorem res_err {d : DataMem} {v : BitVec 64} (h0 : WordAt d a 8 2) (h8 : WordAt d (a + 8#64) 8 v.toNat)
    (hv : v.toNat % 4 = 2) (ho : WordAt d osF 8 osT.toNat) : Res d a := .inr (.inr ⟨h0, v, ⟨hv, ho⟩, h8⟩)

/-- The path at a call. -/
theorem Path.at_call (h : Path S σ0 m0 m) (hf : Fn rt S 304 σ0 [] (wsF (ou m0)) rsI m0)
    (hM : M rt S σ0 m0 0 σ kr m) (hS : 304 + S0 ≤ S) : CStrAt σ S0 m (reg m0 .rdx) :=
  let ⟨n, h1, h2⟩ := h
  ⟨n, hM.body.callerBytes hf.pre (hM.rsp.trans (BitVec.add_zero _)) hS h1 fun _ _ ↦ not_inBlks_nil, h2⟩

/-- The path through a walk that writes the frame only. -/
theorem Path.walk (h : Path S σ0 m0 m) (hf : Fn rt S 304 σ0 [] (wsF (ou m0)) rsI m0) {hi : Nat} (hh : hi ≤ 304)
    (hs : SameOutside m.dmem m1.dmem (InLim (EL 304 (ou m0) none m0 a b ret m) [(0, 0, hi)])) : Path S σ0 m0 m1 :=
  let ⟨n, h1, h2⟩ := h
  ⟨n, h1, (frm_same hf hh hs (h1.2.2 n (Nat.lt_succ_self n)).2).trans h2⟩

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {m0 m : MachineData}
  {kr : List (Reg64 × BitVec 64)} {ret a b c : BitVec 64} {e : Option (BitVec 64)} {st : MachineState}

/-- **A return leaf.** -/
theorem ret_leaf (hf : Fn rt S 304 σ0 [] (wsF (ou m0)) rsI m0) {d : Nat} (hM : M rt S σ0 m0 d σ kr m) {Sy : SState}
    (hm : Match (EI 304 (ou m0) none e m0 a b ret m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ [] st.data)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 304 8).eval (EI 304 (ou m0) none e m0 a b ret m)))
    (hd : Sy.reg .rsp = some (.ptr 0 312)) (hpo : HashSet.poppedOk pu Sy = true) (hc : HashSet.keepsAll cs Sy = true)
    (hr : Res st.data.dmem (reg m0 .rdi)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  obtain ⟨h1, h2, h3⟩ := hM.retn hf hm hB (.refl _) (.refl _) (fun p hp ↦ ws_out hp) hpc hd hpo hc
    (by decide +kernel)
  exact .done _ (.inl ⟨h1, h2, σ, h3, hr⟩)

/-- **After the question whether the kernel has the call** (`148`; `160` is the same code). -/
theorem probe {i : Nat} (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 tb m0) (hS : 304 ≤ S)
    (hi : run code jumpTargets [] i (stS 304 [176] [] body2 [] [] true) =
      run code jumpTargets [] 148 (stS 304 [176] [] body2 [] [] true)) (hpc : st.pc = Host.addrOf (k + i))
    (hM : M rt S σ0 m0 8 σ (kr0 m0 ++ [(.r12, osT), (.r14, c), (.r15, b)]) st.data) (hb4 : b.toNat % 4 = 2)
    (hc : ErrCell σ0 [] m0 [] st.data c) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := he.fn hS
  have hos : Mapped st.data.dmem osF 8 := fun i hi ↦ hM.body.kept _ (not_zone (io_ws he.io).1.1 (fun _ _ ↦ not_inBlks_nil) i hi) ((io_ws he.io).1.1.1 i hi)
  obtain ⟨-, -, r12, r14, r15, -⟩ := hM.kr
  obtain ⟨b1, b2, b3, -⟩ := body_ok (e := some c) (a := 0) (b := 0) (ret := (Host.addrOf (k + 0)).toBitVec) hM
  refine walkI he.io hf hp hM.body none wins_nil (some c) (fun x hx ↦ by cases hx; exact hc) 0 0 0 (hi.trans w148) hpc
    rfl ⟨b1, b2, b3, r12, r14.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    [(0, 0, 8), (1, 0, 176), (2, 0, 8), (3, 0, 1)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB _ _ ↦ ?_, fun st' hh hB _ _ ↦ ?_, fun st' hh hB _ _ ↦ ?_, fun st' hh hB _ _ ↦ ?_,
      fun st' hh hB _ _ ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (.inl (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel)))
  · refine ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (res_err (v := b) (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel)) ?_ hb4
        (os_word hm (r := 2) rfl hos (.inl (by decide +kernel))))
    exact out_val hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (.reg .r15) (by decide +kernel) r15
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (.inl (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel)))
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (.inl (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel)))
  · refine ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (res_err (v := b) (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel)) ?_ hb4
        (os_word hm (r := 2) rfl hos (.inr ⟨by decide +kernel, cond_of hcd (by decide +kernel)⟩)))
    exact out_val hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (.reg .r15) (by decide +kernel) r15

/-- The frame's part that the calls write: a buffer of 256 bytes at `8`. -/
theorem buf_ok (hf : Fn rt S 304 σ0 [] (wsF (ou m0)) rsI m0) {p : BitVec 64}
    (h : InRange (frm 304 m0 + BitVec.ofNat 64 8) 256 p) :
    (Wr S (wsF (ou m0)) m0 p ∨ InBlks [] p) ∧ ∀ o, 264 ≤ o → o < 312 → p ≠ frm 304 m0 + BitVec.ofNat 64 o :=
  ⟨.inl (hf.frm_wr (by decide) h), fun o h1 h2 he ↦
    hf.frm_off (o := 8) (n := 256) (by decide) (o' := o) h2 (.inr (by omega)) (he ▸ h)⟩

/-- **The C library has `statx`** where the code calls through its slot: it tested the word, and writes no slot. -/
theorem sx_linked (he : Entry rt S σ0 tb m0) (hS : 304 ≤ S) (h0 : sxV m0 ≠ 0#64) {L : List Blk}
    (hB : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ L m) : Linked m "statx" := by
  have hs := (sxV_or he.io).resolve_right h0
  have h := (ro_words he.io (he.fn hS) hB).2.2.2.2.1
  rw [hs, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  exact ⟨h, hs ▸ h0⟩

/-- `statx`'s address, where the code calls through its slot. -/
theorem sx_pc (he : Entry rt S σ0 tb m0) (h0 : sxV m0 ≠ 0#64) (hpc : st.pc = Int64.ofBitVec (sxV m0)) :
    st.pc = Kraken.label! "statx" := by
  rw [hpc, (sxV_or he.io).resolve_right h0]
  exact Int64.ofBitVec_toBitVec _

/-- **The question, through `statx`.** -/
theorem from142 (hp : NativeRustcX64.Placed code k) (hsx : StatxSpec rt S0 c) (he : Entry rt S σ0 tb m0) (hS : 304 + S0 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 142)) (h0 : sxV m0 ≠ 0#64)
    (hM : M rt S σ0 m0 8 σ (kr0 m0 ++ [(.r12, osT), (.r14, c), (.r15, b)]) st.data) (hb4 : b.toNat % 4 = 2)
    (hc : ErrCell σ0 [] m0 [] st.data c) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 304 ≤ S := by omega
  have hf := he.fn hS'
  obtain ⟨-, -, r12, r14, r15, -⟩ := hM.kr
  refine walkI he.io hf hp hM.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 148 w142 hpc rfl (body_ok hM)
    trivial trivial [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs hk ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ (kr0 m0 ++ [(.r12, osT), (.r14, c), (.r15, b)]) st'.data :=
    hM.leaf hf wins_nil hm hB hs ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 264) rfl rfl rfl (by decide +kernel)
      ⟨(hm.regs .rbp (.ptr 0 296) rfl).trans (ptr_frm 296), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
        (hm.regs .r12 (.reg .r12) rfl).trans r12, (hm.regs .r14 (.reg .r14) rfl).trans r14,
        (hm.regs .r15 (.reg .r15) rfl).trans r15, trivial⟩
  have hsi : reg st'.data .rsi = 0 := hm.regs .rsi (.lit 0) rfl
  have h8 : reg st'.data .r8 = 0 := hm.regs .r8 (.lit 0) rfl
  refine CallSpec.go (hsx σ) (sx_pc he h0 hpc'.1)
    ⟨sx_linked he (by omega) h0 hB, (hM1.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)).1, .inr ⟨hsi, h8⟩⟩ (fun _ ↦ .inr)
    fun st2 ⟨h1, h2, ho, hcc⟩ ↦ ?_
  obtain ⟨σ1, ef⟩ := of_once ho
  have hM2 := hM1.call hf ef h2 hS (L' := []) (.refl _) (fun p hp ↦ absurd h8 hp.1) (fun _ _ _ hp ↦ hp.1 h8) (b := 264)
    rfl rfl rfl
  exact probe hp he hS' rfl (h1.trans hpc'.2) hM2 hb4 ⟨hcc (hc.kept hk).1, hc.2⟩

/-- **The question, through `syscall`.** -/
theorem from151 (hp : NativeRustcX64.Placed code k) (hsy : StatxSyscallSpec rt S0 c) (he : Entry rt S σ0 tb m0) (hS : 304 + S0 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 151))
    (hM : M rt S σ0 m0 8 σ (kr0 m0 ++ [(.r12, osT), (.r14, c), (.r15, b)]) st.data) (hb4 : b.toNat % 4 = 2)
    (hc : ErrCell σ0 [] m0 [] st.data c) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 304 ≤ S := by omega
  have hf := he.fn hS'
  obtain ⟨-, -, r12, r14, r15, -⟩ := hM.kr
  refine walkI he.io hf hp hM.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 160 w151 hpc rfl (body_ok hM)
    trivial trivial [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs hk ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ (kr0 m0 ++ [(.r12, osT), (.r14, c), (.r15, b)]) st'.data :=
    hM.leaf hf wins_nil hm hB hs ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 264) rfl rfl rfl (by decide +kernel)
      ⟨(hm.regs .rbp (.ptr 0 296) rfl).trans (ptr_frm 296), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
        (hm.regs .r12 (.reg .r12) rfl).trans r12, (hm.regs .r14 (.reg .r14) rfl).trans r14,
        (hm.regs .r15 (.reg .r15) rfl).trans r15, trivial⟩
  have hdi : (reg st'.data .rdi).toNat = 332 := by
    rw [show reg st'.data .rdi = _ from hm.regs .rdi (.lit 332) rfl]
    rfl
  have hdx : reg st'.data .rdx = 0 := hm.regs .rdx (.lit 0) rfl
  have h9 : reg st'.data .r9 = 0 := hm.regs .r9 (.lit 0) rfl
  refine CallSpec.go (hsys := fun _ ↦ .inr (BitVec.eq_of_toNat_eq hdi)) (hsy σ) hpc'.1
    ⟨(hM1.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)).1, hdi, .inr ⟨hdx, h9⟩⟩ (fun _ ↦ .inr)
    fun st2 ⟨h1, h2, ho, hcc⟩ ↦ ?_
  obtain ⟨σ1, ef⟩ := of_once ho
  have hM2 := hM1.call hf ef h2 hS (L' := []) (.refl _) (fun p hp ↦ absurd h9 hp.1) (fun _ _ _ hp ↦ hp.1 h9) (b := 264)
    rfl rfl rfl
  exact probe hp he hS' (w160.trans w148.symm) (h1.trans hpc'.2) hM2 hb4 ⟨hcc (hc.kept hk).1, hc.2⟩

/-- **After `__errno_location`**: the error, or the question. -/
theorem from116 (hp : NativeRustcX64.Placed code k) (hsx : StatxSpec rt S0 c) (hsy : StatxSyscallSpec rt S0 c) (he : Entry rt S σ0 tb m0)
    (hS : 304 + S0 ≤ S) (hpc : st.pc = Host.addrOf (k + 116)) (hM : M rt S σ0 m0 8 σ (kr0 m0) st.data)
    (hax : reg st.data .rax = c) (hc : ErrCell σ0 [] m0 [] st.data c) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 304 ≤ S := by omega
  have hf := he.fn hS'
  have hos : Mapped st.data.dmem osF 8 := fun i hi ↦ hM.body.kept _ (not_zone (io_ws he.io).1.1 (fun _ _ ↦ not_inBlks_nil) i hi) ((io_ws he.io).1.1.1 i hi)
  obtain ⟨b1, b2, b3, -⟩ := body_ok (kr := []) (e := some c) (a := 0) (b := 0)
    (ret := (Host.addrOf (k + 0)).toBitVec) hM
  refine walkI he.io hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) (some c) (fun x hx ↦ by cases hx; exact hc) 0 0 0 w116 hpc
    rfl ⟨b1, b2, b3, hax.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    [(1, 0, 176), (2, 0, 8)] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB hs hk ↦ ?_, fun st' hh hB hs hk ↦ ?_, fun st' hh hB _ _ ↦ ?_, fun st' hh hB hs hk ↦ ?_,
      fun st' hh hB hs hk ↦ ?_, fun st' hh hB _ _ ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
    dsimp only at hm hcd hpc'
  · refine from151 (b := reg st'.data .r15) (c := c) hp hsy he hS hpc' (hM.leaf hf wins_nil hm hB hs
      ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (b := 264) rfl rfl rfl (by decide +kernel) ⟨(hm.regs .rbp (.ptr 0 296)
        rfl).trans (ptr_frm 296), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _), hm.regs .r12 (.label
        hrkOsTable) rfl, (hm.regs .r14 (.ptr 17 0) rfl).trans (BitVec.add_zero _), rfl, trivial⟩) ?_ (hc.kept hk)
    rw [show reg st'.data .r15 = _ from hm.regs .r15 _ rfl]
    exact os_code
  · refine from142 (b := reg st'.data .r15) (c := c) hp hsx he hS hpc'
      (of_ne (cond_of hcd (c := sx0) (by decide +kernel)))
      (hM.leaf hf wins_nil hm hB hs
      ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (b := 264) rfl rfl rfl (by decide +kernel) ⟨(hm.regs .rbp (.ptr 0 296)
        rfl).trans (ptr_frm 296), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _), hm.regs .r12 (.label
        hrkOsTable) rfl, (hm.regs .r14 (.ptr 17 0) rfl).trans (BitVec.add_zero _), rfl, trivial⟩) ?_ (hc.kept hk)
    rw [show reg st'.data .r15 = _ from hm.regs .r15 _ rfl]
    exact os_code
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (res_err (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel))
        (out_word hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (errOf 17) (by decide +kernel)) os_code
        (os_word hm (r := 2) rfl hos (.inl (by decide +kernel))))
  · refine from151 (b := reg st'.data .r15) (c := c) hp hsy he hS hpc' (hM.leaf hf wins_nil hm hB hs
      ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (b := 264) rfl rfl rfl (by decide +kernel) ⟨(hm.regs .rbp (.ptr 0 296)
        rfl).trans (ptr_frm 296), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _), hm.regs .r12 (.label
        hrkOsTable) rfl, (hm.regs .r14 (.ptr 17 0) rfl).trans (BitVec.add_zero _), rfl, trivial⟩) ?_ (hc.kept hk)
    rw [show reg st'.data .r15 = _ from hm.regs .r15 _ rfl]
    exact os_code
  · refine from142 (b := reg st'.data .r15) (c := c) hp hsx he hS hpc'
      (of_ne (cond_of hcd (c := sx0) (by decide +kernel)))
      (hM.leaf hf wins_nil hm hB hs
      ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (b := 264) rfl rfl rfl (by decide +kernel) ⟨(hm.regs .rbp (.ptr 0 296)
        rfl).trans (ptr_frm 296), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _), hm.regs .r12 (.label
        hrkOsTable) rfl, (hm.regs .r14 (.ptr 17 0) rfl).trans (BitVec.add_zero _), rfl, trivial⟩) ?_ (hc.kept hk)
    rw [show reg st'.data .r15 = _ from hm.regs .r15 _ rfl]
    exact os_code
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (res_err (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel))
        (out_word hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (errOf 17) (by decide +kernel)) os_code
        (os_word hm (r := 2) rfl hos (.inr ⟨by decide +kernel, cond_of hcd (by decide +kernel)⟩)))

/-- **The call of `__errno_location`**, from a state at its leaf. -/
theorem to_errno (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hsx : StatxSpec rt S0 c)
    (hsy : StatxSyscallSpec rt S0 c) (he : Entry rt S σ0 tb m0) (hS : 304 + S0 ≤ S)
    (hpc : st.pc = Kraken.label! "__errno_location") (hra : retOf st.data = Host.addrOf (k + 116))
    (hM : M rt S σ0 m0 0 σ (kr0 m0) st.data) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := he.fn (show 304 ≤ S by omega)
  refine Eventually.bind (errno_call herr hpc (hM.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)).1)
    fun st2 ⟨h1, h2, ef, h3, h4⟩ ↦ ?_
  have hM2 := hM.call hf ef h2 hS (L' := []) (.refl _) (fun _ hp ↦ hp.elim) (fun _ _ _ hp ↦ hp) (b := 264) rfl rfl rfl
  exact from116 hp hsx hsy he hS (h1.trans hra) hM2 h3 (.of_owned hM2.body wins_nil h4)

/-- **After the first call, through `statx`.** -/
theorem from34 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hsx : StatxSpec rt S0 c)
    (hsy : StatxSyscallSpec rt S0 c) (he : Entry rt S σ0 tb m0) (hS : 304 + S0 ≤ S) (hpc : st.pc = Host.addrOf (k + 34))
    (hM : M rt S σ0 m0 8 σ (kr0 m0) st.data) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := he.fn (show 304 ≤ S by omega)
  refine walkI he.io hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 116 w34 hpc rfl
    (body_ok (kr := []) hM) (al_ok hf) trivial [(0, 0, 8), (1, 0, 176), (3, 0, 1)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB hs _ ↦ ?_, fun st' hh hB _ _ ↦ ?_, fun st' hh hB _ _ ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, -, hpc'⟩ := hh <;> dsimp only at hm hpc'
  · exact to_errno hp herr hsx hsy he hS hpc'.1 hpc'.2 (hM.leaf hf wins_nil hm hB hs
      ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (b := 264) rfl rfl rfl (by decide +kernel)
      ⟨(hm.regs .rbp (.ptr 0 296) rfl).trans (ptr_frm 296), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
        trivial⟩)
  all_goals
    exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (.inr (.inl (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel))))

/-- **After the first call, through `syscall`.** -/
theorem from112 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hsx : StatxSpec rt S0 c)
    (hsy : StatxSyscallSpec rt S0 c) (he : Entry rt S σ0 tb m0) (hS : 304 + S0 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 112)) (hM : M rt S σ0 m0 8 σ (kr0 m0) st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := he.fn (show 304 ≤ S by omega)
  refine walkI he.io hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 116 w112 hpc rfl
    (body_ok (kr := []) hM) (al_ok hf) trivial [(0, 0, 8), (1, 0, 176), (3, 0, 1)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB _ _ ↦ ?_, fun st' hh hB _ _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, -, hpc'⟩ := hh <;> dsimp only at hm hpc'
  rotate_left 2
  · exact to_errno hp herr hsx hsy he hS hpc'.1 hpc'.2 (hM.leaf hf wins_nil hm hB hs
      ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (b := 264) rfl rfl rfl (by decide +kernel)
      ⟨(hm.regs .rbp (.ptr 0 296) rfl).trans (ptr_frm 296), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
        trivial⟩)
  all_goals
    exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (.inr (.inl (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel))))

/-- **The first call, through `statx`.** -/
theorem from27 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hsx : StatxSpec rt S0 c)
    (hsy : StatxSyscallSpec rt S0 c) (he : Entry rt S σ0 tb m0) (hS : 304 + S0 ≤ S) (hpc : st.pc = Host.addrOf (k + 27))
    (h0 : sxV m0 ≠ 0#64) (hM : M rt S σ0 m0 8 σ (kr0 m0) st.data) (hdx : reg st.data .rdx = reg m0 .rdx)
    (hpa : Path S σ0 m0 st.data) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := he.fn (show 304 ≤ S by omega)
  refine walkI he.io hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 34 w27 hpc rfl
    (body_ok (kr := []) hM) trivial trivial [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ (kr0 m0) st'.data := hM.leaf hf wins_nil hm hB hs ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 264) rfl
    rfl rfl (by decide +kernel) ⟨(hm.regs .rbp (.ptr 0 296) rfl).trans (ptr_frm 296),
      (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _), trivial⟩
  have hsi : reg st'.data .rsi = reg m0 .rdx := (hm.regs .rsi (.reg .rdx) rfl).trans hdx
  have h8 : reg st'.data .r8 = frm 304 m0 + BitVec.ofNat 64 8 := (hm.regs .r8 (.ptr 0 8) rfl).trans (ptr_frm 8)
  have hbuf := (hf.frm_out hM1.body (hM1.rsp.trans (BitVec.add_zero _)) hS (o := 8) (n := 256) (by decide)
    (by decide)).1
  refine CallSpec.go (hsx σ) (sx_pc he h0 hpc'.1)
    ⟨sx_linked he (by omega) h0 hB, (hM1.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)).1, .inl (by
      rw [hsi, h8]
      exact ⟨(hpa.walk hf (by decide) hs).at_call hf hM1 hS, hbuf⟩)⟩ (fun _ ↦ .inr) fun st2 ⟨h1, h2, ho, hcc⟩ ↦ ?_
  obtain ⟨σ1, ef⟩ := of_once ho
  rw [h8] at ef
  exact from34 hp herr hsx hsy he hS (h1.trans hpc'.2) (hM1.call hf ef h2 hS (L' := []) (.refl _)
    (fun p hp ↦ (buf_ok hf hp.2).1) (fun o o1 o2 hp ↦ (buf_ok hf hp.2).2 o o1 o2 rfl) (b := 264) rfl rfl rfl)

/-- **The first call, through `syscall`.** -/
theorem from105 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hsx : StatxSpec rt S0 c)
    (hsy : StatxSyscallSpec rt S0 c) (he : Entry rt S σ0 tb m0) (hS : 304 + S0 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 105)) (hM : M rt S σ0 m0 8 σ (kr0 m0) st.data)
    (hdx : reg st.data .rdx = reg m0 .rdx) (hpa : Path S σ0 m0 st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := he.fn (show 304 ≤ S by omega)
  refine walkI he.io hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 112 w105 hpc rfl
    (body_ok (kr := []) hM) trivial trivial [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ (kr0 m0) st'.data := hM.leaf hf wins_nil hm hB hs ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 264) rfl
    rfl rfl (by decide +kernel) ⟨(hm.regs .rbp (.ptr 0 296) rfl).trans (ptr_frm 296),
      (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _), trivial⟩
  have hdi : (reg st'.data .rdi).toNat = 332 := by
    rw [show reg st'.data .rdi = _ from hm.regs .rdi (.lit 332) rfl]
    rfl
  have hdx' : reg st'.data .rdx = reg m0 .rdx := (hm.regs .rdx (.reg .rdx) rfl).trans hdx
  have h9 : reg st'.data .r9 = frm 304 m0 + BitVec.ofNat 64 8 := (hm.regs .r9 (.ptr 0 8) rfl).trans (ptr_frm 8)
  have hbuf := (hf.frm_out hM1.body (hM1.rsp.trans (BitVec.add_zero _)) hS (o := 8) (n := 256) (by decide)
    (by decide)).1
  refine CallSpec.go (hsys := fun _ ↦ .inr (BitVec.eq_of_toNat_eq hdi)) (hsy σ) hpc'.1
    ⟨(hM1.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)).1, hdi, .inl (by
      rw [hdx', h9]
      exact ⟨(hpa.walk hf (by decide) hs).at_call hf hM1 hS, hbuf⟩)⟩ (fun _ ↦ .inr) fun st2 ⟨h1, h2, ho, hcc⟩ ↦ ?_
  obtain ⟨σ1, ef⟩ := of_once ho
  rw [h9] at ef
  exact from112 hp herr hsx hsy he hS (h1.trans hpc'.2) (hM1.call hf ef h2 hS (L' := []) (.refl _)
    (fun p hp ↦ (buf_ok hf hp.2).1) (fun o o1 o2 hp ↦ (buf_ok hf hp.2).2 o o1 o2 rfl) (b := 264) rfl rfl rfl)

/-- **`try_statx` meets its contract**, with 304 bytes of stack besides its calls' `S0`. -/
theorem try_statx_spec (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hsx : StatxSpec rt S0 c)
    (hsy : StatxSyscallSpec rt S0 c) (hS : 304 + S0 ≤ S) : TryStatxOsSpec rt S tb := by
  rintro σ0 m0 ⟨h1, h2, h3⟩
  rw [show Kraken.label! tryStatxLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have he : Entry rt S σ0 tb m0 := ⟨h1, h2, h3⟩
  have hf := he.fn (show 304 ≤ S by omega)
  have hB0 : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ0 [] m0 := Body.start hf.pre (.refl _)
  refine walkI (st := ⟨m0, Host.addrOf (k + 0)⟩) he.io hf hp hB0 none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 0 wEntry
    rfl rfl ⟨((ptr_frm 304).trans (frm_top 304 m0)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    [(0, 0, 304), (1, 0, 176)] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
  · have hs2 : SameOutside m0.dmem st'.data.dmem (InLim (EL 304 (ou m0) none m0 0 0 (Host.addrOf (k + 0)).toBitVec m0)
        [(0, 0, 304)]) := lim_off hm (env_wfE hf hB0 wins_nil fun _ hx ↦ nomatch hx) ⟨⟨_, rfl, rfl⟩, trivial⟩
          (by decide +kernel)
    exact from105 hp herr hsx hsy he hS hpc' (Md.start hf hB0 wins_nil h1.1.1.2.1 hm hB hs
      ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ rfl rfl (by decide +kernel) (by decide +kernel)
      ⟨(hm.regs .rbp (.ptr 0 296) rfl).trans (ptr_frm 296), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
        trivial⟩) (hm.regs .rdx (.reg .rdx) rfl) (Path.walk h3 hf (by decide) hs2)
  · have hs2 : SameOutside m0.dmem st'.data.dmem (InLim (EL 304 (ou m0) none m0 0 0 (Host.addrOf (k + 0)).toBitVec m0)
        [(0, 0, 304)]) := lim_off hm (env_wfE hf hB0 wins_nil fun _ hx ↦ nomatch hx) ⟨⟨_, rfl, rfl⟩, trivial⟩
          (by decide +kernel)
    exact from27 hp herr hsx hsy he hS hpc' (of_ne (cond_of hcd (c := sx0) (by decide +kernel)))
      (Md.start hf hB0 wins_nil h1.1.1.2.1 hm hB hs
      ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ rfl rfl (by decide +kernel) (by decide +kernel)
      ⟨(hm.regs .rbp (.ptr 0 296) rfl).trans (ptr_frm 296), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
        trivial⟩) (hm.regs .rdx (.reg .rdx) rfl) (Path.walk h3 hf (by decide) hs2)
  · -- The kernel does not have the call, and the code knows it.
    have h0 : Md rt S 304 σ0 [] (wsF (ou m0)) σ0.live m0 [] [.rbx, .rbp, .r12, .r13, .r14, .r15] 304 σ0 [] [] m0 :=
      Md.at_entry hf hB0 h1.1.1.2.1
    obtain ⟨g1, g2, g3⟩ := h0.retn hf hm hB (.refl _) (.refl _) (fun p hp ↦ ws_out hp) hpc' rfl rfl (by decide +kernel)
      (by decide +kernel)
    exact .done _ (.inl ⟨g1, g2, σ0, g3,
      .inl (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel))⟩)

#guard_axioms try_statx_spec

end

end

end ProverAsm.Runtime.Topo.Stat.TryStatx
