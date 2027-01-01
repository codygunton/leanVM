module

public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.State
public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.PolyRun
public import ProverAsm.Contract.Commit.Room
public import ProverAsm.Transcript.X64Tier.Draw
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Runtime.X64.CallRuleTac
import ProverAsm.Heavy

/-!
# `bind`: its walks and its calls

The function between its calls, each part from the code's walk (checked by the kernel) and `State`'s invariant:

- `push_run` (`0` to `11`): the five pushes and the moves of the arguments;
- `call_walk`: a walk to a call that only writes the return slot; `add_run` (`11` to `14`, `14` to `17`): a call of `add_scalar`;
- `draw_run` (`17` to `30`): no grind's challenge waits, so `duplex` draws one;
- `grow_run` (`181` to `166`): the call of `grow_one`;
- `ret_run` (`166` to the return): the challenge pushed, the registers popped.

The callees' stops are any predicate `Stp`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Bind

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Commit.Room (SpecVia)
open ProverX64V3Clmul.KeccakGkr.ProverBind (code)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get GrowFits)
open ProverAsm.Runtime.X64.GrowOneCopies (f192GrowOneSym)

set_option Elab.async false

@[expose] public section

/-- The registers that `bind` holds its arguments in, and RBP. -/
abbrev heldRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- A walk to a call: region 0 the return slot. -/
def callS : SState := init [8] [(.rsp, .ptr 0 8)]

/-- **The walk from `i` to the call of `l`** that returns at `j`, with `vdi`, `vsi` in RDI, RSI. -/
def callChk (i j : Nat) (l : Label) (vdi vsi : Sym) : Bool :=
  match run code [] [j] i callS with
  | some [⟨_, Sy, .call l' j'⟩] => l' == l && j' == j && Sy.reg .rdi == some vdi && Sy.reg .rsi == some vsi &&
      Sy.reg .rsp == some (.ptr 0 0) && writesWithin Sy [(0, 0, 8)] && heldRegs.all fun r ↦ Sy.reg r == some (.reg r)
  | _ => false

/-- The pushes: region 0 their 48 bytes. -/
def pushChk : Bool :=
  match run code [] [11] 0 (init [48] [(.rsp, .ptr 0 40)]) with
  | some [⟨_, Sy, .at 11⟩] => Sy.reg .rsp == some (.ptr 0 0) && writesWithin Sy [(0, 0, 40)] &&
      [(Reg64.rbx, Reg64.r8), (.r15, .rcx), (.r12, .rdx), (.r13, .rsi), (.r14, .rdi), (.rdx, .rdx), (.rbp, .rbp)].all
        (fun p ↦ Sy.reg p.1 == some (.reg p.2)) && saves.all fun p ↦ wroteAt 0 p.1 8 (.reg p.2) Sy.mem
  | _ => false

/-- `sample`: region 0 the return slot, 1 the `ground`'s tag, which is `0`. -/
def drawS : SState := { init [8, 8] [(.rsp, .ptr 0 8)] [] [] [(.reg .r13, 1, 0)] with known := [⟨1, 0, 8, .lit 0⟩] }

def drawChk : Bool :=
  match run code [(20, 26)] [30] 17 drawS with
  | some [⟨_, Sy, .call l j⟩] => l == duplexSym && j == 30 && Sy.reg .rdi == some (.reg .r14) && Sy.reg .rsi == some (.reg .r13) &&
      Sy.reg .rsp == some (.ptr 0 0) && writesWithin Sy [(0, 0, 8), (1, 0, 8)] && wroteAt 1 0 8 (.lit 0) Sy.mem &&
      heldRegs.all fun r ↦ Sy.reg r == some (.reg r)
  | _ => false

/-- The jump after `grow_one`. -/
def jumpChk : Bool :=
  match run code [(184, 166)] [166] 184 (init [8] [(.rsp, .ptr 0 8)]) with
  | some [⟨_, Sy, .at 166⟩] => writesWithin Sy [] && Sy.reg .rsp == some (.ptr 0 8) && heldRegs.all fun r ↦ Sy.reg r == some (.reg r)
  | _ => false

/-- The push and the return: region 0 the saved registers and the return address, 1 the point's `Vec`, 2 the challenge, 3 the point's next
element. -/
def retS : SState :=
  { init [48, 24, 24, 24] [(.rsp, .ptr 0 0), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)] [] []
      [(.bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r15) (.lit 2))) (.lit 8)), 3, 0)] with
    known := [⟨0, 0, 8, .var 0⟩, ⟨0, 8, 8, .var 1⟩, ⟨0, 16, 8, .var 2⟩, ⟨0, 24, 8, .var 3⟩, ⟨0, 32, 8, .var 4⟩, ⟨0, 40, 8, .var 5⟩] }

/-- The registers at the return. -/
def retRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 48), (.rbx, .var 0), (.r12, .var 1), (.r13, .var 2), (.r14, .var 3), (.r15, .var 4), (.rbp, .reg .rbp)]

def retChk : Bool :=
  match run code [] [] 166 retS with
  | some [⟨_, Sy, .ret a⟩] => a == .var 5 && retRegs.all (fun p ↦ Sy.reg p.1 == some p.2) && writesWithin Sy [(1, 16, 24), (3, 0, 24)] &&
      (List.range 3).all (fun t ↦ wroteAt 3 (8 * t) 8 (.load 2 (8 * t) 8) Sy.mem) &&
      wroteAt 1 16 8 (.bin .add .W64 (.reg .r15) (.lit 1)) Sy.mem
  | _ => false

end

public section

theorem push_ok : pushChk = true := by decide +kernel
theorem add1_ok : callChk 11 14 addScalarSym (.reg .r13) (.bin .add .W64 (.reg .rdx) (.lit 24)) = true := by decide +kernel
theorem add2_ok : callChk 14 17 addScalarSym (.reg .r13) (.bin .add .W64 (.reg .r12) (.lit 48)) = true := by decide +kernel
theorem draw_ok : drawChk = true := by decide +kernel
theorem grow_ok : callChk 181 184 f192GrowOneSym (.reg .rbx) (.reg .rsi) = true := by decide +kernel
theorem ret_ok : retChk = true := by decide +kernel
theorem jump_ok : jumpChk = true := by decide +kernel

theorem callChk_run {i j : Nat} {l : Label} {vdi vsi : Sym} (h : callChk i j l vdi vsi = true) : ∃ cs Sy,
    run code [] [j] i callS = some [⟨cs, Sy, .call l j⟩] ∧ Sy.reg .rdi = some vdi ∧ Sy.reg .rsi = some vsi ∧ Sy.reg .rsp = some (.ptr 0 0) ∧
      writesWithin Sy [(0, 0, 8)] = true ∧ ∀ r ∈ heldRegs, Sy.reg r = some (.reg r) := by
  unfold callChk at h
  split at h
  · rename_i cs Sy l' j' hw
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨cs, Sy, hw, h1, h2, h3, h4, h5⟩
  · cases h

theorem pushChk_run : ∃ cs Sy, run code [] [11] 0 (init [48] [(.rsp, .ptr 0 40)]) = some [⟨cs, Sy, .at 11⟩] ∧ Sy.reg .rsp = some (.ptr 0 0) ∧
    writesWithin Sy [(0, 0, 40)] = true ∧
    (∀ p ∈ [(Reg64.rbx, Reg64.r8), (.r15, .rcx), (.r12, .rdx), (.r13, .rsi), (.r14, .rdi), (.rdx, .rdx), (.rbp, .rbp)],
      Sy.reg p.1 = some (.reg p.2)) ∧ ∀ p ∈ saves, wroteAt 0 p.1 8 (.reg p.2) Sy.mem = true := by
  have h := push_ok
  unfold pushChk at h
  split at h
  · rename_i cs Sy hw
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    exact ⟨cs, Sy, hw, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

theorem drawChk_run : ∃ cs Sy, run code [(20, 26)] [30] 17 drawS = some [⟨cs, Sy, .call duplexSym 30⟩] ∧ Sy.reg .rdi = some (.reg .r14) ∧
    Sy.reg .rsi = some (.reg .r13) ∧ Sy.reg .rsp = some (.ptr 0 0) ∧ writesWithin Sy [(0, 0, 8), (1, 0, 8)] = true ∧
    wroteAt 1 0 8 (.lit 0) Sy.mem = true ∧ ∀ r ∈ heldRegs, Sy.reg r = some (.reg r) := by
  have h := draw_ok
  unfold drawChk at h
  split at h
  · rename_i cs Sy l j hw
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨cs, Sy, hw, h1, h2, h3, h4, h5, h6⟩
  · cases h

theorem jumpChk_run : ∃ cs Sy, run code [(184, 166)] [166] 184 (init [8] [(.rsp, .ptr 0 8)]) = some [⟨cs, Sy, .at 166⟩] ∧ writesWithin Sy [] = true ∧
    Sy.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ heldRegs, Sy.reg r = some (.reg r) := by
  have h := jump_ok
  unfold jumpChk at h
  split at h
  · rename_i cs Sy hw
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact ⟨cs, Sy, hw, h.1.1, h.1.2, h.2⟩
  · cases h

theorem retChk_run : ∃ cs Sy, run code [] [] 166 retS = some [⟨cs, Sy, .ret (.var 5)⟩] ∧ (∀ p ∈ retRegs, Sy.reg p.1 = some p.2) ∧
    writesWithin Sy [(1, 16, 24), (3, 0, 24)] = true ∧ (∀ t < 3, wroteAt 3 (8 * t) 8 (.load 2 (8 * t) 8) Sy.mem = true) ∧
    wroteAt 1 16 8 (.bin .add .W64 (.reg .r15) (.lit 1)) Sy.mem = true := by
  have h := ret_ok
  unfold retChk at h
  split at h
  · rename_i cs Sy a hw
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact ⟨cs, Sy, hw, h1, h2, h3, h4⟩
  · cases h

end

@[expose] public section

/-- **The registers between `bind`'s calls.** -/
structure At (c : Call) (md : MachineData) : Prop where
  rsp : rspOf md = c.base
  df : md.df = false
  rbx : reg md .rbx = c.a.pa
  rbp : reg md .rbp = reg c.m .rbp
  r12 : reg md .r12 = c.a.cf
  r13 : reg md .r13 = c.a.ps
  r14 : reg md .r14 = c.a.out

end

public section

variable [Host] {c : Call} {k : Nat} {sp : Sponge} {pf : List UInt8} {pv hq : VecHdr} {pts : List E} {σ : RtState} {Stp : MachineState → Prop}

omit [Host] in
theorem At.of_held {md md' : MachineData} (A : At c md) (hr : rspOf md' = rspOf md) (hd : md'.df = false)
    (h : ∀ r ∈ heldRegs, reg md' r = reg md r) : At c md' :=
  ⟨hr.trans A.rsp, hd, (h .rbx (by simp)).trans A.rbx, (h .rbp (by simp)).trans A.rbp, (h .r12 (by simp)).trans A.r12,
    (h .r13 (by simp)).trans A.r13, (h .r14 (by simp)).trans A.r14⟩

omit [Host] in
/-- One region's environment is well-formed. -/
theorem wf_one {m : MachineData} {a ret : BitVec 64} {n : Nat} {vars : Nat → BitVec 64} (hM : Mapped m.dmem a n) (hN : NoWrap a n) :
    (Env.ofMachine m [(a, n)] vars ret).WFRo :=
  ProverAsm.Commit.X64.wfro_of (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact hN)
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact hM) (List.pairwise_singleton _ _)

omit [Host] in
/-- The saved registers across a step that does not write them. -/
theorem Saved.keep {d d' : DataMem} (S : Saved c d) (h : ∀ q, InRange c.base 40 q → d'.get? q = d.get? q) : Saved c d' := fun p hp j hj ↦ by
  refine (h _ (ProverAsm.Commit.X64.inRange_add _ ?_)).trans (S p hp j hj)
  have : p.1 ≤ 32 := by simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  omega

/-- The saved registers' bytes are the call's stack. -/
theorem Call.Pre.saved_stk (P : c.Pre) {q : BitVec 64} (hq' : InRange c.base 40 q) :
    InRange (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 q := by
  obtain ⟨n1, n2, -, n4, -⟩ := P.nums
  rw [Sym.inRange_iff (by omega)] at hq'
  exact P.stk_iff.mpr (by omega)

theorem Call.Pre.base_add (P : c.Pre) {j : Nat} (hj : j < 48) : (c.base + BitVec.ofNat 64 j).toNat = (rspOf c.m).toNat - 40 + j := by
  obtain ⟨n1, n2, -, n4, -⟩ := P.nums
  rw [Sym.toNat_add_ofNat _ _ (by omega), n4]

/-- **The pushes.** -/
theorem push_run (hp : Placed code k) (P : c.Pre) : Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 11) ∧
    Mem c c.sponge c.proof c.h.proof c.hp c.pt c.σ st.data.dmem ∧ Saved c st.data.dmem ∧ At c st.data ∧ reg st.data .r15 = c.a.vp ∧
    reg st.data .rdx = c.a.cf) ⟨c.m, Host.addrOf (k + 0)⟩ := by
  obtain ⟨n1, n2, n3, n4, -⟩ := P.nums
  have K := Mem.start P
  obtain ⟨cs, Sy, w, l1, l2, l3, l4⟩ := pushChk_run
  have hnw : NoWrap c.base 48 := by unfold NoWrap; omega
  have hin : ∀ q, InRange c.base 48 q → InRange (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 q := fun q hq ↦ by
    rw [Sym.inRange_iff hnw] at hq
    exact P.stk_iff.mpr (by omega)
  have hwf : (Env.ofMachine c.m [(c.base, 48)] (fun _ ↦ 0) 0).WFRo :=
    wf_one (fun j hj ↦ (P.firm List.mem_cons_self (hin _ (ProverAsm.Commit.X64.inRange_add _ hj))).1) hnw
  have hrsp : rspOf c.m = c.base + BitVec.ofNat 64 40 := (BitVec.sub_add_cancel _ _).symm
  have hm0 : Match (Env.ofMachine c.m [(c.base, 48)] (fun _ ↦ 0) 0) (init [48] [(.rsp, .ptr 0 40)]) c.m :=
    match_ofMachine (m := c.m) (regions := [(c.base, 48)]) ⟨rfl, trivial⟩ ⟨hrsp, trivial⟩ trivial trivial trivial
  refine walk_then hp w hwf ⟨trivial, trivial⟩ (st := ⟨c.m, Host.addrOf (k + 0)⟩) rfl hm0 ⟨fun st ⟨hm, _, hpc⟩ ↦ .done _ ⟨hpc, ?_⟩, trivial⟩
  have hb : (Env.ofMachine c.m [(c.base, 48)] (fun _ ↦ 0) 0).regions[0]? = some (c.base, 48) := rfl
  have hs : SameOutside c.m.dmem st.data.dmem (InRange c.base 40) := (hm.sameOutside_within hwf l2).mono fun q ⟨x, hx, b', sz, hb', h1, h2⟩ ↦ by
    obtain rfl := List.mem_singleton.mp hx
    rw [hb] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rw [Sym.inRange_iff (by omega)]
    simp only at h1 h2
    omega
  have hk : Kept c.m.dmem st.data.dmem := hm.kept_ro hwf
  have g : ∀ {r r' : Reg64}, (r, r') ∈ [(Reg64.rbx, Reg64.r8), (.r15, .rcx), (.r12, .rdx), (.r13, .rsi), (.r14, .rdi), (.rdx, .rdx), (.rbp, .rbp)] →
      reg st.data r = reg c.m r' := fun {r r'} h ↦ hm.regs r _ (l3 _ h)
  obtain ⟨-, ⟨a1, a2, a3, a4, a5⟩, ⟨hdf, -⟩, -⟩ := id P
  refine ⟨K.write P hk hs (fun q hq ↦ show c.Wr q from Or.inl ?_) (ProverAsm.Transcript.X64Tier.FsAt.keep K.ps.1 hs fun i hi hc ↦ ?_) K.gr, fun p hp j hj ↦ ?_,
    ⟨(hm.regs _ _ l1).trans (BitVec.add_zero _), hm.df.trans hdf, (g (by simp)).trans a5, g (by simp), (g (by simp)).trans a3, (g (by simp)).trans a2,
      (g (by simp)).trans a1⟩, (g (by simp)).trans a4, (g (by simp)).trans a3⟩
  · rw [Sym.inRange_iff (by omega)] at hq
    exact P.scratch_iff.mpr (by omega)
  · exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.ps, psSize)) (P.geo.nw _ List.mem_cons_self)
      (P.geo.nw (c.a.ps, psSize) (by simp [Call.statics])) (P.geo.ps _ List.mem_cons_self) (P.saved_stk hc)
      (ProverAsm.Commit.X64.inRange_add _ (show i < 288 by have : stateSize = 240 := rfl; omega))
  · have h40 : p.1 + 8 ≤ 48 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    have := hm.bytesAt_write hb h40 (wroteAt_get (l4 p hp)) j (by simpa using hj)
    rw [List.getElem_map, List.getElem_range, addr_add] at this
    exact this

/-- **A walk to a call**: the callee's entry, with the return slot written alone. -/
theorem call_walk (hp : Placed code k) (P : c.Pre) {md : MachineData} (K : Mem c sp pf pv hq pts σ md.dmem) (A : At c md) {i j : Nat} {l : Label}
    {vdi vsi : Sym} (hc : callChk i j l vdi vsi = true) {R : MachineState → Prop}
    (cont : ∀ st1 : MachineState, Stop.Ok (Env.ofMachine md [(Fragment.fragBase md, 8)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec) k st1 (.call l j) →
      Kept md.dmem st1.data.dmem → SameOutside md.dmem st1.data.dmem (InRange (Fragment.fragBase md) 8) → rspOf st1.data = Fragment.fragBase md →
      st1.data.df = false → (∀ r ∈ heldRegs, reg st1.data r = reg md r) →
      reg st1.data .rdi = vdi.eval (Env.ofMachine md [(Fragment.fragBase md, 8)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec) →
      reg st1.data .rsi = vsi.eval (Env.ofMachine md [(Fragment.fragBase md, 8)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec) →
      Eventually (step1 Host.exe) R st1) : Eventually (step1 Host.exe) R ⟨md, Host.addrOf (k + i)⟩ := by
  obtain ⟨n1, n2, n3, n4, -⟩ := P.nums
  have hfb : (Fragment.fragBase md).toNat = (rspOf c.m).toNat - 48 := by
    rw [Fragment.fragBase_toNat (by rw [A.rsp]; omega), A.rsp]; omega
  obtain ⟨cs, Sy, w, l1, l2, l3, l4, l5⟩ := callChk_run hc
  have hnw : NoWrap (Fragment.fragBase md) 8 := by unfold NoWrap; omega
  have hwf : (Env.ofMachine md [(Fragment.fragBase md, 8)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec).WFRo :=
    wf_one (fun t ht ↦ (K.firm P List.mem_cons_self (P.stk_iff.mpr (by
      rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega))).1) hnw
  have hrsp : rspOf md = Fragment.fragBase md + BitVec.ofNat 64 8 := (BitVec.sub_add_cancel _ _).symm
  have hm0 : Match (Env.ofMachine md [(Fragment.fragBase md, 8)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec) callS md :=
    match_ofMachine (m := md) (regions := [(Fragment.fragBase md, 8)]) ⟨rfl, trivial⟩ ⟨hrsp, trivial⟩ trivial trivial trivial
  refine walk_then hp w hwf ⟨rfl, trivial⟩ (st := ⟨md, Host.addrOf (k + i)⟩) rfl hm0 ⟨fun st ⟨hm, _, hpc⟩ ↦
    cont st hpc (hm.kept_ro hwf) ((hm.sameOutside_within hwf l4).mono fun q ⟨x, hx, b', sz, hb', h1, h2⟩ ↦ ?_)
      ((hm.regs _ _ l3).trans (BitVec.add_zero _)) (hm.df.trans A.df) (fun r hr ↦ hm.regs r _ (l5 r hr)) (hm.regs _ _ l1) (hm.regs _ _ l2), trivial⟩
  obtain rfl := List.mem_singleton.mp hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (Fragment.fragBase md, 8) = some (b', sz) from hb'))
  rw [Sym.inRange_iff (by omega)]
  simp only at h1 h2
  omega

omit [Host] in
/-- The round constants along the run. -/
theorem Mem.rc [Kraken.Labels] {d : DataMem} (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) : RcAt d := by
  have G := P.geo
  have hrcS : (rcAddr, rcSize) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hrcW : ∀ q, InRange rcAddr rcSize q → ¬ c.W q := fun q hq' hw ↦ by
    obtain ⟨r, hr, hin⟩ := P.w_static hw
    have f := G.front
    have g := G.ps (rcAddr, rcSize) (by simp [Args.extra])
    simp only [Args.extra, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
    obtain ⟨⟨f1, -⟩, ⟨-, f2, f3, f4⟩, -⟩ := f
    have hrS : r ∈ c.statics := by
      simp only [Args.own, Call.statics, Args.extra, List.mem_cons, List.cons_append, List.nil_append] at hr ⊢; tauto
    refine off_of_apart (a := (rcAddr, rcSize)) (b := r) (G.nw _ hrcS) (G.nw r hrS) ?_ hq' hin
    simp only [Args.own, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [apart_symm (r := stackRegion c.m (bindStack c.S)) (b := (rcAddr, rcSize)) f1, f4, f2, f3, g]
  have hrc0 : RcAt c.m.dmem := P.2.2.2.1
  intro i hi
  have hin : InRange rcAddr rcSize (rcAddr + BitVec.ofNat 64 i) :=
    ProverAsm.Commit.X64.inRange_add _ (by rwa [ProverAsm.Transcript.X64Tier.Init.length_rc] at hi)
  rw [K.same P hrcS hin (hrcW _ hin)]
  exact hrc0 i hi

omit [Host] in
/-- The regions of a call of `add_scalar` are pairwise apart. -/
theorem Mem.disjointAdd [Kraken.Labels] {d : DataMem} {md : MachineData} (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) (hr : rspOf md = c.base) {o : Nat}
    (ho : o + 24 ≤ 72) : Disjoint ((rspOf md - BitVec.ofNat 64 c.n1, c.n1) :: [(rcAddr, rcSize), (c.a.cf + BitVec.ofNat 64 o, scalarSize)] ++
      (c.a.ps, psSize) :: { c.h with proof := pv }.blocks) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := P.nums
  have G := P.geo
  have hN : c.n1 = 8 + addScalarStack c.S := rfl
  have hcfS : (c.a.cf, 3 * f192Bytes) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hrcS : (rcAddr, rcSize) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hcfN : c.a.cf.toNat + 72 ≤ 2 ^ 64 := G.nw _ hcfS
  have eo : (c.a.cf + BitVec.ofNat 64 o).toNat = c.a.cf.toNat + o := Sym.toNat_add_ofNat _ _ (by omega)
  have f := G.front
  simp only [Args.extra, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨⟨f1, f2, -⟩, ⟨f3, -⟩, -⟩ := f
  have eS : (rspOf md - BitVec.ofNat 64 c.n1).toNat = (rspOf c.m).toNat - (48 + addScalarStack c.S) := by rw [hr, n5]
  have eB : (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)).toNat = (rspOf c.m).toNat - (48 + addScalarStack c.S) := Fragment.sub_toNat n1
  have shrink : ∀ r : Region, Apart (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 r.1 r.2 →
      Apart (rspOf md - BitVec.ofNat 64 c.n1) c.n1 r.1 r.2 := fun r h ↦ by
    have h : Apart (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)) (bindStack c.S + 8) r.1 r.2 := h
    unfold Apart at h ⊢
    rw [eB] at h
    rw [eS, hN]
    have : bindStack c.S = 48 + addScalarStack c.S := rfl
    omega
  have sub : ∀ r : Region, Apart c.a.cf (3 * f192Bytes) r.1 r.2 → Apart (c.a.cf + BitVec.ofNat 64 o) scalarSize r.1 r.2 := fun r h ↦ by
    have h : Apart c.a.cf 72 r.1 r.2 := h
    have : scalarSize = 24 := rfl
    unfold Apart at h ⊢
    rw [eo]
    omega
  have hb : ∀ r ∈ c.statics, 0 < r.2 → ∀ b ∈ { c.h with proof := pv }.blocks, Apart r.1 r.2 b.1 b.2 := fun r hr h0 b hb ↦
    K.apart P hr h0 b (List.mem_append_left _ hb)
  have hps := K.ps.2.2.2.2.2.2
  have hxr := sub (rcAddr, rcSize) (apart_symm (r := (rcAddr, rcSize)) (b := (c.a.cf, 3 * f192Bytes)) f3)
  have hxs := sub (stackRegion c.m (bindStack c.S)) (apart_symm (r := stackRegion c.m (bindStack c.S)) (b := (c.a.cf, 3 * f192Bytes)) f2)
  refine ⟨fun r hr' ↦ ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at hr'
    rcases hr' with rfl | rfl | rfl | hr'
    · show (rspOf md - BitVec.ofNat 64 c.n1).toNat + c.n1 ≤ _
      rw [eS, hN]; omega
    · exact G.nw _ hrcS
    · show _ + 24 ≤ _; rw [eo]; omega
    · exact hps.1 r (List.mem_cons.mpr hr')
  · simp only [List.cons_append, List.nil_append]
    refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, hps.2⟩⟩⟩
    · simp only [List.mem_cons] at hr'
      rcases hr' with rfl | rfl | rfl | hr'
      · exact shrink _ f1
      · exact shrink _ (apart_symm (r := (c.a.cf + BitVec.ofNat 64 o, scalarSize)) (b := stackRegion c.m (bindStack c.S)) hxs)
      · exact shrink _ (G.ps _ List.mem_cons_self)
      · exact shrink _ (hb _ List.mem_cons_self (Nat.succ_pos _) r hr')
    · simp only [List.mem_cons] at hr'
      rcases hr' with rfl | rfl | hr'
      · exact apart_symm (r := (c.a.cf + BitVec.ofNat 64 o, scalarSize)) (b := (rcAddr, rcSize)) hxr
      · exact G.ps (rcAddr, rcSize) (by simp [Args.extra])
      · exact hb _ hrcS (Nat.succ_pos _) r hr'
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact sub _ (G.ps (c.a.cf, 3 * f192Bytes) (by simp [Args.extra]))
      · exact sub _ (hb _ hcfS (Nat.succ_pos _) r hr')

/-- **A call of `add_scalar`** on the scalar `x` at offset `o` of the coefficients. -/
theorem add_run (hp : Placed code k) (P : c.Pre) (hA : ∀ σ sponge proof openings h x, proof.length < 2 ^ 61 →
      SpecVia Stp (Kraken.label! addScalarSym) (AddScalarPre c.rt c.S σ sponge proof openings h x) (AddScalarPost c.rt c.S σ sponge proof openings h x))
    {md : MachineData} (K : Mem c sp pf pv hq pts σ md.dmem) (V : Saved c md.dmem) (A : At c md) {i j o : Nat} {br : Reg64} {x : E}
    (hc : callChk i j addScalarSym (.reg .r13) (.bin .add .W64 (.reg br) (.lit o)) = true) (hbr : reg md br = c.a.cf) (ho : o + 24 ≤ 72)
    (hx : BytesAt md.dmem (c.a.cf + BitVec.ofNat 64 o) x.toBytes) (hl : pf.length < 2 ^ 61) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + j) ∧ ∃ σ' pv', Mem c (observed sp x) (pf ++ x.toBytes) pv' hq pts σ' st.data.dmem ∧
      Saved c st.data.dmem ∧ At c st.data ∧ reg st.data .r15 = reg md .r15) ∨ Stp st) ⟨md, Host.addrOf (k + i)⟩ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := P.nums
  have G := P.geo
  have hN : c.n1 = 8 + addScalarStack c.S := rfl
  refine call_walk hp P K A hc fun st1 hpc hk hs hrsp hdf hheld hdi hsi ↦ ?_
  have hdi : reg st1.data .rdi = c.a.ps := hdi.trans A.r13
  have hsi : reg st1.data .rsi = c.a.cf + BitVec.ofNat 64 o := by
    refine hsi.trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact congrArg (· + _) hbr
  have hcfS : (c.a.cf, 3 * f192Bytes) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hrcS : (rcAddr, rcSize) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hcfN : c.a.cf.toNat + 72 ≤ 2 ^ 64 := G.nw _ hcfS
  have eo : (c.a.cf + BitVec.ofNat 64 o).toNat = c.a.cf.toNat + o := Sym.toNat_add_ofNat _ _ (by omega)
  have hxin : ∀ q, InRange (c.a.cf + BitVec.ofNat 64 o) 24 q → InRange c.a.cf (3 * f192Bytes) q := fun q hq' ↦ by
    rw [Sym.inRange_iff (by omega)] at hq'
    show InRange c.a.cf 72 q
    rw [Sym.inRange_iff hcfN]
    omega
  have hrt : RtPre c.rt c.n1 σ md := K.rtPre P (by rw [A.rsp, n4, hN]; omega) (by rw [A.rsp, n4]; omega)
  have hdisj := K.disjointAdd P A.rsp ho
  have hown : NotOwned σ [(c.a.ps, psSize), (rcAddr, rcSize), (c.a.cf + BitVec.ofNat 64 o, scalarSize)] := fun q ⟨r, hr, hin⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (K.firm P (by simp [Call.statics]) hin).2.1
    · exact (K.firm P hrcS hin).2.1
    · exact (K.firm P hcfS (hxin q hin)).2.1
  have hgp : GotApart c.a.ps psSize := by
    obtain ⟨-, -, ⟨-, -, -, -, -, -, h⟩, -⟩ := P
    exact h
  have hal : (rspOf md).toNat % 16 = 0 := by rw [A.rsp, n4]; omega
  have hpre := ProverAsm.Transcript.X64Tier.ObserveSite.ps_call_pre (n := addScalarStack c.S) hrt hal (by rw [hN]; omega) K.ps hdisj hown hgp hdf hrsp hk hs
  have hslot : ∀ q, InRange (Fragment.fragBase md) 8 q → InRange (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 q := fun q hq' ↦ by
    have := ProverAsm.Transcript.X64Tier.ObserveSite.slot_num (by rw [A.rsp]; omega) hq'
    rw [A.rsp, n4] at this
    exact P.stk_iff.mpr (by omega)
  have hoff : ∀ r ∈ c.a.extra, ∀ q, InRange r.1 r.2 q → ¬ InRange (Fragment.fragBase md) 8 q := fun r hr q hq' hc ↦
    off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := r) (G.nw _ List.mem_cons_self)
      (G.nw r (by simp only [Call.statics, List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inl hr)))
      ((List.pairwise_cons.mp G.front).1 r hr) (hslot q hc) hq'
  have hrc1 : RcAt st1.data.dmem := ProverAsm.Transcript.X64Tier.BytesAt.keep (K.rc P) hs fun i hi ↦ hoff (rcAddr, rcSize) (by simp [Args.extra]) _
    (ProverAsm.Commit.X64.inRange_add _ (by rwa [ProverAsm.Transcript.X64Tier.Init.length_rc] at hi))
  have hx1 : BytesAt st1.data.dmem (c.a.cf + BitVec.ofNat 64 o) x.toBytes := ProverAsm.Transcript.X64Tier.BytesAt.keep hx hs fun i hi ↦
    hoff (c.a.cf, 3 * f192Bytes) (by simp [Args.extra]) _ (hxin _ (ProverAsm.Commit.X64.inRange_add _
      (show i < 24 by rwa [NativeProver.Transcript.length_toBytes] at hi)))
  refine call_leafS hpc (hA σ sp pf c.openings { c.h with proof := pv } x hl) ⟨by rw [hdi, hsi]; exact hpre, hrc1, K.gr, by rw [hsi]; exact hx1⟩
    (fun st2 hpc2 hsp2 hq' ↦ .done _ (.inl ⟨hpc2, ?_⟩)) fun st2 hs' ↦ .done _ (.inr hs')
  unfold AddScalarPost at hq'
  rw [hdi] at hq'
  obtain ⟨σ', pv', ht, hps, hno, hdf2, hregs⟩ := ProverAsm.Transcript.X64Tier.ObserveSite.trStep_of_grown (S := c.n1) (by rw [A.rsp, n4, hN]; omega)
    (by rw [hN]; omega) hrsp hk hs hq'
  have hlow : ∀ q, scratch md c.n1 q → c.Low q := fun q hq' ↦ by
    unfold scratch at hq'
    rwa [A.rsp] at hq'
  refine ⟨σ', pv', K.add P ht (fun q hq' ↦ ?_) hps ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans K.gr), V.keep fun q hq' ↦ ?_,
    A.of_held ?_ hdf2 fun r hr ↦ ?_, ?_⟩
  · have := P.low_iff.mp (hlow q hq')
    exact P.scratch_iff.mpr (by omega)
  · have hf := K.firm P List.mem_cons_self (P.saved_stk hq')
    refine (Trade.of_trStep ht).byte ⟨hf.1, hf.2.1, fun h ↦ hf.2.2 (inRegions_append.mpr (.inl h))⟩ fun hc ↦ ?_
    rcases hc with hc | hc
    · have := P.low_iff.mp (hlow q hc)
      rw [Sym.inRange_iff (by omega)] at hq'
      omega
    · exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.ps, psSize)) (G.nw _ List.mem_cons_self)
        (G.nw (c.a.ps, psSize) (by simp [Call.statics])) (G.ps _ List.mem_cons_self) (P.saved_stk hq') hc
  · rw [hsp2, hrsp]
    exact BitVec.sub_add_cancel _ _
  · exact (hregs r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hheld r hr)
  · exact (hregs .r15 rfl).trans (hheld .r15 (by simp))

/-- **The draw** (`17` to `30`): no grind's challenge waits, so `duplex` draws the challenge. -/
theorem draw_run (hp : Placed code k) (P : c.Pre) (hD : DuplexSpec) {md : MachineData} (K : Mem c sp pf pv hq pts σ md.dmem) (V : Saved c md.dmem)
    (A : At c md) : Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 30) ∧ Mem c (sampled sp).2 pf pv hq pts σ st.data.dmem ∧
      Saved c st.data.dmem ∧ At c st.data ∧ reg st.data .r15 = reg md .r15 ∧ BytesAt st.data.dmem c.a.out (sampled sp).1.toBytes)
      ⟨md, Host.addrOf (k + 17)⟩ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := P.nums
  have G := P.geo
  have hDS : duplexStack = 296 := rfl
  have hAS : addScalarStack c.S = 64 + max 296 c.S := rfl
  have hfb : (Fragment.fragBase md).toNat = (rspOf c.m).toNat - 48 := by
    rw [Fragment.fragBase_toNat (by rw [A.rsp]; omega), A.rsp]; omega
  have hpsS : (c.a.ps, psSize) ∈ c.statics := by simp [Call.statics]
  have houtS : (c.a.out, f192Bytes) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hstkS : stackRegion c.m (bindStack c.S) ∈ c.statics := List.mem_cons_self
  have hpsN : c.a.ps.toNat + 288 ≤ 2 ^ 64 := G.nw _ hpsS
  have houtN : c.a.out.toNat + 24 ≤ 2 ^ 64 := G.nw _ houtS
  have hnw : NoWrap (Fragment.fragBase md) 8 := by unfold NoWrap; omega
  have hsl : ∀ q, InRange (Fragment.fragBase md) 8 q → InRange (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 q := fun q hq' ↦ by
    rw [Sym.inRange_iff hnw] at hq'
    exact P.stk_iff.mpr (by omega)
  have eB : (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)).toNat = (rspOf c.m).toNat - (48 + addScalarStack c.S) := Fragment.sub_toNat n1
  have f := G.front
  simp only [Args.extra, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨⟨f1, -, -, -, f2⟩, ⟨-, -, -, f3⟩, -⟩ := f
  have f4 := G.ps _ List.mem_cons_self
  have f5 := G.ps (rcAddr, rcSize) (by simp [Args.extra])
  have f6 := G.ps (c.a.out, f192Bytes) (by simp [Args.extra])
  have hrcN : rcAddr.toNat + 192 ≤ 2 ^ 64 := G.nw (rcAddr, rcSize) (by simp [Call.statics, Args.extra])
  obtain ⟨cs, Sy, w, l1, l2, l3, l4, l5, l6⟩ := drawChk_run
  let env := Env.ofMachine md [(Fragment.fragBase md, 8), (c.a.ps, 8)] (fun _ ↦ 0) (Host.addrOf (k + 30)).toBitVec
  have hap : Apart (Fragment.fragBase md) 8 c.a.ps 8 := by
    have f4 : Apart (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)) (bindStack c.S + 8) c.a.ps 288 := f4
    unfold Apart at f4 ⊢
    have : bindStack c.S = 48 + addScalarStack c.S := rfl
    omega
  have hwf : env.WFRo := by
    refine ProverAsm.Commit.X64.wfro_of (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
    · simp only [env, Env.ofMachine, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [hnw, show c.a.ps.toNat + 8 ≤ 2 ^ 64 by omega]
    · simp only [env, Env.ofMachine, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fun t ht ↦ (K.firm P hstkS (hsl _ (ProverAsm.Commit.X64.inRange_add _ ht))).1
      · exact fun t ht ↦ (K.firm P hpsS (ProverAsm.Commit.X64.inRange_add c.a.ps (show t < 288 by simp only at ht; omega))).1
    · exact List.pairwise_cons.mpr ⟨fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact hap, List.pairwise_singleton _ _⟩
  have hrsp : rspOf md = Fragment.fragBase md + BitVec.ofNat 64 8 := (BitVec.sub_add_cancel _ _).symm
  have m0 : Match env (init [8, 8] [(.rsp, .ptr 0 8)] [] [] [(.reg .r13, 1, 0)]) md :=
    match_ofMachine (m := md) (regions := [(Fragment.fragBase md, 8), (c.a.ps, 8)]) ⟨rfl, rfl, trivial⟩ ⟨hrsp, trivial⟩ trivial trivial
      ⟨A.r13.trans (BitVec.add_zero _).symm, trivial⟩
  have m1 : Match env drawS md :=
    { m0 with
      known := fun w hw i hi ↦ by
        obtain rfl := List.mem_singleton.mp hw
        have hi : i < 8 := hi
        have e := ProverAsm.Transcript.X64Tier.FsAt.tag_zero K.ps.1 K.gr i hi
        show md.dmem.get? (c.a.ps + BitVec.ofNat 64 (0 + i)) = _
        rw [Nat.zero_add, e]
        simp [Sym.eval, Sym.byteOf] }
  refine walk_then hp w hwf ⟨rfl, trivial⟩ (st := ⟨md, Host.addrOf (k + 17)⟩) rfl m1 ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk : Kept md.dmem st1.data.dmem := hm.kept_ro hwf
  have hs : SameOutside md.dmem st1.data.dmem fun q ↦ InRange (Fragment.fragBase md) 8 q ∨ InRange c.a.ps 8 q :=
    (hm.sameOutside_within hwf l4).mono fun q ⟨x, hx, b', sz, hb', h1, h2⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (Fragment.fragBase md, 8) = some (b', sz) from hb'))
        refine .inl ?_
        rw [Sym.inRange_iff hnw]
        simp only at h1 h2
        omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (c.a.ps, 8) = some (b', sz) from hb'))
        refine .inr ?_
        rw [Sym.inRange_iff (by omega)]
        simp only at h1 h2
        omega
  have hdi : reg st1.data .rdi = c.a.out := (hm.regs _ _ l1).trans A.r14
  have hsi : reg st1.data .rsi = c.a.ps := (hm.regs _ _ l2).trans A.r13
  have hsp1 : rspOf st1.data = Fragment.fragBase md := (hm.regs _ _ l3).trans (BitVec.add_zero _)
  have hfs1 : FsAt st1.data.dmem c.a.ps sp := by
    refine ProverAsm.Transcript.X64Tier.FsAt.retag K.ps.1 K.gr (fun t ht ↦ ?_) fun t h8 ht ↦ hs _ fun hc ↦ ?_
    · have e := hm.bytesAt_write (show env.regions[1]? = some (c.a.ps, 8) from rfl) (o := 0) (n := 8) (by decide) (wroteAt_get l5) t (by simpa using ht)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getElem_map, List.getElem_range] at e
      rw [e]
      simp [Sym.eval, Sym.byteOf]
    · have e : (c.a.ps + BitVec.ofNat 64 t).toNat = c.a.ps.toNat + t := Sym.toNat_add_ofNat _ _ (by omega)
      rcases hc with hc | hc
      · exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.ps, psSize)) (G.nw _ hstkS) (G.nw _ hpsS) f4 (hsl _ hc)
          (ProverAsm.Commit.X64.inRange_add _ (show t < 288 by omega))
      · rw [Sym.inRange_iff (by omega)] at hc
        omega
  have hwr : ∀ q, InRange (Fragment.fragBase md) 8 q ∨ InRange c.a.ps 8 q → c.Wr q := fun q hq' ↦ by
    rcases hq' with hq' | hq'
    · rw [Sym.inRange_iff hnw] at hq'
      exact .inl (P.scratch_iff.mpr (by omega))
    · exact .inr (.inr (.inr (ProverAsm.Transcript.X64Tier.InRange.mono hq' (by decide))))
  have K1 : Mem c sp pf pv hq pts σ st1.data.dmem := K.write P hk hs hwr hfs1 K.gr
  have hsN : (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat = (rspOf c.m).toNat - 344 := by
    rw [hsp1, hDS, Fragment.sub_toNat (by omega), hfb]; omega
  have hpre : DuplexPre sp st1.data := by
    refine ⟨hm.df.trans A.df, ⟨by rw [hsp1, hfb]; omega, by rw [hsp1, hfb]; omega, fun t ht ↦ (K1.firm P hstkS (P.stk_iff.mpr ?_)).1⟩, K1.rc P,
      by rw [hsi]; exact hfs1, by rw [hdi]; exact fun t ht ↦ (K1.firm P houtS (ProverAsm.Commit.X64.inRange_add _ ht)).1, ?_⟩
    · have : (rspOf st1.data - BitVec.ofNat 64 duplexStack + BitVec.ofNat 64 t).toNat = (rspOf c.m).toNat - 344 + t := by
        rw [Sym.toNat_add_ofNat _ _ (by rw [hsN]; omega), hsN]
      omega
    · rw [hdi, hsi, ProverAsm.Transcript.X64Tier.disjoint4_iff]
      have f1 : Apart (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)) (bindStack c.S + 8) rcAddr 192 := f1
      have f2 : Apart (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)) (bindStack c.S + 8) c.a.out 24 := f2
      have f4 : Apart (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)) (bindStack c.S + 8) c.a.ps 288 := f4
      have f3 : Apart rcAddr 192 c.a.out 24 := f3
      have f5 : Apart rcAddr 192 c.a.ps 288 := f5
      have f6 : Apart c.a.out 24 c.a.ps 288 := f6
      have hBS : bindStack c.S = 48 + addScalarStack c.S := rfl
      unfold Apart at f1 f2 f3 f4 f5 f6
      rw [eB, hBS] at f1 f2 f4
      simp only [stackRegion, Apart, NoWrap, hsN, hDS, show stateSize = 240 from rfl, show scalarSize = 24 from rfl, show rcSize = 192 from rfl]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine call_leaf hpc (hD sp) hpre fun st2 hpc2 hsp2 ⟨hbytes, hfs2, hso2, hsv2, hdf2⟩ ↦ .done _ ?_
  rw [hdi] at hbytes hso2
  rw [hsi] at hfs2 hso2
  have hsam := ProverAsm.Transcript.X64Tier.sampled_none K.gr
  have hwr2 : ∀ q, InRange c.a.ps stateSize q ∨ InRange c.a.out scalarSize q ∨ scratch st1.data duplexStack q → c.Wr q := fun q hq' ↦ by
    rcases hq' with hq' | hq' | hq'
    · exact .inr (.inr (.inr hq'))
    · exact .inr (.inl hq')
    · unfold scratch at hq'
      rw [Sym.inRange_iff (by rw [hsN]; omega), hsN] at hq'
      exact .inl (P.scratch_iff.mpr (by omega))
  have hgr : (duplexed sp).ground = none := by
    have e := ProverAsm.Transcript.X64Tier.sampled_ground sp
    rwa [hsam] at e
  rw [hsam]
  have K2 := K1.write P hsv2.2 hso2 hwr2 hfs2 hgr
  have keep : ∀ q, InRange c.base 40 q → st2.data.dmem.get? q = md.dmem.get? q := fun q hq' ↦ by
    have hstk := P.saved_stk hq'
    have hN := hq'
    rw [Sym.inRange_iff (by omega)] at hN
    refine (hso2 q fun hc ↦ ?_).trans (hs q fun hc ↦ ?_)
    · rcases hc with hc | hc | hc
      · exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.ps, psSize)) (G.nw _ hstkS) (G.nw _ hpsS) f4 hstk
          (ProverAsm.Transcript.X64Tier.InRange.mono hc (show stateSize ≤ psSize by decide))
      · exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.out, f192Bytes)) (G.nw _ hstkS) (G.nw _ houtS) f2 hstk hc
      · unfold scratch at hc
        rw [Sym.inRange_iff (by rw [hsN]; omega), hsN] at hc
        omega
    · rcases hc with hc | hc
      · rw [Sym.inRange_iff hnw] at hc
        omega
      · exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.ps, psSize)) (G.nw _ hstkS) (G.nw _ hpsS) f4 hstk
          (ProverAsm.Transcript.X64Tier.InRange.mono hc (show 8 ≤ psSize by decide))
  have hregs : ∀ r ∈ heldRegs, reg st2.data r = reg md r := fun r hr ↦
    (hsv2.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
      (hm.regs r _ (l6 r hr))
  exact ⟨hpc2, K2, V.keep keep, A.of_held (by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _) hdf2 hregs, hregs .r15 (by simp), hbytes⟩

/-- **The call of `grow_one`** (`181` to `166`) on a full point. -/
theorem grow_run (hp : Placed code k) (P : c.Pre)
    (hG : ∀ σ h, SpecVia Stp (Kraken.label! f192GrowOneSym)
      (fun m ↦ ProverAsm.Statement.RawVec.GrowOnePreFor f192Bytes c.rt (addScalarStack c.S) σ h m ∧ GrowFits f192Bytes h)
      (ProverAsm.Statement.RawVec.GrowOnePostFor f192Bytes 8 c.rt (addScalarStack c.S) σ h))
    {md : MachineData} (K : Mem c sp pf pv hq pts σ md.dmem) (V : Saved c md.dmem) (A : At c md) (hfull : pts.length = hq.cap.toNat)
    (hfit : GrowFits f192Bytes hq) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 166) ∧ ∃ σ' hq', hq'.cap.toNat = max (2 * hq.cap.toNat) 4 ∧
      Mem c sp pf pv hq' pts σ' st.data.dmem ∧ Saved c st.data.dmem ∧ At c st.data ∧ reg st.data .r15 = reg md .r15 ∧
      ∀ q, InRange c.a.out 24 q ∨ InRange c.a.vp 24 q → st.data.dmem.get? q = md.dmem.get? q) ∨ Stp st) ⟨md, Host.addrOf (k + 181)⟩ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := P.nums
  have G := P.geo
  have hpaS : (c.a.pa, vecSize) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hpaN : c.a.pa.toNat + 24 ≤ 2 ^ 64 := G.nw _ hpaS
  have houtS : (c.a.out, f192Bytes) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hvpS : (c.a.vp, f192Bytes) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hstkS : stackRegion c.m (bindStack c.S) ∈ c.statics := List.mem_cons_self
  have f := G.front
  simp only [Args.extra, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨⟨-, -, f1, f2, f3⟩, -, -, ⟨f4, -⟩, f5, -⟩ := f
  refine call_walk hp P K A grow_ok fun st1 hpc hk hs hrsp hdf hheld hdi _ ↦ ?_
  have hdi : reg st1.data .rdi = c.a.pa := hdi.trans A.rbx
  have hfb : (Fragment.fragBase md).toNat = (rspOf c.m).toNat - 48 := by
    rw [Fragment.fragBase_toNat (by rw [A.rsp]; omega), A.rsp]; omega
  have hnw : NoWrap (Fragment.fragBase md) 8 := by unfold NoWrap; omega
  have hsl : ∀ q, InRange (Fragment.fragBase md) 8 q → scratch c.m (bindStack c.S) q := fun q hq' ↦ by
    rw [Sym.inRange_iff hnw] at hq'
    exact P.scratch_iff.mpr (by omega)
  have K1 : Mem c sp pf pv hq pts σ st1.data.dmem := K.write P hk hs (fun q hq' ↦ .inl (hsl q hq'))
    (ProverAsm.Transcript.X64Tier.FsAt.keep K.ps.1 hs fun i hi hc ↦
      off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.ps, psSize)) (G.nw _ hstkS) (G.nw (c.a.ps, psSize) (by simp [Call.statics]))
        (G.ps _ List.mem_cons_self) (ProverAsm.Transcript.X64Tier.InRange.mono (hsl _ hc) (Nat.le_add_right _ _))
        (ProverAsm.Commit.X64.inRange_add _ (show i < 288 by have : stateSize = 240 := rfl; omega))) K.gr
  have eS : (rspOf st1.data - BitVec.ofNat 64 (addScalarStack c.S)).toNat = (rspOf c.m).toNat - (48 + addScalarStack c.S) := by
    rw [hrsp, Fragment.sub_toNat (by omega), hfb]; omega
  have eB : (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)).toNat = (rspOf c.m).toNat - (48 + addScalarStack c.S) := Fragment.sub_toNat n1
  have hBS : bindStack c.S = 48 + addScalarStack c.S := rfl
  have shrink : ∀ r : Region, Apart (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 r.1 r.2 →
      Apart (stackRegion st1.data (addScalarStack c.S)).1 (stackRegion st1.data (addScalarStack c.S)).2 r.1 r.2 := fun r h ↦ by
    have h : Apart (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)) (bindStack c.S + 8) r.1 r.2 := h
    show Apart (rspOf st1.data - BitVec.ofNat 64 (addScalarStack c.S)) (addScalarStack c.S + 8) r.1 r.2
    unfold Apart at h ⊢
    rw [eB, hBS] at h
    rw [eS]
    omega
  have h24 : (24 : Nat) * max (2 * hq.cap.toNat) 4 + 8 ≤ 2 ^ 63 := hfit
  have h16 : ∀ q, InRange c.a.pa 16 q → InRange c.a.pa vecSize q := fun q h ↦ ProverAsm.Transcript.X64Tier.InRange.mono h (by decide)
  have hpre : ProverAsm.Statement.RawVec.GrowOnePreFor f192Bytes c.rt (addScalarStack c.S) σ hq st1.data := by
    refine ⟨⟨by rw [hrsp, hfb]; omega, hdf⟩, K1.rtPre P (by rw [hrsp, hfb]; omega) (by rw [hrsp, hfb]; omega), by rw [hdi]; exact ⟨K1.pt.1.1, K1.pt.1.2.1⟩,
      show 24 * _ < _ by omega, K1.pt.2.1, ?_, ?_, ?_⟩
    · rw [hdi]
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩⟩⟩
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · show c.a.pa.toNat + 16 ≤ 2 ^ 64; omega
        · show (rspOf st1.data - BitVec.ofNat 64 (addScalarStack c.S)).toNat + (addScalarStack c.S + 8) ≤ _; rw [eS]; omega
        · exact (K1.pt.2.1 r hr).2.2
      · have sub : ∀ r : Region, Apart c.a.pa vecSize r.1 r.2 → Apart c.a.pa 16 r.1 r.2 := fun r h ↦ by
          have h : Apart c.a.pa 24 r.1 r.2 := h
          unfold Apart at h ⊢; omega
        rcases List.mem_cons.mp hr with rfl | hr
        · exact sub _ (apart_symm (r := stackRegion st1.data (addScalarStack c.S)) (b := (c.a.pa, vecSize)) (shrink (c.a.pa, vecSize) f2))
        · exact sub _ (K1.apart P hpaS (Nat.succ_pos _) r (List.mem_append_right _ hr))
      · exact shrink r (K1.apart P hstkS (Nat.succ_pos _) r (List.mem_append_right _ hr))
      · unfold VecHdr.block
        split
        exacts [.nil, List.pairwise_singleton _ _]
    · rw [hdi]
      intro q ⟨r, hr, hin⟩
      obtain rfl := List.mem_singleton.mp hr
      exact (K1.firm P hpaS (h16 q hin)).2.1
    · rw [hdi]
      intro l hl i hi hin
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hga⟩ := P
      exact hga (c.a.pa, vecSize) (by simp [Args.own]) l hl i hi (h16 _ hin)
  refine call_leafS hpc (hG σ hq) ⟨hpre, hfit⟩ (fun st2 hpc2 hsp2 hg ↦ ?_) fun st2 hs' ↦ .done _ (.inr hs')
  obtain ⟨σ', hq', t, hraw, hcap, hbl, hby, hdf2, hregs⟩ := Trade.of_grown K1.tr.liveApart hg
  rw [hdi] at t hraw
  have hcap : hq'.cap.toNat = max (2 * hq.cap.toNat) 4 := hcap
  have hWs : ∀ q, scratch st1.data (addScalarStack c.S) q → scratch c.m (bindStack c.S) q := fun q hq' ↦ by
    unfold scratch at hq'
    rw [Sym.inRange_iff (by rw [eS]; omega), eS] at hq'
    exact P.scratch_iff.mpr (by omega)
  have still : ∀ r ∈ c.statics, ∀ q, InRange r.1 r.2 q → ¬ (scratch st1.data (addScalarStack c.S) q ∨ InRange c.a.pa 16 q) →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun r hr q hq' hw ↦ by
    have hf := K1.firm P hr hq'
    exact t.byte ⟨hf.1, hf.2.1, fun h ↦ hf.2.2 (inRegions_append.mpr (.inr h))⟩ hw
  have hpt : PointAt σ' st2.data.dmem c.a.pa hq' pts := by
    refine ⟨⟨hraw.1, hraw.2, K1.pt.1.2.2.1.of_agree fun i hi ↦ still _ hpaS _ ?_ fun hc ↦ ?_, by rw [hcap]; omega⟩, hbl, ?_⟩
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
      exact ProverAsm.Commit.X64.inRange_add _ (show 16 + i < 24 by omega)
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add] at hc
      have e : (c.a.pa + BitVec.ofNat 64 (16 + i)).toNat = c.a.pa.toNat + (16 + i) := Sym.toNat_add_ofNat _ _ (by omega)
      rcases hc with hc | hc
      · exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.pa, vecSize)) (G.nw _ hstkS) (G.nw _ hpaS) f2
          (ProverAsm.Transcript.X64Tier.InRange.mono (hWs _ hc) (Nat.le_add_right _ _)) (ProverAsm.Commit.X64.inRange_add _ (show 16 + i < 24 by omega))
      · rw [Sym.inRange_iff (by omega)] at hc
        omega
    · have e : f192Bytes * hq.cap.toNat = (pts.flatMap E.toBytes).length := by rw [esBytes_length, hfull]
      rw [e, NativeRustcX64.Hasher.bytesOf_of_bytesAt K1.pt.2.2] at hby
      exact hby
  have K2 : Mem c sp pf pv hq' pts σ' st2.data.dmem := K1.grow P t (fun q hq' ↦ hq'.imp (hWs q) id) hpt
  have hsv2 : ∀ q, InRange c.base 40 q → st2.data.dmem.get? q = md.dmem.get? q := fun q hq' ↦ by
    have hN := hq'
    rw [Sym.inRange_iff (by omega)] at hN
    refine (still _ hstkS q (P.saved_stk hq') fun hc ↦ ?_).trans (hs q fun hc ↦ ?_)
    · rcases hc with hc | hc
      · unfold scratch at hc
        rw [Sym.inRange_iff (by rw [eS]; omega), eS] at hc
        omega
      · exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.pa, vecSize)) (G.nw _ hstkS) (G.nw _ hpaS) f2 (P.saved_stk hq') (h16 q hc)
    · rw [Sym.inRange_iff hnw] at hc
      omega
  have hres : ∀ q, InRange c.a.out 24 q ∨ InRange c.a.vp 24 q → st2.data.dmem.get? q = md.dmem.get? q := fun q hq' ↦ by
    have key : ∀ r ∈ c.statics, Apart (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 r.1 r.2 → Apart r.1 r.2 c.a.pa vecSize →
        InRange r.1 r.2 q → st2.data.dmem.get? q = md.dmem.get? q := fun r hr h1 h2 hin ↦ by
      have hns : ¬ scratch c.m (bindStack c.S) q := fun hc ↦ off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := r) (G.nw _ hstkS) (G.nw r hr) h1
        (ProverAsm.Transcript.X64Tier.InRange.mono hc (Nat.le_add_right _ _)) hin
      refine (still r hr q hin fun hc ↦ ?_).trans (hs q fun hc ↦ hns (hsl q hc))
      rcases hc with hc | hc
      · exact hns (hWs q hc)
      · exact off_of_apart (a := r) (b := (c.a.pa, vecSize)) (G.nw r hr) (G.nw _ hpaS) h2 hin (h16 q hc)
    rcases hq' with hq' | hq'
    · exact key (c.a.out, f192Bytes) houtS f3 (apart_symm (r := (c.a.pa, vecSize)) (b := (c.a.out, f192Bytes)) f5) hq'
    · exact key (c.a.vp, f192Bytes) hvpS f1 f4 hq'
  have hregs2 : ∀ r ∈ heldRegs, reg st2.data r = reg md r := fun r hr ↦
    (hregs r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hheld r hr)
  have hsp2 : rspOf st2.data = rspOf md := by rw [hsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  -- the jump
  obtain ⟨cs, Sy, w, j1, j2, j3⟩ := jumpChk_run
  have hfb2 : Fragment.fragBase st2.data = Fragment.fragBase md := by unfold Fragment.fragBase; rw [hsp2]
  have hwf : (Env.ofMachine st2.data [(Fragment.fragBase md, 8)] (fun _ ↦ 0) 0).WFRo :=
    wf_one (fun t ht ↦ (K2.firm P hstkS (ProverAsm.Transcript.X64Tier.InRange.mono (hsl _ (ProverAsm.Commit.X64.inRange_add _ ht)) (Nat.le_add_right _ _))).1) hnw
  have m0 : Match (Env.ofMachine st2.data [(Fragment.fragBase md, 8)] (fun _ ↦ 0) 0) (init [8] [(.rsp, .ptr 0 8)]) st2.data :=
    match_ofMachine (m := st2.data) (regions := [(Fragment.fragBase md, 8)]) ⟨rfl, trivial⟩ ⟨hsp2.trans (BitVec.sub_add_cancel _ _).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp w hwf ⟨trivial, trivial⟩ hpc2 m0 ⟨fun st3 ⟨hm, _, hpc3⟩ ↦ .done _ (.inl ⟨hpc3, σ', hq', hcap, ?_⟩), trivial⟩
  have hd : ∀ q, st3.data.dmem.get? q = st2.data.dmem.get? q := fun q ↦ hm.sameOutside_within hwf j1 q fun ⟨x, hx, _⟩ ↦ absurd hx List.not_mem_nil
  have hrg : ∀ r ∈ heldRegs, reg st3.data r = reg md r := fun r hr ↦ (hm.regs r _ (j3 r hr)).trans (hregs2 r hr)
  refine ⟨K2.write P (X := fun _ ↦ False) (hm.kept_ro hwf) (fun q _ ↦ hd q) (fun _ h ↦ h.elim)
    (ProverAsm.Transcript.X64Tier.FsAt.keep K2.ps.1 (R := fun _ ↦ False) (fun q _ ↦ hd q) fun _ _ h ↦ h) K2.gr, V.keep fun q hq' ↦ (hd q).trans (hsv2 q hq'),
    A.of_held ((hm.regs .rsp _ j2).trans (BitVec.sub_add_cancel _ _)) (hm.df.trans hdf2) hrg, hrg .r15 (by simp), fun q hq' ↦ (hd q).trans (hres q hq')⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.Bind
