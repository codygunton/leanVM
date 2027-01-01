module

public import ProverAsm.Runtime.X64.Topology.External
public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.Topology.Read.Contract
public import ProverAsm.Runtime.X64.Topology.Read.Interrupted
public import ProverAsm.Runtime.X64.Topology.Read.ProbeRefWalks
public import ProverAsm.Runtime.X64.Topology.Read.ReadSpecs
public import ProverAsm.Runtime.X64.Topology.Read.Reserve
public import ProverAsm.Runtime.X64.CallRule
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.Read.ProbeRefWalks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `small_probe_read::<&std::fs::File>` meets its contract

It reads at most 32 bytes into its frame and appends them. `loop` is the read: std repeats it only after `EINTR`, and
How often is not bounded: a read that fails so for ever is an end of the setup (`ask_loop`). Nothing is assumed of the file. `from52` copies the
bytes, `from58` sets the length and returns.
-/

namespace ProverAsm.Runtime.Topo.Read.ProbeRef

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.SmallProbeRef (code jumpTargets)

@[expose] public section

/-- The pushed registers. -/
def pu : List (Reg64 × Nat) := [(.rbx, 48), (.r12, 56), (.r13, 64), (.r14, 72), (.r15, 80), (.rbp, 88)]

/-- The walks' own ranges. -/
def ys [Kraken.Labels] (fd : BitVec 64) : List Blk := [(fd, 4), (gotAddr "memcpy", 8)]

/-- **A state of the function's body** in the read loop. -/
structure Lp [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (v p : BitVec 64) (cap len : Nat) (fd : BitVec 64)
    (R : List Blk) (m0 : MachineData) (d : Nat) (σ : RtState) (m : MachineData) : Prop where
  st : St rt S σ0 (bufBlk p cap) v R m0 96 pu d σ (bufBlk p cap) [(40, v)] m
  vec : VecAt m.dmem v p cap len
  rbp : reg m .rbp = fr 96 m0 + 88#64
  r12 : reg m .r12 = la hrkOsTable
  r13 : reg m .r13 = la "read"
  r14 : reg m .r14 = la "__errno_location"
  r15 : reg m .r15 = fd

/-- **A state after it**: RBX bytes were read; the `Vec` is now `cap1` bytes at `p1`. -/
structure Md [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (v p : BitVec 64) (cap len : Nat) (R : List Blk)
    (m0 : MachineData) (σ : RtState) (p1 : BitVec 64) (cap1 : Nat) (m : MachineData) : Prop where
  st : St rt S σ0 (bufBlk p cap) v R m0 96 pu 8 σ (bufBlk p1 cap1) [(40, v)] m
  vec : VecAt m.dmem v p1 cap1 len
  rbp : reg m .rbp = fr 96 m0 + 88#64
  r14 : reg m .r14 = v
  r15 : (reg m .r15).toNat = len
  le : (reg m .rbx).toNat ≤ 32

/-- What the function's run reaches: the contract's return, or a stop. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (v p : BitVec 64) (cap len : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ProbePost rt S σ0 v p cap len m0 st.data) ∨ TopoOut st

end

public section

section
variable [Host] {rt : Runtime} {S Sl Sr k : Nat} {σ0 σ : RtState} {v p p1 fd : BitVec 64} {cap cap1 len : Nat}
  {R L : List Blk} {m0 m : MachineData} {ex ex' : List (Nat × BitVec 64)} {st : MachineState}

omit [Host] in
theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu]

omit [Host] in
/-- The kept words of the frame are above the buffer. -/
theorem kept_ge {x : BitVec 64} {o : Nat} (h : o ∈ kept 96 pu [(40, x)]) : 40 ≤ o ∧ o ≤ 96 := by
  simp only [kept, pu, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  omega

/-- The word at `40`, as a walk's state has it. -/
theorem vec_kn {d : Nat} (h : St rt S σ0 (bufBlk p cap) v R m0 96 pu d σ L [(40, v)] m) {Ys : List Blk}
    {ret : BitVec 64} : ∀ i < 8, m.dmem.get? ((ienv 96 m0 v Ys m ret).base 0 + BitVec.ofNat 64 (40 + i)) =
      some (byteOf ((Sym.ptr 1 0).eval (ienv 96 m0 v Ys m ret)) i) := by
  rw [show (Sym.ptr 1 0).eval (ienv 96 m0 v Ys m ret) = v from BitVec.add_zero v]
  exact WordAt.bytes (h.fr.saved (40, v) (List.mem_append_left _ (List.mem_singleton_self _)))

/-- **A walk of the function**, `xs` its ranges besides `ys`. -/
theorem walk (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 96 ≤ S) {d : Nat}
    (hC : St rt S σ0 (bufBlk p cap) v R m0 96 pu d σ L ex st.data) {i : Nat} (j : Nat) (xs : List Blk) {xz : List Nat}
    (hxz : xs.map (·.2) = xz) (hxs : ∀ r ∈ xs, Rdy S m0 st.data v r) {regs : List (Reg64 × Sym)} {kx : List Write}
    {lv : List Leaf} (hw : run code jumpTargets cuts i (iocut 96 (4 :: 8 :: xz) regs lx (cpyW :: kx)) = some lv)
    (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true)
    (hr : AllOf (fun q ↦ st.data.regs.get64 q.1 =
      q.2.eval (ienv 96 m0 v (ys fd ++ xs) st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hk : ∀ w ∈ kx, ∀ i < w.n, st.data.dmem.get? ((ienv 96 m0 v (ys fd ++ xs) st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (ienv 96 m0 v (ys fd ++ xs) st.data (Host.addrOf (k + j)).toBitVec)) i))
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk 96 [24, 8] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk 96 (kept 96 pu ex') lim = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', Lf rt S σ0 (bufBlk p cap) v R m0 96 pu σ L ex' (ienv 96 m0 v (ys fd ++ xs) st.data
      (Host.addrOf (k + j)).toBitVec) st.data lim k lf st' → Eventually (step1 Host.exe) Q st') lv) :
    Eventually (step1 Host.exe) Q st := by
  subst hxz
  have hcpy : ("memcpy" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  refine St.step hp hw he hS hC j (ys fd ++ xs) rfl (fun r hr ↦ ?_) hpc hj hr ⟨rfl, trivial⟩ (fun w hw ↦ ?_) lim hlim
    hlo hsub hms cont
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [ys, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact he.rdy hC.body.kept (List.mem_append_right _ (List.mem_singleton_self _))
      · exact he.slot hC.body.kept hcpy
    · exact hxs r hr
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact slot_known hC.body.at_ hcpy
    · exact hk w hw

/-- The registers in the loop. -/
theorem Lp.regs (h : Lp rt S σ0 v p cap len fd R m0 8 σ m) {Ys : List Blk} {ret : BitVec 64} :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (ienv 96 m0 v (ys fd ++ Ys) m ret)) regsL :=
  ⟨h.st.fr.rsp, h.rbp, h.r12, h.r13, h.r14, h.r15.trans (BitVec.add_zero _).symm, trivial⟩

/-- The registers after it. -/
theorem Md.regs (h : Md rt S σ0 v p cap len R m0 σ p1 cap1 m) {Ys : List Blk} {ret : BitVec 64} :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (ienv 96 m0 v (ys fd ++ Ys) m ret)) regsM :=
  ⟨h.st.fr.rsp, h.rbp, h.r14.trans (BitVec.add_zero _).symm, trivial⟩

/-- The leaf of a walk in the loop: the state at the next cut, or at a call. -/
theorem Lp.leaf (h : Lp rt S σ0 v p cap len fd R m0 8 σ st.data)
    (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 96 ≤ S) {Ys : List Blk} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} {lf : Leaf} {st' : MachineState}
    (f : Lf rt S σ0 (bufBlk p cap) v R m0 96 pu σ (bufBlk p cap) [(40, v)] (ienv 96 m0 v (ys fd ++ Ys) st.data ret)
      st.data lim k lf st') (hlo : limOk 96 [24, 8] lim = true)
    (hv : (vmiss 0 lim && vmiss 8 lim && vmiss 16 lim) = true) (d : Nat)
    (h1 : lf.S.reg .rsp = some (.ptr 0 (d : Int))) (h2 : lf.S.reg .rbp = some (.ptr 0 88))
    (h3 : lf.S.reg .r12 = some (.label hrkOsTable)) (h4 : lf.S.reg .r13 = some (.label "read"))
    (h5 : lf.S.reg .r14 = some (.label "__errno_location")) (h6 : lf.S.reg .r15 = some (.ptr 6 0)) :
    Lp rt S σ0 v p cap len fd R m0 d σ st'.data where
  st := f.st d h1
  vec := he.vkeep hS f.same hlo hv h.vec
  rbp := f.hm.regs .rbp _ h2
  r12 := f.hm.regs .r12 _ h3
  r13 := f.hm.regs .r13 _ h4
  r14 := f.hm.regs .r14 _ h5
  r15 := (f.hm.regs .r15 _ h6).trans (BitVec.add_zero _)

/-- The loop's state after a call that keeps the callee-saved registers. -/
theorem Lp.back {σ' : RtState} {m' : MachineData} (h : Lp rt S σ0 v p cap len fd R m0 0 σ m) (hs : ∀ r, calleeSaved r = true → reg m' r = reg m r)
    (h1 : St rt S σ0 (bufBlk p cap) v R m0 96 pu 8 σ' (bufBlk p cap) [(40, v)] m') (h2 : VecAt m'.dmem v p cap len) :
    Lp rt S σ0 v p cap len fd R m0 8 σ' m' :=
  ⟨h1, h2, (hs .rbp rfl).trans h.rbp, (hs .r12 rfl).trans h.r12, (hs .r13 rfl).trans h.r13,
    (hs .r14 rfl).trans h.r14, (hs .r15 rfl).trans h.r15⟩

/-- R15 loaded with the length. -/
theorem len_eval {S1 : SState} {m' : MachineData} {Ys : List Blk} {ret : BitVec 64}
    (hm : Match (ienv 96 m0 v Ys m ret) S1 m') (h : S1.reg .r15 = some (.load 1 16 8))
    (hv : VecAt m.dmem v p1 cap1 len) : (reg m' .r15).toNat = len := by
  have h1 : reg m' .r15 = BitVec.ofNat 64 len := (hm.regs .r15 _ h).trans (load_word rfl hv.2.2.1)
  have h2 := hv.2.2.2
  have h3 : cap1 < 2 ^ 64 := hv.1.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **From `58`**: the new length, and the return. -/
theorem from58 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 96 ≤ S)
    (hM : Md rt S σ0 v p cap len R m0 σ p1 cap1 st.data) (hroom : len + (reg st.data .rbx).toNat ≤ cap1)
    (hpc : st.pc = Host.addrOf (k + 58)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st := by
  refine walk hp he hS hM.st 0 [] rfl (fun _ h ↦ nomatch h) w58 hpc rfl hM.regs (fun _ h ↦ nomatch h) [(1, 16, 24)]
    (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st' f ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3⟩ := f.ret he hM.st.fr rfl (by decide +kernel) (by decide +kernel) saved_all (.refl _)
  have hcl : cap1 < 2 ^ 64 := hM.vec.1.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  have hsum : (reg st.data .rbx + reg st.data .r15).toNat = len + (reg st.data .rbx).toNat := by
    have h1 := hM.r15
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  have w16 := word_written f.hm (r := 1) (o := 16) (n := 8) (b := v) (sz := 24) rfl (by decide)
    (v := .bin .add .W64 (.reg .rbx) (.reg .r15)) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [add64, show (Sym.reg .rbx).eval (ienv 96 m0 v (ys fd ++ []) st.data (Host.addrOf (k + 0)).toBitVec) =
    reg st.data .rbx from rfl, show (Sym.reg .r15).eval (ienv 96 m0 v (ys fd ++ []) st.data
      (Host.addrOf (k + 0)).toBitVec) = reg st.data .r15 from rfl, hsum] at w16
  have h0 : v + BitVec.ofNat 64 0 = v := BitVec.add_zero _
  have w0 := he.vword hS f.same rfl (o := 0) (x := cap1) (by decide) rfl (by rw [h0]; exact hM.vec.1)
  rw [h0] at w0
  have hdx : reg st'.data .rdx = reg st.data .rbx := regV f.hm .rdx (.reg .rbx)
  refine .done _ (.inl ⟨g1, g2, σ, p1, cap1, len + (reg st.data .rbx).toNat, g3,
    ⟨w0, he.vword hS f.same rfl (o := 8) (by decide) rfl hM.vec.2.1, w16, hroom⟩,
    .inl ⟨regV f.hm .rax (.lit 0), by rw [hdx], by rw [hdx]; exact hM.le⟩⟩)

/-- **From `52`**: the bytes read are copied behind the `Vec`'s. -/
theorem from52 (hp : NativeRustcX64.Placed code k) (hcpy : MemcpySpec rt Sl) (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0)
    (hS : 96 + Sl ≤ S) (hM : Md rt S σ0 v p cap len R m0 σ p1 cap1 st.data) (hn : (reg st.data .rbx).toNat ≠ 0)
    (hroom : len + (reg st.data .rbx).toNat ≤ cap1) (hpc : st.pc = Host.addrOf (k + 52)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st := by
  have hS' : 96 ≤ S := by omega
  refine walk hp he hS' hM.st 58 [] rfl (fun _ h ↦ nomatch h) w52 hpc rfl hM.regs (fun _ h ↦ nomatch h) [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 f ↦ ?_, trivial⟩
  have h1 := f.st 0 (by decide +kernel)
  have hv1 := he.vkeep hS' f.same rfl rfl hM.vec
  have hbx : reg st1.data .rbx = reg st.data .rbx := regK f.hm .rbx
  have h15 : reg st1.data .r15 = reg st.data .r15 := regK f.hm .r15
  have hdx : reg st1.data .rdx = reg st.data .rbx := regV f.hm .rdx (.reg .rbx)
  have hsi : reg st1.data .rsi = fr 96 m0 + BitVec.ofNat 64 8 := regV f.hm .rsi (.ptr 0 8)
  have hdi : reg st1.data .rdi = p1 + BitVec.ofNat 64 len := by
    refine (regV f.hm .rdi (.bin .add .W64 (.reg .r15) (.load 1 8 8))).trans ?_
    rw [add64, show (Sym.load 1 8 8).eval _ = p1 from (load_word rfl hM.vec.2.1).trans (ofNat_self p1), BitVec.add_comm,
      show (Sym.reg .r15).eval _ = BitVec.ofNat 64 len from by rw [← hM.r15]; exact (ofNat_self _).symm]
  -- The destination, in the `Vec`'s block.
  have hb : (p1, cap1) ∈ bufBlk p1 cap1 := by
    rw [bufBlk, ite_eq_right (by omega)]
    exact List.mem_singleton_self _
  have hblk := h1.body.blk he.pre he.ok.2.2 h1.rsp0 hS hb
  have hd := callerBytes_sub hblk (o := len) (k := (reg st.data .rbx).toNat) (by omega) hroom
  have hsr := (h1.outOk he hS (o := 8) (n := (reg st.data .rbx).toNat) (by decide) (by omega)
    (by have := hM.le; omega)).1
  have hin : ∀ q, InRange (p1 + BitVec.ofNat 64 len) (reg st.data .rbx).toNat q → InBlks (bufBlk p1 cap1) q :=
    fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_off hq
      rw [addr_add]
      exact ⟨_, hb, inRange_at hblk.2.1 (by omega)⟩
  have hz : ∀ q, InBlks (bufBlk p1 cap1) q → ¬ scratchRet m0 S q := fun q hq hs ↦
    zone_off_stack he.pre he.ok.2.2 hs (h1.body.zone q hq)
  have hpre := h1.callPre he hS rfl
  refine Eventually.bind (Spec.apply hcpy f.pc.1 ⟨?_, hpre.1.1, .of_rt (by call_rule hpre.2.1) hpre.1 fun q hq ↦ by
    rw [hdi, hdx] at hq
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact (hd.2.2 i hi).1⟩) fun st2 ⟨g1, g2, g3, g4⟩ ↦ ?_
  · unfold MemcpyPre
    simp only [hdi, hsi, hdx]
    refine ⟨StackOk.mono hpre.1.1 (Nat.zero_le _), hd.1, hsr.1, hd.2.1, hsr.2.1, ?_, ?_⟩
    · refine (apart_of_off (by omega) (by omega) hsr.2.1 hd.2.1 fun i hi hq ↦ hz _ (hin _ hq) ?_).symm
      rw [addr_add]
      exact frame_scr he.stk hS' (by have := hM.le; omega)
    · refine (apart_of_off (by decide) (by omega) hpre.1.1.2.1 hd.2.1 fun i hi hq ↦ hz _ (hin _ hq) ?_).symm
      rw [h1.rsp0]
      exact frame_scr he.stk hS' (by omega)
  obtain ⟨hsv, hs2⟩ := memcpy_same g3
  rw [hdi, hdx] at hs2
  -- The state after the call.
  have hB2 := h1.body.write he.wr hsv.2 hs2 fun q hq ↦ hq.imp (fun h ↦ .inl (h1.scr he hS h)) (hin q)
  have hcall : ∀ o, 8 ≤ o → o < 96 + 8 → ¬ (scratch st1.data Sl (fr 96 m0 + BitVec.ofNat 64 o) ∨
      InRange (p1 + BitVec.ofNat 64 len) (reg st.data .rbx).toNat (fr 96 m0 + BitVec.ofNat 64 o)) := fun o h8 ho hq ↦ by
    refine hq.elim (fun h ↦ ?_) fun h ↦ hz _ (hin _ h) (frame_scr he.stk hS' ho)
    exact call_avoid (G := NoG) (tk := []) h1.body he.pre he.ok.2.2 h1.rsp0 hS (fun _ h ↦ absurd h not_inBlks_nil) h8 ho
      (fun h ↦ h) (.inr (.inl h))
  have hF2 := h1.fr.call (b := 8) hsv.1 g2 g4 hs2 rfl hcall rfl
  -- The header's words.
  have hvw : ∀ i < 24, ¬ (scratch st1.data Sl (v + BitVec.ofNat 64 i) ∨
      InRange (p1 + BitVec.ofNat 64 len) (reg st.data .rbx).toNat (v + BitVec.ofNat 64 i)) := fun i hi hq ↦ by
    rcases hq with h | h
    · refine (he.io.out.1.2.2 i hi).2 ?_
      have h2 := h1.scr he hS h
      rw [scratch_iff he.stk.1] at h2
      rw [scratchRet_iff he.stk.1 he.stk.2.1]
      omega
    · exact (he.wr.1 _ (.inr (.inl (inRange_at he.io.out.1.2.1 hi)))).2 (h1.body.zone _ (hin _ h))
  have hv2 : VecAt st2.data.dmem v p1 cap1 len := by
    obtain ⟨a, b, c, d⟩ := hv1
    refine ⟨a.of_off hs2 fun i hi ↦ hvw i (by omega), b.of_off hs2 fun i hi ↦ ?_, c.of_off hs2 fun i hi ↦ ?_, d⟩
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact hvw _ (by omega)
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
      exact hvw _ (by omega)
  have hbx2 : reg st2.data .rbx = reg st.data .rbx := (hsv.1 .rbx rfl).trans hbx
  refine from58 hp he hS' ⟨⟨hB2, hF2⟩, hv2, (hsv.1 .rbp rfl).trans (regV f.hm .rbp (.ptr 0 88)),
    (hsv.1 .r14 rfl).trans ((regV f.hm .r14 (.ptr 1 0)).trans (BitVec.add_zero _)), ?_, by rw [hbx2]; exact hM.le⟩
    (by rw [hbx2]; exact hroom) (g1.trans f.pc.2)
  rw [show reg st2.data .r15 = reg st.data .r15 from (hsv.1 .r15 rfl).trans h15]
  exact hM.r15

/-- **From `83`**: the `Vec` has no room for the bytes read, so it grows first. -/
theorem from83 (hp : NativeRustcX64.Placed code k) (hcpy : MemcpySpec rt Sl) (hres : ReserveStdSpec rt Sr)
    (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 96 + Sl ≤ S) (hSr : 96 + Sr ≤ S)
    (hM : Md rt S σ0 v p cap len R m0 σ p cap st.data) (hroom : cap < len + (reg st.data .rbx).toNat)
    (h32 : (reg st.data .rbx).toNat ≤ 32)
    (hpc : st.pc = Host.addrOf (k + 83)) : Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st := by
  have hS' : 96 ≤ S := by omega
  have hle := hM.vec.2.2.2
  refine walk hp he hS' hM.st 90 [] rfl (fun _ h ↦ nomatch h) w83 hpc rfl hM.regs (fun _ h ↦ nomatch h) [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 f ↦ ?_, trivial⟩
  have s1 := f.st 0 (by decide +kernel)
  have hv1 := he.vkeep hS' f.same rfl rfl hM.vec
  have ha := he.args s1 hSr
  have hdi : reg st1.data .rdi = v := (regV f.hm .rdi (.ptr 1 0)).trans (BitVec.add_zero _)
  have hsi : (reg st1.data .rsi).toNat = len := (congrArg BitVec.toNat (regV f.hm .rsi (.reg .r15))).trans hM.r15
  have hdx : reg st1.data .rdx = reg st.data .rbx := regV f.hm .rdx (.reg .rbx)
  have hbx : reg st1.data .rbx = reg st.data .rbx := regK f.hm .rbx
  have hGv : ∀ q, InRange v 16 q → InRange v 24 q := fun q hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  have hnil : ∀ l : List Blk, l.Perm (l ++ []) := fun l ↦ .of_eq (List.append_nil l).symm
  refine Eventually.bind (Reserve.stop_apply (hres σ cap p) f.pc.1 ⟨s1.callOk he hSr rfl (hnil _), ?_, ?_, ?_, ?_, ?_,
    regV f.hm .rcx (.lit 1), regV f.hm .r8 (.lit 1), by rw [hsi]; exact hle, by
      rw [hdx]; exact fun h ↦ absurd h (by omega)⟩) fun st2 hq ↦ ?_
  · rw [hdi]
    refine ⟨?_, fun l hl i hi hq ↦ ha.out.2 l hl i hi (hGv _ hq)⟩
    have := callerBytes_sub ha.out.1 (o := 0) (k := 16) (by decide) (by decide)
    rwa [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero _] at this
  · rw [hdi]
    exact fun i hi ↦ ha.off (v, 24) List.mem_cons_self i (show i < 24 by omega)
  · rw [hdi]
    exact hv1.1
  · rw [hdi]
    exact hv1.2.1
  · rw [hsi, hdx]
    exact hroom
  rcases hq with ⟨g1, g2, σ', cap', p', e, w0, w8, hge, -⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  rw [hdi] at e w0 w8
  rw [hsi, hdx] at hge
  have s2 := s1.call he hSr e g2 (hnil _) (fun q hq ↦ .inl (.inr (.inl (hGv q hq)))) (fun _ h ↦ h) rfl
    fun o ho i hi hq ↦ by
      have := kept_ge ho
      obtain ⟨j, hj, hq⟩ := inRange_off hq
      exact (he.io.out.1.2.2 j (by omega)).2 (hq ▸ frame_scr he.stk hS' (by omega))
  rw [List.append_nil] at s2
  have w16 := s1.vcall he hSr e (hnil _) (o := 16) (by decide) (fun i hi hq ↦ by
    have hnw := he.io.out.1.2.1
    unfold NoWrap at hnw
    rw [Sym.inRange_iff (show NoWrap v 16 by unfold NoWrap; omega), toNat_add_of_lt (by omega)] at hq
    omega) hv1.2.2.1
  have hsv := e.post.1.1
  have hbx2 : reg st2.data .rbx = reg st.data .rbx := (hsv .rbx rfl).trans hbx
  have hv2 : VecAt st2.data.dmem v p' cap' len := ⟨w0, w8, w16, by omega⟩
  have h14 : reg st2.data .r14 = v := (hsv .r14 rfl).trans ((regV f.hm .r14 (.ptr 1 0)).trans (BitVec.add_zero _))
  have hbp : reg st2.data .rbp = fr 96 m0 + 88#64 := (hsv .rbp rfl).trans (regV f.hm .rbp (.ptr 0 88))
  refine walk hp he hS' s2 0 [] rfl (fun _ h ↦ nomatch h) w90 (g1.trans f.pc.2) rfl
    ⟨s2.fr.rsp, hbp, h14.trans (BitVec.add_zero _).symm, trivial⟩ (fun _ h ↦ nomatch h) [] (by decide +kernel) rfl
    (fun _ h ↦ h) rfl ⟨fun st3 f3 ↦ ?_, trivial⟩
  have hbx3 : reg st3.data .rbx = reg st.data .rbx := (regK f3.hm .rbx).trans hbx2
  exact from52 hp hcpy he hS ⟨f3.st 8 (by decide +kernel), he.vkeep hS' f3.same rfl rfl hv2,
    regV f3.hm .rbp (.ptr 0 88), (regV f3.hm .r14 (.ptr 1 0)).trans (BitVec.add_zero _),
    len_eval f3.hm (by decide +kernel) hv2, by rw [hbx3]; exact hM.le⟩ (by rw [hbx3]; omega) (by rw [hbx3]; exact hge)
    f3.pc

/-- **After a failed read**: `errno` says whether std reads again. -/
theorem failed (hp : NativeRustcX64.Placed code k) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 96 ≤ S) {e : BitVec 64}
    (hL : Lp rt S σ0 v p cap len fd R m0 8 σ st.data) (hax : reg st.data .rax = e) (hen : ErrnoOwned σ st.data.dmem e)
    (hpc : st.pc = Host.addrOf (k + 26))
    {Q : MachineState → Prop} (hQ : ∀ s, Goal rt S σ0 v p cap len m0 s → Q s)
    (again : ∀ st', st'.pc = Host.addrOf (k + 17) → Lp rt S σ0 v p cap len fd R m0 8 σ st'.data →
      OwnSame σ st.data st'.data → Interrupted st.data.dmem e → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  -- What follows once `OS_FUNCTIONS` is std's table.
  have from30 : ∀ st', st'.pc = Host.addrOf (k + 30) → Lp rt S σ0 v p cap len fd R m0 8 σ st'.data →
      OwnSame σ st.data st'.data → WordAt st'.data.dmem osf 8 (la hrkOsTable).toNat →
      reg st'.data .rbx = ((BitVec.ofNat 64 (wordOf st.data.dmem e 4)).setWidth 32).signExtend 64 →
      Eventually (step1 Host.exe) Q st' := fun st1 hpc1 hL1 ho1 hosf hbx ↦ by
    refine walk hp he hS hL1.st 34 [] rfl (fun _ h ↦ nomatch h) w30 hpc1 rfl hL1.regs (fun w hw ↦ ?_) [(0, 0, 8)]
      (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st2 f ↦ ?_, trivial⟩
    · rw [List.mem_singleton] at hw
      subst hw
      refine WordAt.bytes ?_
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hosf
    have hL2 := hL1.leaf he hS f rfl rfl 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have ho2 := f.own he hL1.st.body hS rfl
    have hdi : reg st2.data .rdi = ((reg st1.data .rbx).setWidth 32).setWidth 64 :=
      regV f.hm .rdi (.un .trunc .W32 (.reg .rbx))
    refine hL2.st.intr hi he hS f.pc fun st3 g1 s3 g3 hs3 g6 ↦ ?_
    have hL3 : Lp rt S σ0 v p cap len fd R m0 8 σ st3.data := hL2.back hs3.1 s3 (by rw [g3]; exact hL2.vec)
    have ho3 : OwnSame σ st.data st3.data := (ho1.trans ho2).trans fun q _ ↦ by rw [g3]
    -- `errno`, as the test saw it.
    have hin : (reg st3.data .rax).setWidth 8 ≠ 0#8 → Interrupted st.data.dmem e := fun h ↦ by
      have h4 : (reg st2.data .rdi).setWidth 32 = 4#32 := Classical.byContradiction fun hc ↦ h (g6.mpr hc)
      rw [hdi, hbx] at h4
      exact errno_four h4
    refine walk hp he hS hL3.st 0 [] rfl (fun _ h ↦ nomatch h) w34 g1 rfl hL3.regs (fun _ h ↦ nomatch h)
      [] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st4 f4 ↦ ?_, fun st4 f4 ↦ ?_, trivial⟩
    · have hne := of_decide_eq_false (zero8.symm.trans (of_not_t f4.hc.1))
      exact again st4 f4.pc (hL3.leaf he hS f4 rfl rfl 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) (ho3.trans (f4.own he hL3.st.body hS rfl))
        (hin hne)
    · obtain ⟨r1, r2, r3⟩ := f4.ret he hL3.st.fr rfl (by decide +kernel) (by decide +kernel) saved_all (.refl _)
      refine .done _ (hQ _ (.inl ⟨r1, r2, σ, p, cap, len, r3, he.vkeep hS f4.same rfl rfl hL3.vec,
        .inr ⟨regV f4.hm .rax (.lit 1), ?_, rfl⟩⟩))
      unfold IoErrOk
      rw [regV f4.hm .rdx (.bin .or .W64 (.bin .shl .W64 (.reg .rbx) (.lit 32)) (.lit 2)), PerfCores.tag_code]
      decide
  -- The test of `OS_FUNCTIONS`.
  have hrd := he.errno hL.st.body hen
  have hld : (Sym.un (.sext .W32) .W64 (.load 8 0 4)).eval (ienv 96 m0 v (ys fd ++ [(e, 4)]) st.data
      (Host.addrOf (k + 0)).toBitVec) = ((BitVec.ofNat 64 (wordOf st.data.dmem e 4)).setWidth 32).signExtend 64 :=
    errno_load rfl hen.1
  refine walk hp he hS hL.st 0 [(e, 4)] rfl (fun r hr ↦ ?_) w26 hpc rfl
    ⟨hax.trans (BitVec.add_zero _).symm, hL.regs⟩ (fun _ h ↦ nomatch h) [(2, 0, 8)] (by decide +kernel) rfl
    (fun _ h ↦ h) rfl ⟨fun st1 f ↦ ?_, fun st1 f ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact hrd
  · refine from30 st1 f.pc (hL.leaf he hS f rfl rfl 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) (f.own he hL.st.body hS rfl) ?_
      ((regV f.hm .rbx _).trans hld)
    have := word_written f.hm (r := 2) (o := 0) (n := 8) (b := osf) (sz := 8) rfl (by decide)
      (v := .label hrkOsTable) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rwa [show osf + BitVec.ofNat 64 0 = osf from BitVec.add_zero _] at this
  · refine from30 st1 f.pc (hL.leaf he hS f rfl rfl 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) (f.own he hL.st.body hS rfl) ?_
      ((regV f.hm .rbx _).trans hld)
    exact (osf_tab rfl (he.ws_win hL.st.body.kept (osf, 8) (by simp [ws])).2.1 (of_eq (of_not_f f.hc.1))).of_agree
      fun i hi ↦ f.within [] (by decide +kernel) _ fun ⟨_, h, _⟩ ↦ nomatch h

/-- **The entry**: the prologue, to the loop. -/
theorem entry (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 (bufBlk p cap) (reg m0 .rsi) [(reg m0 .rdi, 4)] R m0) (hS : 96 ≤ S)
    (hv : VecAt m0.dmem (reg m0 .rsi) p cap len) {Q : MachineState → Prop}
    (cont : ∀ st, Lp rt S σ0 (reg m0 .rsi) p cap len (reg m0 .rdi) R m0 8 σ0 st.data → st.pc = Host.addrOf (k + 17) →
      Eventually (step1 Host.exe) Q st) : Eventually (step1 Host.exe) Q ⟨m0, Host.addrOf (k + 0)⟩ := by
  refine St.enter (pu := pu) hp wEntry he hS 0 (ys (reg m0 .rdi)) rfl (fun r hr ↦ ?_) rfl
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩ ⟨rfl, trivial⟩
    (fun w hw ↦ ?_) [(0, 8, 96)] (by decide +kernel) rfl ⟨fun st f ↦ ?_, trivial⟩
  · simp only [ys, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact he.rdy kept_start (List.mem_append_right _ (List.mem_singleton_self _))
    · exact he.slot kept_start (by simp [runtimeSyms])
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known ⟨he.pre.2.1, he.pre.2.2.1, he.pre.2.2.2.2.1⟩ (by simp [runtimeSyms])
  have s1 := f.st 8 (by decide +kernel) (by decide +kernel)
  have w40 := word_written f.hm (r := 0) (o := 40) (n := 8) (b := fr 96 m0) (sz := 104) rfl (by decide)
    (v := .ptr 1 0) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show (Sym.ptr 1 0).eval (ienv 96 m0 (reg m0 .rsi) (ys (reg m0 .rdi)) m0 (Host.addrOf (k + 0)).toBitVec) =
    reg m0 .rsi from BitVec.add_zero _] at w40
  exact cont st ⟨⟨s1.body, s1.fr.add w40⟩, he.vkeep hS f.same rfl rfl hv, regV f.hm .rbp (.ptr 0 88),
    regV f.hm .r12 (.label hrkOsTable), regV f.hm .r13 (.label "read"), regV f.hm .r14 (.label "__errno_location"),
    (regV f.hm .r15 (.ptr 6 0)).trans (BitVec.add_zero _)⟩ f.pc

/-- **The read loop.** A read that fails with `EINTR` is made again (`ask_loop`). -/
theorem loop (hp : NativeRustcX64.Placed code k) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    {e : BitVec 64} (hread : ReadAnySpec rt Sl e) (herr : ErrnoLocationSpec rt Sl e)
    (hcpy : MemcpySpec rt Sl) (hres : ReserveStdSpec rt Sr) (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0)
    (hS : 96 + Sl ≤ S) (hSr : 96 + Sr ≤ S) : ∀ σ (st : MachineState),
      Lp rt S σ0 v p cap len fd R m0 8 σ st.data → st.pc = Host.addrOf (k + 17) →
      Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st := by
  have hS' : 96 ≤ S := by omega
  intro σ st hL hpc
  refine ask_loop (e := e) (l := "read") (by decide) (a := Host.addrOf (k + 23)) (sp := fr 96 m0 + 8#64)
    (Inv := fun s ↦ ∃ σ, Lp rt S σ0 v p cap len fd R m0 8 σ s.data ∧ s.pc = Host.addrOf (k + 17)) (fun _ h ↦ .inr h) ?_ ⟨σ, hL, hpc⟩
  clear hL hpc
  intro st ⟨σ, hL, hpc⟩
  refine walk hp he hS' hL.st 23 [] rfl (fun _ h ↦ nomatch h) w17 hpc rfl hL.regs (fun _ h ↦ nomatch h) [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 f ↦ ?_, trivial⟩
  have hL1 := hL.leaf he hS' f rfl rfl 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hdx : (reg st1.data .rdx).toNat = 32 := congrArg BitVec.toNat (regV f.hm .rdx (.lit 32))
  have hsi : reg st1.data .rsi = fr 96 m0 + BitVec.ofNat 64 8 := regV f.hm .rsi (.ptr 0 8)
  refine .done _ (.inr ⟨f.pc.1, f.pc.2, by rw [hL1.st.fr.rsp0], errnoFrom herr (hL1.st.callPre he hS rfl), Eventually.bind ((hread σ).out f.pc.1 ⟨hL1.st.callPre he hS rfl, by rw [hdx]; decide, by
    rw [hdx, hsi]; exact (hL1.st.outOk he hS (by decide) (by decide) (by decide)).1⟩) fun st2 h2 ↦ ?_⟩)
  rcases h2 with ⟨g1, g2, g3, g4⟩ | h2
  swap
  · exact .done _ (.inl (.inr h2))
  refine .done _ (.inr ⟨g1.trans f.pc.2, g2.trans (by rw [hL1.st.fr.rsp0]), ?_⟩)
  rw [hdx, hsi] at g3
  unfold CountOk at g4
  rw [hdx] at g4
  obtain ⟨σ1, e1⟩ := eff_of_io g3
  have hL2 : Lp rt S σ0 v p cap len fd R m0 8 σ1 st2.data := hL1.back e1.post.1.1
    (hL1.st.call he hS e1 g2 (.refl _) (fun q hq ↦ .inl (.inl (he.frame_wr hS' (by decide) hq))) (fun _ h ↦ h) rfl
      fun o ho i hi ↦ he.frame_miss hS' (by decide) (by have := kept_ge ho; omega)
        (.inr (by have := kept_ge ho; omega)))
    (hL1.st.vkeep he hS e1 (.refl _) (fun i hi ↦ he.vframe hS' (by decide) hi) hL1.vec)
  have hvk : ∀ w ∈ [(⟨0, 40, 8, .ptr 1 0⟩ : Write)], ∀ i < w.n, st2.data.dmem.get? ((ienv 96 m0 v (ys fd ++ [])
      st2.data (Host.addrOf (k + 0)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval
        (ienv 96 m0 v (ys fd ++ []) st2.data (Host.addrOf (k + 0)).toBitVec)) i) := fun w hw ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact vec_kn hL2.st
  have hneg : BitVec.ofNat 64 18446744073709551615 = -1#64 := ofNat_neg1 (by decide)
  have hle := hL2.vec.2.2.2
  have hcl : cap < 2 ^ 64 := hL2.vec.1.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  refine walk hp he hS' hL2.st 0 [] rfl (fun _ h ↦ nomatch h) w23 (g1.trans f.pc.2) rfl hL2.regs hvk []
      (by decide +kernel)
    rfl (fun _ h ↦ h) rfl ?_
  obtain ⟨env, hEnv⟩ : ∃ env, env = ienv 96 m0 v (ys fd ++ []) st2.data (Host.addrOf (k + 0)).toBitVec := ⟨_, rfl⟩
  have ecap : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 cap := by
    rw [hEnv]
    exact load_word (BitVec.add_zero v) hL2.vec.1
  have elen : (Sym.load 1 16 8).eval env = BitVec.ofNat 64 len := by
    rw [hEnv]
    exact load_word rfl hL2.vec.2.2.1
  have eax : (Sym.reg .rax).eval env = reg st2.data .rax := by rw [hEnv]; rfl
  have efree : ((Sym.bin .sub .W64 (.load 1 0 8) (.load 1 16 8)).eval env).toNat = cap - len := by
    have h1 : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
    have h2 : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [sub64, ecap, elen, toNat_sub_of_le' (by omega), h1, h2]
  -- A count: the state after the loop.
  have md : ∀ {lf : Leaf} {st' : MachineState}, Lf rt S σ0 (bufBlk p cap) v R m0 96 pu σ1 (bufBlk p cap) [(40, v)]
      (ienv 96 m0 v (ys fd ++ []) st2.data (Host.addrOf (k + 0)).toBitVec) st2.data [] k lf st' →
      lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → lf.S.reg .rbp = some (.ptr 0 88) →
      lf.S.reg .r14 = some (.ptr 1 0) → lf.S.reg .r15 = some (.load 1 16 8) → lf.S.reg .rbx = some (.reg .rax) →
      (reg st2.data .rax).toNat ≤ 32 →
      Md rt S σ0 v p cap len R m0 σ1 p cap st'.data ∧ reg st'.data .rbx = reg st2.data .rax :=
    fun f h1 h2 h3 h4 h5 h6 ↦
      have hbx : _ = reg st2.data .rax := f.hm.regs .rbx _ h5
      ⟨⟨f.st 8 h1, he.vkeep hS' f.same rfl rfl hL2.vec, f.hm.regs .rbp _ h2,
        (f.hm.regs .r14 _ h3).trans (BitVec.add_zero _), len_eval f.hm h4 hL2.vec,
        Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat hbx)) h6⟩, hbx⟩
  have cnt : (SBool.not (.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval env = true →
      (reg st2.data .rax).toNat ≤ 32 := fun h ↦ g4.resolve_left fun h1 ↦
    of_ne (of_not_t h) (eax.trans (h1.trans hneg.symm))
  refine ⟨fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, trivial⟩ <;>
    have hc := f3.hc <;> rw [← hEnv] at hc
  · -- A count above the buffer's size.
    have h1 := cnt hc.2.1
    have h2 := HashSet.le64 (of_not_t hc.1)
    rw [eax, show ((Sym.lit 33).eval env).toNat = 33 by rw [Sym.eval]; decide] at h2
    omega
  · -- No room.
    obtain ⟨hM, hbx⟩ := md f3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (cnt hc.2.2.1)
    have h1 := of_decide_eq_true (above64.symm.trans hc.1)
    rw [efree, eax] at h1
    exact Eventually.mono (from83 hp hcpy hres he hS hSr hM (by rw [hbx]; omega) (by rw [hbx]; exact cnt hc.2.2.1) f3.pc) fun _ ↦ .inl
  · obtain ⟨hM, hbx⟩ := md f3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (cnt hc.2.2.2.1)
    have h1 := of_decide_eq_false (above64.symm.trans hc.2.1)
    rw [efree, eax] at h1
    exact Eventually.mono (from58 hp he hS' hM (by rw [hbx]; omega) f3.pc) fun _ ↦ .inl
  · obtain ⟨hM, hbx⟩ := md f3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (cnt hc.2.2.2.1)
    have h1 := of_decide_eq_false (above64.symm.trans hc.2.1)
    have h2 := HashSet.ne64 hc.1
    rw [efree, eax] at h1
    rw [eax] at h2
    exact Eventually.mono (from52 hp hcpy he hS hM (by rw [hbx]; exact fun h ↦ h2 (BitVec.eq_of_toNat_eq h)) (by rw [hbx]; omega) f3.pc) fun _ ↦ .inl
  · -- `-1`.
    have hax : reg st2.data .rax = -1#64 := eax.symm.trans ((of_eq (of_not_f hc.1)).trans hneg)
    have hL3 := hL2.leaf he hS' f3 rfl rfl 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have ho3 := f3.own he hL2.st.body hS' rfl
    refine walk hp he hS' hL3.st 26 [] rfl (fun _ h ↦ nomatch h) w25 f3.pc rfl hL3.regs (fun _ h ↦ nomatch h)
      [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st4 f4 ↦ ?_, trivial⟩
    have hL4 := hL3.leaf he hS' f4 rfl rfl 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have ho4 := ho3.trans (f4.own he hL3.st.body hS' rfl)
    refine hL4.st.errno herr he hS rfl f4.pc rfl hL4.vec fun st5 g1' s5 hax5 hown ho5 hsv5 hv5 ↦ ?_
    refine failed hp hi he hS' (hL4.back hsv5.1 s5 hv5) hax5 hown g1' (fun _ ↦ .inl) fun st6 g6 hL6 ho6 hin ↦ ?_
    have hin2 : Interrupted st2.data.dmem e := by
      unfold Interrupted at hin ⊢
      exact (wordOf_congr fun i hi ↦ (ho4.trans ho5) _ (hown.2.2 i hi)).symm.trans hin
    exact .done _ (.inr ⟨.inr (.inl ⟨rfl, hax, hin2⟩), σ1, hL6, g6⟩)

end

/-- **`small_probe_read::<&File>` meets its contract**, with 96 bytes of stack besides its calls'. -/
theorem probe_spec [Host] {k ki : Nat} (hp : NativeRustcX64.Placed code k)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) {rt : Runtime} {S Sl Sr : Nat}
    {e : BitVec 64} (hread : ReadAnySpec rt Sl e) (herr : ErrnoLocationSpec rt Sl e) (hcpy : MemcpySpec rt Sl)
    (hres : ReserveStdSpec rt Sr) (hS : 96 + Sl ≤ S) (hSr : 96 + Sr ≤ S) : ProbeRefSpec rt S := by
  intro σ0 p cap len m0 ⟨h1, h2, h3⟩
  obtain ⟨R, hR⟩ := h1.2.1
  have hS' : 96 ≤ S := by omega
  rw [show Kraken.label! probeRefLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have he : Ent rt S σ0 (bufBlk p cap) (reg m0 .rsi) [(reg m0 .rdi, 4)] R m0 := ⟨h1, hR, h2⟩
  refine entry hp he hS' h3 fun st hL hpc ↦ ?_
  exact loop hp hi hread herr hcpy hres he hS hSr σ0 st hL hpc

#guard_axioms probe_spec

end

end ProverAsm.Runtime.Topo.Read.ProbeRef
