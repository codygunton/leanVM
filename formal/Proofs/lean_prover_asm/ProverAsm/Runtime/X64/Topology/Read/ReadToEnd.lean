module

public import ProverAsm.Runtime.X64.Topology.External
public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.Topology.Read.Contract
public import ProverAsm.Runtime.X64.Topology.Read.ReadSpecs
public import ProverAsm.Runtime.X64.Topology.Read.ReadToEndWalks
public import ProverAsm.Runtime.X64.Topology.Read.Reserve
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.Read.ReadToEndWalks

/-!
# `default_read_to_end::<&std::fs::File>` meets its contract

Each round of the loop reads at least one byte into the `Vec` or returns, so the `Vec`'s length grows, and it stays
below `2 ^ 64`: the induction is on what is left of that. So the loop ends whatever the file holds, an endless one too:
the `Vec` cannot grow any more, and the code returns an error. A read that fails with `EINTR` is made again
(`ask_loop`).

R12 is the end of the bytes that std knows to be initialized. It is at most the capacity (`Ini`): a growth and a probe
set it to the length, and a read makes it no larger. So the bounds check of the slice up to it never fails.

`Hd` is a state of the loop with the address of the `Vec` in R13, `Rd` one around the call of `read`.
-/

namespace ProverAsm.Runtime.Topo.Read.ToEnd

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.ReadToEnd (code jumpTargets)

@[expose] public section

/-- The pushed registers. -/
def pu : List (Reg64 × Nat) := [(.rbx, 96), (.r12, 104), (.r13, 112), (.r14, 120), (.r15, 128), (.rbp, 136)]

/-- The frame's kept words in the loop: the address of the descriptor, the most that one read asks for. -/
abbrev exH (fd M : BitVec 64) : List (Nat × BitVec 64) := [(88, M), (56, fd)]

/-- The words around a read: also the length at the entry, the address of the `Vec` and the end of the initialized
bytes. -/
abbrev exR (fd l0 v X : BitVec 64) : List (Nat × BitVec 64) := [(56, fd), (64, l0), (80, v), (48, X)]

/-- The new capacity: twice the old one, or 32 bytes more than the length. -/
def newS : Sym := .ite (.and (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 32))
  (.bin .add .W64 (.reg .r14) (.reg .r14)))) (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .rbx) (.lit 32))
    (.bin .add .W64 (.reg .r14) (.reg .r14))))) (.bin .add .W64 (.reg .rbx) (.lit 32)) (.bin .add .W64 (.reg .r14)
        (.reg .r14))

/-- All ones, if the size hint is none, else zero. -/
def onesS : Sym := .bin .sub .W64 (.lit 0) (.ite (.cmp .ult .W8 (.bin .merge .W8 (.load 0 32 8)
  (.bin .and .W8 (.load 0 32 8) (.lit 1))) (.lit 1)) (.lit 1) (.lit 0))

/-- The most that one read asks for, after a read that did not fill its bytes, without a size hint. -/
def orS : Sym := .bin .or .W64 (.load 0 88 8) onesS

/-- The size hint, 1024 bytes more. -/
def hintS : Sym := .bin .add .W64 (.reg .rcx) (.lit 1024)

/-- What it is above a multiple of 8192. -/
def restS : Sym := .bin .and .W32 (.un .trunc .W32 hintS) (.lit 8191)

/-- The most that the first read asks for: the hint, rounded up to a multiple of 8192. -/
def askS : Sym := .ite (.cmp .eq .W64 (.bin .and .W64 restS restS) (.lit 0)) hintS
  (.ite (.not (.cmp .ult .W64 (.bin .add .W64 (.lit 9216) (.bin .sub .W64 (.reg .rcx) restS)) hintS))
    (.bin .add .W64 (.lit 9216) (.bin .sub .W64 (.reg .rcx) restS)) (.lit 8192))

/-- **A state of the loop**: the `Vec` is `len1` of `cap1` bytes at `p1`; it had `len` at the entry. -/
structure Hd [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (v p : BitVec 64) (cap len : Nat) (fd : BitVec 64)
    (R : List Blk) (m0 : MachineData) (d : Nat) (σ : RtState) (p1 : BitVec 64) (cap1 len1 : Nat) (m : MachineData) :
    Prop where
  st : ∃ M, M ≠ 0#64 ∧ St rt S σ0 (bufBlk p cap) v R m0 144 pu d σ (bufBlk p1 cap1) (exH fd M) m
  vec : VecAt m.dmem v p1 cap1 len1
  rbp : reg m .rbp = fr 144 m0 + 136#64
  r13 : reg m .r13 = v
  r15 : (reg m .r15).toNat = len
  ge : len ≤ len1

/-- The length and the capacity in registers. -/
def Lc (cap1 len1 : Nat) (m : MachineData) : Prop := (reg m .rbx).toNat = len1 ∧ (reg m .r14).toNat = cap1

/-- **The initialized bytes end in the `Vec`'s block.** -/
def Ini (cap1 : Nat) (m : MachineData) : Prop := (reg m .r12).toNat ≤ cap1

/-- **A state around a read** of R13 bytes to the end of the `Vec`'s, for which there is room. -/
structure Rd [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (v p : BitVec 64) (cap len : Nat) (fd : BitVec 64)
    (R : List Blk) (m0 : MachineData) (l0 M X : BitVec 64) (d : Nat) (σ : RtState) (p1 : BitVec 64) (cap1 len1 : Nat)
    (m : MachineData) : Prop where
  st : St rt S σ0 (bufBlk p cap) v R m0 144 pu d σ (bufBlk p1 cap1) ((88, M) :: exR fd l0 v X) m
  vec : VecAt m.dmem v p1 cap1 len1
  rbp : reg m .rbp = fr 144 m0 + 136#64
  r15 : reg m .r15 = p1 + BitVec.ofNat 64 len1
  lc : Lc cap1 len1 m
  pos : 0 < (reg m .r13).toNat
  room : len1 + (reg m .r13).toNat ≤ cap1
  l0 : l0.toNat = len
  ge : len ≤ len1
  mne : M ≠ 0#64
  ini : X.toNat ≤ cap1

/-- What the function's run reaches: the contract's return, or a stop. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (v p : BitVec 64) (cap len : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ToEndPost rt S σ0 v p cap len m0 st.data) ∨ TopoOut st

/-- **What the loop does from a longer `Vec`**: the induction's hypothesis at `len1`. -/
def More [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (v p : BitVec 64) (cap len : Nat) (fd : BitVec 64)
    (R : List Blk) (m0 : MachineData) (len1 : Nat) : Prop :=
  ∀ σ p2 cap2 len2 (st : MachineState), len1 < len2 → Hd rt S σ0 v p cap len fd R m0 8 σ p2 cap2 len2 st.data →
    (st.pc = Host.addrOf (k + 66) ∧ Lc cap2 len2 st.data ∧ Ini cap2 st.data) ∨ st.pc = Host.addrOf (k + 76) →
    Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st

end

public section

section
variable [Host] {rt : Runtime} {S Sl Sg Sp k : Nat} {σ0 σ : RtState} {v p p1 fd l0 M X : BitVec 64}
  {cap cap1 len len1 : Nat} {R L : List Blk} {m0 m : MachineData} {ex ex' : List (Nat × BitVec 64)} {st : MachineState}

omit [Host] in
theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu]

omit [Host] in
theorem keptH {o : Nat} (h : o ∈ kept 144 pu (exH fd M)) : 56 ≤ o ∧ o ≤ 144 := by
  simp only [kept, pu, exH, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  omega

omit [Host] in
theorem keptG {x : BitVec 64} {o : Nat} (h : o ∈ kept 144 pu ((64, x) :: exH fd M)) : 56 ≤ o ∧ o ≤ 144 := by
  simp only [kept, pu, exH, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  omega

omit [Host] in
theorem keptR {o : Nat} (h : o ∈ kept 144 pu ((88, M) :: exR fd l0 v X)) : 48 ≤ o ∧ o ≤ 144 := by
  simp only [kept, pu, exR, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  omega

omit [Host] in
/-- A capacity and a length are words. -/
theorem vec_lt {d : DataMem} (h : VecAt d v p1 cap1 len1) : cap1 < 2 ^ 64 ∧ len1 ≤ cap1 :=
  ⟨h.1.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide), h.2.2.2⟩

/-- **A walk of the function**, `xs` its ranges besides the descriptor. -/
theorem walk (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 144 ≤ S) {d : Nat}
    (hC : St rt S σ0 (bufBlk p cap) v R m0 144 pu d σ L ex st.data) (hfd : (56, fd) ∈ ex) {i : Nat} (j : Nat)
    (xs : List Blk) {xz : List Nat}
    (hxz : xs.map (·.2) = xz) (hxs : ∀ r ∈ xs, Rdy S m0 st.data v r) {regs : List (Reg64 × Sym)} {kx : List Write}
    {lv : List Leaf} (hw : run code jumpTargets cuts i (iocut 144 (4 :: xz) regs [] (fdW :: kx)) = some lv)
    (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true)
    (hr : AllOf (fun q ↦ st.data.regs.get64 q.1 =
      q.2.eval (ienv 144 m0 v ((fd, 4) :: xs) st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hk : ∀ w ∈ kx, ∀ i < w.n, st.data.dmem.get? ((ienv 144 m0 v ((fd, 4) :: xs) st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (ienv 144 m0 v ((fd, 4) :: xs) st.data (Host.addrOf (k + j)).toBitVec)) i))
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk 144 [24, 8] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk 144 (kept 144 pu ex') lim = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', Lf rt S σ0 (bufBlk p cap) v R m0 144 pu σ L ex' (ienv 144 m0 v ((fd, 4) :: xs)
        st.data
      (Host.addrOf (k + j)).toBitVec) st.data lim k lf st' → Eventually (step1 Host.exe) Q st') lv) :
    Eventually (step1 Host.exe) Q st := by
  subst hxz
  refine St.step hp hw he hS hC j ((fd, 4) :: xs) rfl (fun r hr ↦ ?_) hpc hj hr trivial (fun w hw ↦ ?_) lim hlim
    hlo hsub hms cont
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact he.rdy hC.body.kept (List.mem_append_right _ (List.mem_singleton_self _))
    · exact hxs r hr
  · rcases List.mem_cons.mp hw with rfl | hw
    · show ∀ i < 8, st.data.dmem.get? (fr 144 m0 + BitVec.ofNat 64 (56 + i)) =
        some (byteOf ((Sym.ptr 6 0).eval (ienv 144 m0 v ((fd, 4) :: xs) st.data (Host.addrOf (k + j)).toBitVec)) i)
      rw [show (Sym.ptr 6 0).eval (ienv 144 m0 v ((fd, 4) :: xs) st.data (Host.addrOf (k + j)).toBitVec) = fd from
        BitVec.add_zero fd]
      exact WordAt.bytes (hC.fr.saved (56, fd) (List.mem_append_left _ hfd))
    · exact hk w hw

/-- The address of the `Vec` in the frame. -/
theorem vec_kn {d : Nat} (h : St rt S σ0 (bufBlk p cap) v R m0 144 pu d σ L ex m) (hv : (80, v) ∈ ex) {Ys : List Blk}
    {ret : BitVec 64} : ∀ i < 8, m.dmem.get? ((ienv 144 m0 v Ys m ret).base 0 + BitVec.ofNat 64 (80 + i)) =
      some (byteOf ((Sym.ptr 1 0).eval (ienv 144 m0 v Ys m ret)) i) := by
  rw [show (Sym.ptr 1 0).eval (ienv 144 m0 v Ys m ret) = v from BitVec.add_zero v]
  exact WordAt.bytes (h.fr.saved (80, v) (List.mem_append_left _ hv))

theorem Hd.regs (h : Hd rt S σ0 v p cap len fd R m0 8 σ p1 cap1 len1 m) {Ys : List Blk} {ret : BitVec 64} :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (ienv 144 m0 v Ys m ret)) regsV :=
  let ⟨_, _, h1⟩ := h.st
  ⟨h.r13.trans (BitVec.add_zero _).symm, h1.fr.rsp, h.rbp, trivial⟩

omit [Host] in
theorem Ini.of_reg {m1 : MachineData} (h : Ini cap1 m) (h' : reg m1 .r12 = reg m .r12) : Ini cap1 m1 := by
  unfold Ini
  rw [h']
  exact h

omit [Host] in
/-- R12 holds the length. -/
theorem Ini.of_len {m1 : MachineData} (h' : (reg m1 .r12).toNat = len1) (h : len1 ≤ cap1) : Ini cap1 m1 :=
  h'.trans_le h

theorem Rd.regs (h : Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ p1 cap1 len1 m) {Ys : List Blk} {ret : BitVec 64} :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (ienv 144 m0 v Ys m ret)) regsB :=
  ⟨h.st.fr.rsp, h.rbp, trivial⟩

/-- The loop's state at a leaf that writes neither the header nor the kept words. -/
theorem Hd.leaf {lim : List (Nat × Nat × Nat)} {lf : Leaf} {st' : MachineState} {Ys : List Blk} {ret : BitVec 64}
    (hv : VecAt m.dmem v p1 cap1 len1) (h15 : (reg m .r15).toNat = len) (hge : len ≤ len1) (hM : M ≠ 0#64)
    (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 144 ≤ S)
    (f : Lf rt S σ0 (bufBlk p cap) v R m0 144 pu σ (bufBlk p1 cap1) (exH fd M) (ienv 144 m0 v Ys m ret) m lim k lf st')
    (hlo : limOk 144 [24, 8] lim = true) (hvm : (vmiss 0 lim && vmiss 8 lim && vmiss 16 lim) = true) (d : Nat)
    (h1 : lf.S.reg .rsp = some (.ptr 0 (d : Int))) (h2 : lf.S.reg .rbp = some (.ptr 0 136))
    (h3 : lf.S.reg .r13 = some (.ptr 1 0)) (h4 : lf.S.reg .r15 = some (.reg .r15)) :
    Hd rt S σ0 v p cap len fd R m0 d σ p1 cap1 len1 st'.data where
  st := ⟨M, hM, f.st d h1⟩
  vec := he.vkeep hS f.same hlo hvm hv
  rbp := f.hm.regs .rbp _ h2
  r13 := (f.hm.regs .r13 _ h3).trans (BitVec.add_zero _)
  r15 := (congrArg BitVec.toNat (f.hm.regs .r15 _ h4)).trans h15
  ge := hge

/-- **The header after a walk that writes its length.** -/
theorem hdr_len {m1 : MachineData} {lim : List (Nat × Nat × Nat)} {Ys : List Blk} {ret : BitVec 64} {x : Nat}
    (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 144 ≤ S)
    (hs : SameOutside m.dmem m1.dmem (InLim (ienv 144 m0 v Ys m ret) lim)) (hl : limOk 144 [24, 8] lim = true)
    (hvm : (vmiss 0 lim && vmiss 8 lim) = true) (hv : VecAt m.dmem v p1 cap1 len1)
    (h16 : WordAt m1.dmem (v + 16#64) 8 x) (hx : x ≤ cap1) : VecAt m1.dmem v p1 cap1 x := by
  rw [Bool.and_eq_true] at hvm
  have h0 : v + BitVec.ofNat 64 0 = v := BitVec.add_zero _
  have w0 := he.vword hS hs hl (o := 0) (x := cap1) (by decide) hvm.1 (by rw [h0]; exact hv.1)
  rw [h0] at w0
  exact ⟨w0, he.vword hS hs hl (o := 8) (by decide) hvm.2 hv.2.1, h16, hx⟩

/-- The state around a read at a leaf that keeps its registers; `lim'` is what the leaf writes. -/
theorem Rd.leaf' (h : Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ p1 cap1 len1 m) {ex' : List (Nat × BitVec 64)}
    {lim lim' : List (Nat × Nat × Nat)} {lf : Leaf} {st' : MachineState} {Ys : List Blk} {ret : BitVec 64} {d : Nat}
    (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 144 ≤ S)
    (f : Lf rt S σ0 (bufBlk p cap) v R m0 144 pu σ (bufBlk p1 cap1) ex' (ienv 144 m0 v Ys m ret) m lim k lf st')
    (hw : SameOutside m.dmem st'.data.dmem (InLim (ienv 144 m0 v Ys m ret) lim'))
    (hs : St rt S σ0 (bufBlk p cap) v R m0 144 pu d σ (bufBlk p1 cap1) ((88, M) :: exR fd l0 v X) st'.data)
    (hlo : limOk 144 [24, 8] lim' = true) (hvm : (vmiss 0 lim' && vmiss 8 lim' && vmiss 16 lim') = true)
    (h2 : lf.S.reg .rbp = some (.ptr 0 136)) (h5 : keepsAll [.rbx, .r13, .r14, .r15] lf.S = true) :
    Rd rt S σ0 v p cap len fd R m0 l0 M X d σ p1 cap1 len1 st'.data := by
  have hk : ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], reg st'.data r = reg m r := fun r hr ↦
    f.hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp h5 r hr))
  have h13 := hk .r13 (by simp)
  exact ⟨hs, he.vkeep hS hw hlo hvm h.vec, f.hm.regs .rbp _ h2, (hk .r15 (by simp)).trans h.r15,
    ⟨(congrArg BitVec.toNat (hk .rbx (by simp))).trans h.lc.1, (congrArg BitVec.toNat (hk .r14 (by simp))).trans
        h.lc.2⟩,
    by rw [h13]; exact h.pos, by rw [h13]; exact h.room, h.l0, h.ge, h.mne, h.ini⟩

theorem Rd.leaf (h : Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ p1 cap1 len1 m) {lim : List (Nat × Nat × Nat)}
    {lf : Leaf} {st' : MachineState} {Ys : List Blk} {ret : BitVec 64}
    (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 144 ≤ S)
    (f : Lf rt S σ0 (bufBlk p cap) v R m0 144 pu σ (bufBlk p1 cap1) ((88, M) :: exR fd l0 v X)
      (ienv 144 m0 v Ys m ret) m lim k lf st')
    (hlo : limOk 144 [24, 8] lim = true) (hvm : (vmiss 0 lim && vmiss 8 lim && vmiss 16 lim) = true) (d : Nat)
    (h1 : lf.S.reg .rsp = some (.ptr 0 (d : Int))) (h2 : lf.S.reg .rbp = some (.ptr 0 136))
    (h5 : keepsAll [.rbx, .r13, .r14, .r15] lf.S = true) :
    Rd rt S σ0 v p cap len fd R m0 l0 M X d σ p1 cap1 len1 st'.data :=
  h.leaf' he hS f f.same (f.st d h1) hlo hvm h2 h5

/-- The state around a read after a call. -/
theorem Rd.back {σ' : RtState} {m' : MachineData} (h : Rd rt S σ0 v p cap len fd R m0 l0 M X 0 σ p1 cap1 len1 m)
    (hs : ∀ r, calleeSaved r = true → reg m' r = reg m r)
    (h1 : St rt S σ0 (bufBlk p cap) v R m0 144 pu 8 σ' (bufBlk p1 cap1) ((88, M) :: exR fd l0 v X) m')
    (h2 : VecAt m'.dmem v p1 cap1 len1) : Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ' p1 cap1 len1 m' := by
  have h13 : reg m' .r13 = reg m .r13 := hs .r13 rfl
  exact ⟨h1, h2, (hs .rbp rfl).trans h.rbp, (hs .r15 rfl).trans h.r15,
    ⟨(congrArg BitVec.toNat (hs .rbx rfl)).trans h.lc.1, (congrArg BitVec.toNat (hs .r14 rfl)).trans h.lc.2⟩,
    by rw [h13]; exact h.pos, by rw [h13]; exact h.room, h.l0, h.ge, h.mne, h.ini⟩

/-! ## The header's words in a walk -/

/-- The header's three words, loaded. -/
theorem loads (hv : VecAt m.dmem v p1 cap1 len1) {Ys : List Blk} {ret : BitVec 64} :
    (Sym.load 1 0 8).eval (ienv 144 m0 v Ys m ret) = BitVec.ofNat 64 cap1 ∧
      (Sym.load 1 8 8).eval (ienv 144 m0 v Ys m ret) = p1 ∧
      (Sym.load 1 16 8).eval (ienv 144 m0 v Ys m ret) = BitVec.ofNat 64 len1 :=
  ⟨load_word (BitVec.add_zero v) hv.1, (load_word rfl hv.2.1).trans (ofNat_self p1), load_word rfl hv.2.2.1⟩

/-- The free bytes, from registers or loads. -/
theorem free_val {env : Env} {a b : Sym} (ha : (a.eval env).toNat = cap1) (hb : (b.eval env).toNat = len1)
    (hle : len1 ≤ cap1) : ((Sym.bin .sub .W64 a b).eval env).toNat = cap1 - len1 := by
  rw [sub64, toNat_sub_of_le' (by omega), ha, hb]

/-! ## A probe -/

/-- **A probe's return**: the `Vec` may have moved; it is longer by the bytes read. -/
theorem probed (hpr : ProbeRefSpec rt Sp) (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 144 + Sp ≤ S)
    (h : Hd rt S σ0 v p cap len fd R m0 0 σ p1 cap1 len1 st.data) {j : Nat}
    (hpc : st.pc = Kraken.label! probeRefLabel ∧ retOf st.data = Host.addrOf (k + j)) (hdi : reg st.data .rdi = fd)
    (hsi : reg st.data .rsi = v)
    (cont : ∀ (st' : MachineState) σ' p2 cap2 len2, st'.pc = Host.addrOf (k + j) →
      Hd rt S σ0 v p cap len fd R m0 8 σ' p2 cap2 len2 st'.data →
      ((reg st'.data .rax = 0#64 ∧ len2 = len1 + (reg st'.data .rdx).toNat) ∨
        (reg st'.data .rax = 1#64 ∧ IoErrOk (reg st'.data .rdx) ∧ len2 = len1)) →
      Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st := by
  have hS' : 144 ≤ S := by omega
  obtain ⟨M, hM, h1⟩ := h.st
  have hnil : ∀ l : List Blk, l.Perm (l ++ []) := fun l ↦ .of_eq (List.append_nil l).symm
  refine Eventually.bind (TopoOrOut.call (hpr σ p1 cap1 len1) hpc.1 ⟨h1.callOk he hS rfl (hnil _), ?_, ?_⟩)
    fun st' hq ↦ ?_
  · rw [hdi, hsi]
    exact he.args h1 hS
  · rw [hsi]
    exact h.vec
  rcases hq with ⟨g1, g2, σ', p2, cap2, len2, e, hv, hr⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  rw [hsi] at e hv
  have h2 := h1.call he hS e g2 (hnil _) (fun q hq ↦ .inl (.inr hq)) (fun _ h ↦ h) rfl fun o ho i hi ↦
    he.iow_frame hS' (by have := keptH ho; omega)
  rw [List.append_nil] at h2
  have hsv := e.post.1.1
  refine cont st' σ' p2 cap2 len2 (g1.trans hpc.2) ⟨⟨M, hM, h2⟩, hv, (hsv .rbp rfl).trans h.rbp,
    (hsv .r13 rfl).trans h.r13, (congrArg BitVec.toNat (hsv .r15 rfl)).trans h.r15, ?_⟩ (hr.imp (fun h ↦ ⟨h.1, h.2.1⟩)
        id)
  have := h.ge
  omega

/-! ## A read -/

/-- **After a failed read**: `errno` says whether std reads again. -/
theorem failed (hp : NativeRustcX64.Placed code k) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 144 ≤ S) {e : BitVec 64}
    (hL : Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ p1 cap1 len1 st.data) (hax : reg st.data .rax = e)
    (hen : ErrnoOwned σ st.data.dmem e) (hpc : st.pc = Host.addrOf (k + 172))
    {Q : MachineState → Prop} (hQ : ∀ s, Goal rt S σ0 v p cap len m0 s → Q s)
    (again : ∀ st', st'.pc = Host.addrOf (k + 163) → Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ p1 cap1 len1 st'.data →
      OwnSame σ st.data st'.data → Interrupted st.data.dmem e →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hfd : (56, fd) ∈ (88, M) :: exR fd l0 v X := by simp [exR]
  have h80 : (80, v) ∈ (88, M) :: exR fd l0 v X := by simp [exR]
  have hvk : ∀ {m : MachineData} {d : Nat}, St rt S σ0 (bufBlk p cap) v R m0 144 pu d σ (bufBlk p1 cap1)
      ((88, M) :: exR fd l0 v X) m → ∀ {Ys : List Blk} {ret : BitVec 64}, ∀ w ∈ [vecW], ∀ i < w.n,
        m.dmem.get? ((ienv 144 m0 v Ys m ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
          some (byteOf (w.v.eval (ienv 144 m0 v Ys m ret)) i) := fun {_ _} h {_ _} w hw ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact vec_kn h h80
  -- What follows once `OS_FUNCTIONS` is std's table.
  have from177 : ∀ st', st'.pc = Host.addrOf (k + 177) →
      Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ p1 cap1 len1 st'.data → OwnSame σ st.data st'.data →
      WordAt st'.data.dmem osf 8 (la hrkOsTable).toNat →
      reg st'.data .r12 = ((BitVec.ofNat 64 (wordOf st.data.dmem e 4)).setWidth 32).signExtend 64 →
      Eventually (step1 Host.exe) Q st' := fun st1 hpc1 hL1 ho1 hosf hbx ↦ by
    refine walk (ex' := (88, M) :: exR fd l0 v X) hp he hS hL1.st hfd 181 [] rfl (fun _ h ↦ nomatch h) w177 hpc1 rfl
      hL1.regs (fun w hw ↦ ?_) [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st2 f ↦ ?_, trivial⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact vec_kn hL1.st h80
      rw [List.mem_singleton] at hw
      subst hw
      refine WordAt.bytes ?_
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hosf
    have hL2 := hL1.leaf he hS f rfl rfl 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have ho2 := f.own he hL1.st.body hS rfl
    have hdi : reg st2.data .rdi = ((reg st1.data .r12).setWidth 32).setWidth 64 :=
      regV f.hm .rdi (.un .trunc .W32 (.reg .r12))
    refine hL2.st.intr hi he hS f.pc fun st3 g1 s3 g3 hs3 g6 ↦ ?_
    have hL3 : Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ p1 cap1 len1 st3.data := hL2.back hs3.1 s3
      (by rw [g3]; exact hL2.vec)
    have ho3 : OwnSame σ st.data st3.data := (ho1.trans ho2).trans fun q _ ↦ by rw [g3]
    have hin : (reg st3.data .rax).setWidth 8 ≠ 0#8 → Interrupted st.data.dmem e := fun h ↦ by
      have h4 : (reg st2.data .rdi).setWidth 32 = 4#32 := Classical.byContradiction fun hc ↦ h (g6.mpr hc)
      rw [hdi, hbx] at h4
      exact errno_four h4
    refine walk (ex' := (88, M) :: exR fd l0 v X) hp he hS hL3.st hfd 0 [] rfl (fun _ h ↦ nomatch h) w181 g1 rfl hL3.regs
      (hvk hL3.st) [(1, 16, 24)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st4 f4 ↦ ?_, fun st4 f4 ↦ ?_, trivial⟩
    · have hne := of_decide_eq_false (zero8.symm.trans (of_not_t f4.hc.1))
      have hs4 := f4.keep he hL3.st hS [] (by decide +kernel) rfl (fun _ h ↦ h) rfl (d' := 8) (by decide +kernel)
      exact again st4 f4.pc (hL3.leaf' he hS f4 (f4.within [] (by decide +kernel)) hs4 rfl rfl (by decide +kernel)
        (by decide +kernel)) (ho3.trans (f4.own he hL3.st.body hS rfl))
        (hin hne)
    · obtain ⟨r1, r2, r3⟩ := f4.ret he hL3.st.fr rfl (by decide +kernel) (by decide +kernel) saved_all (.refl _)
      have w16 := word_written f4.hm (r := 1) (o := 16) (n := 8) (b := v) (sz := 24) rfl (by decide)
        (v := .reg .rbx) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      rw [show (Sym.reg .rbx).eval (ienv 144 m0 v [(fd, 4)] st3.data (Host.addrOf (k + 0)).toBitVec) =
        reg st3.data .rbx from rfl, hL3.lc.1] at w16
      refine .done _ (hQ _ (.inl ⟨r1, r2, σ, p1, cap1, len1, r3, hdr_len he hS f4.same rfl rfl hL3.vec w16 hL3.vec.2.2.2,
          hL3.ge,
        .inr ⟨regV f4.hm .rax (.lit 1), ?_⟩⟩))
      unfold IoErrOk
      rw [regV f4.hm .rdx (.bin .or .W64 (.bin .shl .W64 (.reg .r12) (.lit 32)) (.lit 2)), PerfCores.tag_code]
      decide
  -- The test of `OS_FUNCTIONS`.
  have hrd := he.errno hL.st.body hen
  have hld : (Sym.un (.sext .W32) .W64 (.load 7 0 4)).eval (ienv 144 m0 v [(fd, 4), (e, 4)] st.data
      (Host.addrOf (k + 0)).toBitVec) = ((BitVec.ofNat 64 (wordOf st.data.dmem e 4)).setWidth 32).signExtend 64 :=
    errno_load rfl hen.1
  refine walk (ex' := (88, M) :: exR fd l0 v X) hp he hS hL.st hfd 0 [(e, 4)] rfl (fun r hr ↦ ?_) w172 hpc rfl
    ⟨hax.trans (BitVec.add_zero _).symm, hL.regs⟩ (hvk hL.st) [(2, 0, 8)] (by decide +kernel) rfl
    (fun _ h ↦ h) rfl ⟨fun st1 f ↦ ?_, fun st1 f ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact hrd
  · refine from177 st1 f.pc (hL.leaf he hS f rfl rfl 8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (f.own he hL.st.body hS rfl) ?_ ((regV f.hm .r12 _).trans hld)
    have := word_written f.hm (r := 2) (o := 0) (n := 8) (b := osf) (sz := 8) rfl (by decide)
      (v := .label hrkOsTable) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rwa [show osf + BitVec.ofNat 64 0 = osf from BitVec.add_zero _] at this
  · refine from177 st1 f.pc (hL.leaf he hS f rfl rfl 8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (f.own he hL.st.body hS rfl) ?_ ((regV f.hm .r12 _).trans hld)
    exact (osf_tab rfl (he.ws_win hL.st.body.kept (osf, 8) (by simp [ws])).2.1 (of_eq (of_not_f f.hc.1))).of_agree
      fun i hi ↦ f.within [] (by decide +kernel) _ fun ⟨_, h, _⟩ ↦ nomatch h

omit [Host] in
/-- The most that one read asks for never becomes `0`. -/
theorem ask_or {a b : BitVec 64} (h : a ≠ 0#64) : a ||| b ≠ 0#64 := fun h0 ↦ h (BitVec.eq_of_getLsbD_eq fun i hi ↦ by
  have h1 := congrArg (fun x : BitVec 64 ↦ x.getLsbD i) h0
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1
  rw [h1.1, BitVec.getLsbD_zero])

theorem ask_twice {env : Env} {a : Sym} (h : a.eval env ≠ 0#64)
    (hc : (SBool.not (.msb .W64 (.bin .and .W64 a a))).eval env = true) :
    (Sym.bin .add .W64 a a).eval env ≠ 0#64 := by
  have h1 := HashSet.not_true hc
  simp only [SBool.eval, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.and_self] at h1
  rw [add64]
  generalize a.eval env = x at h h1
  rw [BitVec.msb_eq_decide, decide_eq_false_iff_not] at h1
  intro h0
  have h2 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, show (0#64).toNat = 0 from rfl] at h2
  exact h (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))

/-- **The read.** One that fails with `EINTR` is made again (`ask_loop`). Else, at the end of the file the function returns, else it goes on
with a longer `Vec`. -/
theorem reads (hp : NativeRustcX64.Placed code k) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    {e : BitVec 64} (hread : ReadAnySpec rt Sl e) (herr : ErrnoLocationSpec rt Sl e)
    (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 144 + Sl ≤ S)
    (more : More rt S k σ0 v p cap len fd R m0 len1) : ∀ σ (st : MachineState),
      Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ p1 cap1 len1 st.data → st.pc = Host.addrOf (k + 163) →
      Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st := by
  have hS' : 144 ≤ S := by omega
  have hfd : (56, fd) ∈ (88, M) :: exR fd l0 v X := by simp [exR]
  have h80 : (80, v) ∈ (88, M) :: exR fd l0 v X := by simp [exR]
  intro σ st hL hpc
  refine ask_loop (e := e) (l := "read") (by decide) (a := Host.addrOf (k + 169)) (sp := fr 144 m0 + 8#64)
    (Inv := fun s ↦ ∃ σ, Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ p1 cap1 len1 s.data ∧ s.pc = Host.addrOf (k + 163)) (fun _ h ↦ .inr h) ?_ ⟨σ, hL, hpc⟩
  clear hL hpc
  intro st ⟨σ, hL, hpc⟩
  obtain ⟨hcl, hle⟩ := vec_lt hL.vec
  have hvk : ∀ {m : MachineData} {d : Nat} {σ : RtState}, St rt S σ0 (bufBlk p cap) v R m0 144 pu d σ (bufBlk p1 cap1)
      ((88, M) :: exR fd l0 v X) m → ∀ {Ys : List Blk} {ret : BitVec 64}, ∀ w ∈ [vecW], ∀ i < w.n,
        m.dmem.get? ((ienv 144 m0 v Ys m ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
          some (byteOf (w.v.eval (ienv 144 m0 v Ys m ret)) i) := fun {_ _ _} h {_ _} w hw ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact vec_kn h h80
  refine walk (ex' := (88, M) :: exR fd l0 v X) hp he hS' hL.st hfd 169 [] rfl (fun _ h ↦ nomatch h) w163 hpc rfl hL.regs
    (hvk hL.st) [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 f ↦ ?_, trivial⟩
  have hL1 := hL.leaf he hS' f rfl rfl 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hdx : reg st1.data .rdx = reg st1.data .r13 := (regV f.hm .rdx (.reg .r13)).trans (regK f.hm .r13).symm
  have hsi : reg st1.data .rsi = p1 + BitVec.ofNat 64 len1 := (regV f.hm .rsi (.reg .r15)).trans hL.r15
  have hpos := hL1.pos
  have hroom := hL1.room
  -- The free bytes at the end of the block.
  have hb : (p1, cap1) ∈ bufBlk p1 cap1 := by
    rw [bufBlk, ite_eq_right (by omega)]
    exact List.mem_singleton_self _
  have hblk := hL1.st.body.blk he.pre he.ok.2.2 hL1.st.rsp0 hS hb
  have hin : ∀ q, InRange (p1 + BitVec.ofNat 64 len1) (reg st1.data .r13).toNat q → InBlks (bufBlk p1 cap1) q :=
    fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_off hq
      rw [addr_add]
      exact ⟨_, hb, inRange_at hblk.2.1 (by omega)⟩
  refine .done _ (.inr ⟨f.pc.1, f.pc.2, by rw [hL1.st.fr.rsp0], errnoFrom herr (hL1.st.callPre he hS rfl), Eventually.bind ((hread σ).out f.pc.1 ⟨hL1.st.callPre he hS rfl, by rw [hdx]; exact hpos, by
    rw [hdx, hsi]; exact callerBytes_sub hblk hpos hroom⟩) fun st2 h2 ↦ ?_⟩)
  rcases h2 with ⟨g1, g2, g3, g4⟩ | h2
  swap
  · exact .done _ (.inl (.inr h2))
  refine .done _ (.inr ⟨g1.trans f.pc.2, g2.trans (by rw [hL1.st.fr.rsp0]), ?_⟩)
  rw [hdx, hsi] at g3
  unfold CountOk at g4
  rw [hdx] at g4
  obtain ⟨σ1, e1⟩ := eff_of_io g3
  have hoff := fun q hq ↦ he.blk_off hL1.st.body (hin q hq)
  have hL2 : Rd rt S σ0 v p cap len fd R m0 l0 M X 8 σ1 p1 cap1 len1 st2.data := hL1.back e1.post.1.1
    (hL1.st.call he hS e1 g2 (.refl _) (fun q hq ↦ .inr (hin q hq)) (fun _ h ↦ h) rfl
      fun o ho i hi hq ↦ (hoff _ hq).1 (frame_scr he.stk hS' (by have := keptR ho; omega)))
    (hL1.st.vkeep he hS e1 (.refl _) (fun i hi hq ↦ (hoff _ hq).2 (.inl (inRange_at he.io.out.1.2.1 hi))) hL1.vec)
  have h13 : reg st2.data .r13 = reg st1.data .r13 := e1.post.1.1 .r13 rfl
  have hneg : BitVec.ofNat 64 18446744073709551615 = -1#64 := ofNat_neg1 (by decide)
  refine walk (ex' := exR fd l0 v X) hp he hS' hL2.st hfd 0 [] rfl (fun _ h ↦ nomatch h) w169 (g1.trans f.pc.2) rfl
      hL2.regs
    (hvk hL2.st) [(0, 88, 96), (1, 16, 24)] (by decide +kernel) rfl (fun _ h ↦ List.mem_cons_of_mem _ h) rfl ?_
  generalize hEnv : ienv 144 m0 v [(fd, 4)] st2.data (Host.addrOf (k + 0)).toBitVec = env
  have eax : (Sym.reg .rax).eval env = reg st2.data .rax := hEnv ▸ rfl
  have ebx : ((Sym.reg .rbx).eval env).toNat = len1 := hEnv ▸ hL2.lc.1
  have eM : (Sym.load 0 88 8).eval env = M := by
    rw [← hEnv]
    exact hL2.st.fr.load (List.mem_append_left _ List.mem_cons_self)
  have el0 : (Sym.load 0 64 8).eval env = l0 := by
    rw [← hEnv]
    exact hL2.st.fr.load (List.mem_append_left _ (by simp [exR]))
  have eX : (Sym.load 0 48 8).eval env = X := by
    rw [← hEnv]
    exact hL2.st.fr.load (List.mem_append_left _ (by simp [exR]))
  -- A count.
  have cnt : (SBool.not (.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval env = true →
      (reg st2.data .rax).toNat ≤ (reg st1.data .r13).toNat := fun h ↦ g4.resolve_left fun h1 ↦
    of_ne (of_not_t h) (eax.trans (h1.trans hneg.symm))
  have esum : (reg st2.data .rax).toNat ≤ (reg st1.data .r13).toNat →
      ((Sym.bin .add .W64 (.reg .rax) (.reg .rbx)).eval env).toNat = len1 + (reg st2.data .rax).toNat := fun h ↦ by
    rw [add64, eax, BitVec.toNat_add, ebx, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  -- The state at the loop's head after a count.
  have hd : ∀ {lf : Leaf} {st' : MachineState} {M' : BitVec 64}, Lf rt S σ0 (bufBlk p cap) v R m0 144 pu σ1 (bufBlk p1
      cap1)
      (exR fd l0 v X) env st2.data [(0, 88, 96), (1, 16, 24)] k lf st' → M' ≠ 0#64 →
      WordAt st'.data.dmem (fr 144 m0 + BitVec.ofNat 64 88) 8 M'.toNat → (reg st2.data .rax).toNat ≤
        (reg st1.data .r13).toNat → (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env =
            false →
      lf.stop = .at 66 → lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → lf.S.reg .rbp = some (.ptr 0 136) →
      lf.S.reg .r13 = some (.ptr 1 0) → lf.S.reg .r15 = some (.load 0 64 8) →
      lf.S.reg .rbx = some (.bin .add .W64 (.reg .rax) (.reg .rbx)) → keepsAll [.r14] lf.S = true →
      lf.S.reg .r12 = some (.ite (.cmp .ult .W64 (.load 0 48 8) (.load 0 40 8)) (.load 0 48 8) (.load 0 40 8)) →
      ((List.range 8).all fun i ↦ findWrite 1 (16 + i) lf.S.mem == some (.bin .add .W64 (.reg .rax) (.reg .rbx), i)) =
        true → Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st' :=
    fun {lf st' M'} f hM w88 hc hz hstop h1 h2 h3 h4 h5 h6 h12 h7 ↦ by
      -- The initialized bytes' end: the smaller of the old one and the end of the bytes that the read may fill.
      have hin : Ini cap1 st'.data := by
        have h8 := HashSet.min_le (env := env) (a := .load 0 48 8) (b := .load 0 40 8)
        rw [eX] at h8
        unfold Ini
        rw [show reg st'.data .r12 = _ from f.hm.regs .r12 _ h12]
        exact Nat.le_trans h8 hL.ini
      subst hEnv
      have hne := HashSet.ne64 hz
      rw [eax] at hne
      have hne' : (reg st2.data .rax).toNat ≠ 0 := fun h ↦ hne (BitVec.eq_of_toNat_eq h)
      have w16 := word_written f.hm (r := 1) (o := 16) (n := 8) (b := v) (sz := 24) rfl (by decide)
        (v := .bin .add .W64 (.reg .rax) (.reg .rbx))
        (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp h7 i (List.mem_range.mpr hi)))
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      rw [esum hc] at w16
      have hpc' := f.pc
      rw [hstop] at hpc'
      have h8 := f.st 8 h1
      have h9 := h8.fr.add w88
      refine more σ1 p1 cap1 (len1 + (reg st2.data .rax).toNat) st' (by omega) ⟨⟨M', hM, h8.body, h9.sub fun q hq ↦ ?_⟩,
        hdr_len he hS' f.same rfl rfl hL2.vec w16 (by omega), f.hm.regs .rbp _ h2,
        (f.hm.regs .r13 _ h3).trans (BitVec.add_zero _),
        (congrArg BitVec.toNat ((f.hm.regs .r15 _ h4).trans el0)).trans hL.l0, by have := hL.ge; omega⟩
        (.inl ⟨hpc', ⟨(congrArg BitVec.toNat (f.hm.regs .rbx _ h5)).trans (esum hc), ?_⟩, hin⟩)
      · simp only [exH, exR, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with rfl | rfl <;> simp
      · exact (congrArg BitVec.toNat (f.hm.regs .r14 _ (of_decide_eq_true (List.all_eq_true.mp h6 _
          (List.mem_singleton_self _))))).trans hL2.lc.2
  -- The word at `88` where the walk writes it.
  have w88 : ∀ {lf : Leaf} {st' : MachineState}, Lf rt S σ0 (bufBlk p cap) v R m0 144 pu σ1 (bufBlk p1 cap1)
      (exR fd l0 v X) env st2.data [(0, 88, 96), (1, 16, 24)] k lf st' → ∀ x : Sym,
      ((List.range 8).all fun i ↦ findWrite 0 (88 + i) lf.S.mem == some (x, i)) = true →
      WordAt st'.data.dmem (fr 144 m0 + BitVec.ofNat 64 88) 8 (x.eval env).toNat := fun f x h ↦ by
    subst hEnv
    exact word_written f.hm (r := 0) (o := 88) (n := 8) (b := fr 144 m0) (sz := 152) rfl (by decide) (v := x)
      (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)))
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  refine ⟨fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, trivial⟩
  · -- The end of the file.
    have hz := HashSet.zero64 f3.hc.1
    rw [eax] at hz
    have hz' : (reg st2.data .rax).toNat = 0 := by rw [hz]; rfl
    have hsum := esum (by omega)
    subst hEnv
    obtain ⟨r1, r2, r3⟩ := f3.ret he hL2.st.fr rfl (by decide +kernel) (by decide +kernel) saved_all (.refl _)
    have w16 := word_written f3.hm (r := 1) (o := 16) (n := 8) (b := v) (sz := 24) rfl (by decide)
      (v := .bin .add .W64 (.reg .rax) (.reg .rbx)) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rw [hsum, hz', Nat.add_zero] at w16
    exact .done _ (.inl (.inl ⟨r1, r2, σ1, p1, cap1, len1, r3, hdr_len he hS' f3.same rfl rfl hL2.vec w16 hle, hL.ge,
      .inl (regV f3.hm .rax (.lit 0))⟩))
  · refine Eventually.mono (hd f3 ?_ (w88 f3 orS (by decide +kernel)) (cnt f3.hc.2.2.1) f3.hc.2.1 rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) fun _ ↦ .inl
    rw [show orS.eval env = (Sym.load 0 88 8).eval env ||| onesS.eval env from by
      simp only [orS, Sym.eval, BinOp.apply, low_W64, ext_W64], eM]
    exact ask_or hL.mne
  · -- The word at `88` is kept.
    refine Eventually.mono (hd f3 hL.mne ?_ (cnt f3.hc.2.2.2.1) f3.hc.2.2.1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) fun _ ↦ .inl
    subst hEnv
    exact (f3.keep he hL2.st hS' [(1, 16, 24)] (by decide +kernel) rfl (ex1 := (88, M) :: exR fd l0 v X) (fun _ h ↦ h) rfl
      (d' := 8) (by decide +kernel)).fr.saved (88, M) (List.mem_append_left _ List.mem_cons_self)
  · refine Eventually.mono (hd f3 (ask_twice (by rw [eM]; exact hL.mne) f3.hc.1) (w88 f3 (.bin .add .W64 (.load 0 88 8) (.load 0 88 8))
        (by decide +kernel)) (cnt f3.hc.2.2.2.2.1)
      f3.hc.2.2.2.1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) fun _ ↦ .inl
  · refine Eventually.mono (hd f3 ?_ (w88 f3 (.lit 18446744073709551615) (by decide +kernel)) (cnt f3.hc.2.2.2.2.1) f3.hc.2.2.2.1 rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) fun _ ↦ .inl
    rw [show (Sym.lit 18446744073709551615).eval env = -1#64 from hneg]
    decide
  · -- `-1`.
    have hax : reg st2.data .rax = -1#64 := eax.symm.trans ((of_eq (of_not_f f3.hc.1)).trans hneg)
    subst hEnv
    have hw3 := f3.within [] (by decide +kernel)
    have hL3 := hL2.leaf' he hS' f3 hw3 (f3.keep he hL2.st hS' [] (by decide +kernel) rfl (fun _ h ↦ h) rfl (d' := 8)
      (by decide +kernel)) rfl rfl (by decide +kernel) (by decide +kernel)
    have ho3 : OwnSame σ1 st2.data st3.data := f3.own he hL2.st.body hS' rfl
    refine walk (ex' := (88, M) :: exR fd l0 v X) hp he hS' hL3.st hfd 172 [] rfl (fun _ h ↦ nomatch h) w171 f3.pc rfl
      hL3.regs (hvk hL3.st) [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st4 f4 ↦ ?_, trivial⟩
    have hL4 := hL3.leaf he hS' f4 rfl rfl 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have ho4 := ho3.trans (f4.own he hL3.st.body hS' rfl)
    refine hL4.st.errno herr he hS rfl f4.pc rfl hL4.vec fun st5 g1' s5 hax5 hown ho5 hsv5 hv5 ↦ ?_
    refine failed hp hi he hS' (hL4.back hsv5.1 s5 hv5) hax5 hown g1' (fun _ ↦ .inl) fun st6 g6 hL6 ho6 hin ↦ ?_
    have hin2 : Interrupted st2.data.dmem e := by
      unfold Interrupted at hin ⊢
      exact (wordOf_congr fun i hi ↦ (ho4.trans ho5) _ (hown.2.2 i hi)).symm.trans hin
    exact .done _ (.inr ⟨.inr (.inl ⟨rfl, hax, hin2⟩), σ1, hL6, g6⟩)

/-! ## The rounds -/

omit [Host] in
/-- An error of the kind `OutOfMemory`. -/
theorem oom_ok : IoErrOk (BitVec.ofNat 64 163208757251) := by
  unfold IoErrOk
  decide

/-- `b < a`, as `jbe` after `cmp` denies it. -/
theorem below {env : Env} {a b : Sym} (h : (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env = false) :
    (b.eval env).toNat < (a.eval env).toNat := by
  rw [show (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env =
    ((SBool.cmp .ult .W64 a b).eval env || (SBool.cmp .eq .W64 a b).eval env) from rfl, Bool.or_eq_false_iff] at h
  have h1 := HashSet.le64 h.1
  have h2 := of_ne h.2
  exact Nat.lt_of_le_of_ne h1 fun h3 ↦ h2 (BitVec.eq_of_toNat_eq h3.symm)

/-- **From `131`**: there are at least 32 free bytes; the size of the read. The slice up to the end of the initialized
bytes is in the block, so its check passes. -/
theorem from131 (hp : NativeRustcX64.Placed code k) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    {e : BitVec 64} (hread : ReadAnySpec rt Sl e) (herr : ErrnoLocationSpec rt Sl e)
    (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 144 + Sl ≤ S)
    (more : More rt S k σ0 v p cap len fd R m0 len1) (hH : Hd rt S σ0 v p cap len fd R m0 8 σ p1 cap1 len1 st.data)
    (hlc : Lc cap1 len1 st.data) (hin : Ini cap1 st.data) (hfree : 32 ≤ cap1 - len1)
    (hpc : st.pc = Host.addrOf (k + 131)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st := by
  have hS' : 144 ≤ S := by omega
  obtain ⟨M, hM, h1⟩ := hH.st
  obtain ⟨hcl, hle⟩ := vec_lt hH.vec
  have hlim : limOk 144 [24, 8] [(0, 0, 8), (0, 40, 56), (0, 64, 72), (0, 80, 88)] = true := rfl
  have hin' : (reg st.data .r12).toNat ≤ cap1 := hin
  refine walk (ex' := exH fd M) hp he hS' h1 (by simp [exH]) 265 [] rfl (fun _ h ↦ nomatch h) w131 hpc rfl hH.regs
    (fun _ h ↦ nomatch h) [(0, 0, 8), (0, 40, 56), (0, 64, 72), (0, 80, 88)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
        ?_
  obtain ⟨env, hEnv⟩ : ∃ env, env = ienv 144 m0 v [(fd, 4)] st.data (Host.addrOf (k + 265)).toBitVec := ⟨_, rfl⟩
  have ebx : ((Sym.reg .rbx).eval env).toNat = len1 := by rw [hEnv]; exact hlc.1
  have e14 : ((Sym.reg .r14).eval env).toNat = cap1 := by rw [hEnv]; exact hlc.2
  have eM : (Sym.load 0 88 8).eval env = M := by
    rw [hEnv]
    exact h1.fr.load (List.mem_append_left _ List.mem_cons_self)
  have hMp : 0 < ((Sym.load 0 88 8).eval env).toNat := by
    rw [eM]
    exact Nat.pos_of_ne_zero fun h ↦ hM (BitVec.eq_of_toNat_eq h)
  have hC : 0 < ((Sym.lit 9223372036854775807).eval env).toNat := by
    show 0 < (BitVec.ofNat 64 9223372036854775807).toNat
    decide
  have e3 := free_val e14 ebx hle
  -- The state before the read, whichever its size.
  have rd : ∀ {lf : Leaf} {st' : MachineState}, Lf rt S σ0 (bufBlk p cap) v R m0 144 pu σ (bufBlk p1 cap1) (exH fd M)
      (ienv 144 m0 v [(fd, 4)] st.data (Host.addrOf (k + 265)).toBitVec) st.data
      [(0, 0, 8), (0, 40, 56), (0, 64, 72), (0, 80, 88)] k lf st' → ∀ n : Sym, lf.S.reg .r13 = some n →
      0 < (n.eval env).toNat → (n.eval env).toNat ≤ cap1 - len1 → lf.stop = .at 163 →
      lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → lf.S.reg .rbp = some (.ptr 0 136) →
      lf.S.reg .r15 = some (.bin .add .W64 (.reg .rbx) (.load 1 8 8)) → keepsAll [.rbx, .r14] lf.S = true →
      ((List.range 8).all fun i ↦ findWrite 0 (64 + i) lf.S.mem == some (.reg .r15, i)) = true →
      ((List.range 8).all fun i ↦ findWrite 0 (80 + i) lf.S.mem == some (.ptr 1 0, i)) = true →
      ((List.range 8).all fun i ↦ findWrite 0 (48 + i) lf.S.mem == some (.reg .r12, i)) = true →
      Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st' :=
    fun {lf st'} f n h13 hn hn' hstop hsp hbp h15 hks h64 h80 h48 ↦ by
      have hpc' := f.pc
      rw [hstop] at hpc'
      have hk : ∀ r ∈ [Reg64.rbx, .r14], reg st'.data r = reg st.data r := fun r hr ↦
        f.hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hks r hr))
      have w64 := word_written f.hm (r := 0) (o := 64) (n := 8) (b := fr 144 m0) (sz := 152) rfl (by decide)
        (v := .reg .r15) (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp h64 i (List.mem_range.mpr hi)))
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      have w80 := word_written f.hm (r := 0) (o := 80) (n := 8) (b := fr 144 m0) (sz := 152) rfl (by decide)
        (v := .ptr 1 0) (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp h80 i (List.mem_range.mpr hi)))
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      rw [show (Sym.ptr 1 0).eval (ienv 144 m0 v [(fd, 4)] st.data (Host.addrOf (k + 265)).toBitVec) = v from
        BitVec.add_zero v] at w80
      have w48 := word_written f.hm (r := 0) (o := 48) (n := 8) (b := fr 144 m0) (sz := 152) rfl (by decide)
        (v := .reg .r12) (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp h48 i (List.mem_range.mpr hi)))
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      have hs := f.st 8 hsp
      have hs2 := ((hs.fr.add w64).add w80).add w48
      have e13 : reg st'.data .r13 = n.eval env := by rw [hEnv]; exact f.hm.regs .r13 _ h13
      refine reads (l0 := reg st.data .r15) (M := M) (X := reg st.data .r12) hp hi hread herr he hS more σ st' ⟨⟨hs.body,
          hs2.sub fun q hq ↦ ?_⟩,
        he.vkeep hS' f.same hlim rfl hH.vec, f.hm.regs .rbp _ hbp, ?_,
        ⟨(congrArg BitVec.toNat (hk .rbx (by simp))).trans hlc.1, (congrArg BitVec.toNat (hk .r14 (by simp))).trans
            hlc.2⟩,
        by rw [e13]; exact hn, by rw [e13]; omega, hH.r15, hH.ge, hM, hin⟩ hpc'
      · simp only [exR, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact .tail _ (.tail _ (.tail _ (.head _)))
        · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
        · exact .tail _ (.tail _ (.head _))
        · exact .tail _ (.head _)
        · exact .head _
      · refine (f.hm.regs .r15 _ h15).trans ?_
        rw [add64, (loads hH.vec).2.1, BitVec.add_comm]
        congr 1
        rw [← hlc.1]
        exact (ofNat_self _).symm
  -- What the slice's bounds are, where the initialized bytes end after the `32` that the code asks for.
  have e6 : (SBool.or (.cmp .ult .W64 (.reg .r12) (.bin .add .W64 (.reg .rbx) (.lit 32))) (.cmp .eq .W64 (.reg .r12)
      (.bin .add .W64 (.reg .rbx) (.lit 32)))).eval env = false →
      len1 + 32 < ((Sym.reg .r12).eval env).toNat ∧
        ((Sym.bin .sub .W64 (.reg .r12) (.reg .rbx)).eval env).toNat = ((Sym.reg .r12).eval env).toNat - len1 :=
    fun h ↦ by
      have h5 := below h
      have h6 : ((Sym.bin .add .W64 (.reg .rbx) (.lit 32)).eval env).toNat = len1 + 32 := by
        rw [add64, BitVec.toNat_add, ebx, show ((Sym.lit 32).eval env).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [h6] at h5
      exact ⟨h5, by rw [sub64, toNat_sub_of_le' (by omega), ebx]⟩
  refine ⟨fun st1 f ↦ ?_, fun st1 f ↦ ?_, fun st1 f ↦ ?_, trivial⟩
  · have h2 := pick (env := env) (a := .bin .sub .W64 (.reg .r14) (.reg .rbx)) (b := .load 0 88 8)
    have h3 := pick (env := env) (a := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .r14) (.reg .rbx))
      (.load 0 88 8))) (.load 0 88 8) (.bin .sub .W64 (.reg .r14) (.reg .rbx))) (b := .lit 9223372036854775807)
    exact rd f _ (by decide +kernel) (h3.2 (h2.2 (by omega) hMp) hC) (by omega) rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · -- The slice's bound check does not fail.
    have hc := f.hc
    rw [← hEnv] at hc
    obtain ⟨h5, h7⟩ := e6 hc.2.1
    have h4 := HashSet.max_lt hc.1
    rw [e3, h7] at h4
    have h8 : ((Sym.reg .r12).eval env).toNat ≤ cap1 := by rw [hEnv]; exact hin'
    omega
  · have hc := f.hc
    rw [← hEnv] at hc
    have h2 := pick (env := env) (a := .bin .sub .W64 (.reg .r12) (.reg .rbx)) (b := .lit 9223372036854775807)
    have h4 := of_decide_eq_false (above64.symm.trans hc.1)
    obtain ⟨h5, h7⟩ := e6 hc.2.1
    exact rd f _ (by decide +kernel) (h2.2 (by omega) hC) (by omega) rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The new capacity: more than the old one, and room for 32 bytes. -/
theorem grown_val {env : Env} {a b : Sym} (hb : (b.eval env).toNat = len1)
    (h1 : len1 + 32 < 2 ^ 64) : len1 + 32 ≤ ((Sym.ite (.and (.not (.cmp .ult .W64
      (.bin .add .W64 b (.lit 32)) (.bin .add .W64 a a))) (.not (.cmp .eq .W64 (.bin .add .W64 b (.lit 32))
        (.bin .add .W64 a a)))) (.bin .add .W64 b (.lit 32)) (.bin .add .W64 a a)).eval env).toNat := by
  have h3 := (max2 (env := env) (a := .bin .add .W64 b (.lit 32)) (b := .bin .add .W64 a a)).1
  have h4 : ((Sym.bin .add .W64 b (.lit 32)).eval env).toNat = len1 + 32 := by
    rw [add64, BitVec.toNat_add, hb, show ((Sym.lit 32).eval env).toNat = 32 from rfl, Nat.mod_eq_of_lt h1]
  omega

/-- **From `100`**: fewer than 32 bytes are free, so the `Vec` grows. -/
theorem from100 (hp : NativeRustcX64.Placed code k) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    {e : BitVec 64} (hread : ReadAnySpec rt Sl e) (herr : ErrnoLocationSpec rt Sl e)
    (hfg : FinishGrowStdSpec rt Sg) (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0) (hS : 144 + Sl ≤ S)
    (hSg : 144 + Sg ≤ S) (more : More rt S k σ0 v p cap len fd R m0 len1)
    (hH : Hd rt S σ0 v p cap len fd R m0 8 σ p1 cap1 len1 st.data) (hlc : Lc cap1 len1 st.data)
    (hfree : cap1 - len1 < 32) (hpc : st.pc = Host.addrOf (k + 100)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st := by
  have hS' : 144 ≤ S := by omega
  obtain ⟨M, hM, h1⟩ := hH.st
  obtain ⟨hcl, hle⟩ := vec_lt hH.vec
  have hnil : ∀ l : List Blk, l.Perm (l ++ []) := fun l ↦ .of_eq (List.append_nil l).symm
  refine walk (ex' := exH fd M) hp he hS' h1 (by simp [exH]) 115 [] rfl (fun _ h ↦ nomatch h) w100 hpc rfl hH.regs
    (fun _ h ↦ nomatch h) [(0, 0, 8), (0, 64, 72)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 f ↦ ?_, fun st1 f ↦ ?_, trivial⟩
  · obtain ⟨r1, r2, r3⟩ := f.ret he h1.fr rfl (by decide +kernel) (by decide +kernel) saved_all (.refl _)
    exact .done _ (.inl ⟨r1, r2, σ, p1, cap1, len1, r3, he.vkeep hS' f.same rfl rfl hH.vec, hH.ge,
      .inr ⟨regV f.hm .rax (.lit 1), by rw [regV f.hm .rdx (.lit 163208757251)]; exact oom_ok⟩⟩)
  -- The call of `finish_grow`.
  have hbig : len1 + 32 < 2 ^ 64 := by
    have h2 := of_decide_eq_false (above64.symm.trans f.hc.1)
    rw [show ((Sym.reg .rbx).eval (ienv 144 m0 v [(fd, 4)] st.data (Host.addrOf (k + 115)).toBitVec)).toNat = len1 from
      hlc.1, show ((Sym.lit 18446744073709551583).eval (ienv 144 m0 v [(fd, 4)] st.data
        (Host.addrOf (k + 115)).toBitVec)).toNat = 18446744073709551583 from by
          show (BitVec.ofNat 64 18446744073709551583).toNat = _; decide] at h2
    omega
  have s1 := f.st 0 (by decide +kernel)
  have w64 := word_written f.hm (r := 0) (o := 64) (n := 8) (b := fr 144 m0) (sz := 152) rfl (by decide)
    (v := .reg .r15) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have s1' : St rt S σ0 (bufBlk p cap) v R m0 144 pu 0 σ (bufBlk p1 cap1) ((64, reg st.data .r15) :: exH fd M)
      st1.data := ⟨s1.body, s1.fr.add w64⟩
  have hv1 := he.vkeep hS' f.same rfl rfl hH.vec
  have hdi : reg st1.data .rdi = fr 144 m0 + BitVec.ofNat 64 8 := regV f.hm .rdi (.ptr 0 8)
  have hsi : (reg st1.data .rsi).toNat = cap1 := (congrArg BitVec.toNat (regV f.hm .rsi (.reg .r14))).trans hlc.2
  have hdx : reg st1.data .rdx = p1 := (regV f.hm .rdx (.load 1 8 8)).trans (loads hH.vec).2.1
  have hcx := regV f.hm .rcx newS
  have h15 := regV f.hm .r15 newS
  have hN := grown_val (env := ienv 144 m0 v [(fd, 4)] st.data (Host.addrOf (k + 115)).toBitVec) (a := .reg .r14)
    (b := .reg .rbx) hlc.1 hbig
  rw [← newS, ← h15] at hN
  have hc15 : reg st1.data .rcx = reg st1.data .r15 := hcx.trans h15.symm
  have hout := frame_out (o := 8) (n := 24) s1'.body he.pre he.ok.2.2 s1'.rsp0 hSg (by decide) (by decide) (by decide)
  refine Eventually.bind (Reserve.stop_apply (hfg σ) f.pc.1 ?_) fun st2 hq ↦ ?_
  · rw [hdi, hsi, hdx, hc15]
    exact ⟨s1'.callOk he hSg rfl (hnil _), hout.1, hout.2, by omega, by omega, regV f.hm .r8 (.lit 1),
      regV f.hm .r9 (.lit 1)⟩
  rcases hq with ⟨g1, g2, σ', hq⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  rw [hdi, hsi, hdx, hc15] at hq
  -- The state after the call.
  have after : ∀ {gv : List Blk}, Eff rt Sg σ σ' (InRange (fr 144 m0 + BitVec.ofNat 64 8) 24) (bufBlk p1 cap1) gv
      st1.data st2.data → St rt S σ0 (bufBlk p cap) v R m0 144 pu 8 σ' gv ((64, reg st.data .r15) :: exH fd M)
          st2.data ∧
        VecAt st2.data.dmem v p1 cap1 len1 := fun {gv} e ↦ by
    have h2 := s1'.call he hSg e g2 (hnil _) (fun q hq ↦ .inl (.inl (he.frame_wr hS' (by decide) hq))) (fun _ h ↦ h) rfl
      fun o ho i hi ↦ he.frame_miss hS' (by decide) (by have := keptG ho; omega) (.inr (by have := keptG ho; omega))
    rw [List.append_nil] at h2
    exact ⟨h2, s1'.vkeep he hSg e (hnil _) (fun i hi ↦ he.vframe hS' (by decide) hi) hv1⟩
  have hsv : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := by
    rcases hq with ⟨-, e, -⟩ | ⟨q, -, -, -, e, -⟩
    · exact e.post.1.1
    · exact e.post.1.1
  have h13 : reg st2.data .r13 = v := (hsv .r13 rfl).trans ((regV f.hm .r13 (.ptr 1 0)).trans (BitVec.add_zero _))
  have hbp : reg st2.data .rbp = fr 144 m0 + 136#64 := (hsv .rbp rfl).trans (regV f.hm .rbp (.ptr 0 136))
  have hbx : (reg st2.data .rbx).toNat = len1 :=
    (congrArg BitVec.toNat ((hsv .rbx rfl).trans (regK f.hm .rbx))).trans hlc.1
  have h15' : reg st2.data .r15 = reg st1.data .r15 := hsv .r15 rfl
  rw [← h15'] at hN
  have hcap : ∀ x n : Nat, x < 256 ^ 4 → WordAt st2.data.dmem (fr 144 m0 + BitVec.ofNat 64 8) 8 x → ∀ {ret : BitVec 64},
      (Sym.load 0 8 4).eval (ienv 144 m0 v [(fd, 4)] st2.data ret) = BitVec.ofNat 64 x := fun x _ hx h {ret} ↦
    load_word rfl (Reserve.low_word h hx)
  have hrg : ∀ {ret : BitVec 64}, AllOf (fun q ↦ st2.data.regs.get64 q.1 =
      q.2.eval (ienv 144 m0 v [(fd, 4)] st2.data ret)) regsV := fun {ret} ↦
    ⟨h13.trans (BitVec.add_zero _).symm,
      show rspOf st2.data = fr 144 m0 + 8#64 from by rw [g2, s1'.rsp0], hbp, trivial⟩
  rcases hq with ⟨w0, e, -⟩ | ⟨q, w0, w8, w16, e, -⟩
  · -- The allocation failed.
    obtain ⟨s2, hv2⟩ := after e
    refine walk (ex' := []) hp he hS' s2 (by simp [exH]) 0 [] rfl (fun _ h ↦ nomatch h) w115
      (g1.trans f.pc.2) rfl hrg (fun _ h ↦ nomatch h) [(0, 40, 56), (0, 80, 88), (1, 0, 16)] (by decide +kernel) rfl
      (fun _ h ↦ nomatch h) rfl ⟨fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, trivial⟩
    · obtain ⟨r1, r2, r3⟩ := f3.ret he s2.fr rfl (by decide +kernel) (by decide +kernel) saved_all (.refl _)
      exact .done _ (.inl ⟨r1, r2, σ', p1, cap1, len1, r3, he.vkeep hS' (f3.within [] (by decide +kernel)) rfl rfl hv2,
        hH.ge, .inr ⟨regV f3.hm .rax (.lit 1), by rw [regV f3.hm .rdx (.lit 163208757251)]; exact oom_ok⟩⟩)
    · have h3 := f3.hc.1
      dsimp only at h3
      rw [show (SBool.cmp .eq .W32 (.load 0 8 4) (.lit 1)).eval (ienv 144 m0 v [(fd, 4)] st2.data
        (Host.addrOf (k + 0)).toBitVec) = CmpOp.apply .eq .W32 ((Sym.load 0 8 4).eval (ienv 144 m0 v [(fd, 4)] st2.data
          (Host.addrOf (k + 0)).toBitVec)) (BitVec.ofNat 64 1) from rfl, hcap 1 0 (by decide) w0] at h3
      exact absurd h3 (by decide)
  -- A new block.
  obtain ⟨s2, hv2⟩ := after e
  have hblk : bufBlk q (reg st2.data .r15).toNat = [(q, (reg st1.data .r15).toNat)] := by
    rw [bufBlk, ite_eq_right (by omega), h15']
  rw [← hblk] at s2
  have hr15 : (reg st2.data .r15).toNat < 2 ^ 64 := BitVec.isLt _
  refine walk (ex' := (64, reg st.data .r15) :: exH fd M) hp he hS' s2 (by simp [exH]) 0 [] rfl (fun _ h ↦ nomatch h)
    w115 (g1.trans f.pc.2) rfl hrg (fun _ h ↦ nomatch h) [(0, 40, 56), (0, 80, 88), (1, 0, 16)] (by decide +kernel) rfl
    (fun _ h ↦ h) rfl ⟨fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, trivial⟩
  · have h3 := f3.hc.1
    dsimp only at h3
    rw [show (SBool.cmp .eq .W32 (.load 0 8 4) (.lit 1)).eval (ienv 144 m0 v [(fd, 4)] st2.data
      (Host.addrOf (k + 0)).toBitVec) = CmpOp.apply .eq .W32 ((Sym.load 0 8 4).eval (ienv 144 m0 v [(fd, 4)] st2.data
        (Host.addrOf (k + 0)).toBitVec)) (BitVec.ofNat 64 1) from rfl, hcap 0 0 (by decide) w0] at h3
    exact absurd h3 (by decide)
  obtain ⟨env, hEnv⟩ : ∃ env, env = ienv 144 m0 v [(fd, 4)] st2.data (Host.addrOf (k + 0)).toBitVec := ⟨_, rfl⟩
  have ebx : ((Sym.reg .rbx).eval env).toNat = len1 := by rw [hEnv]; exact hbx
  have e15 : ((Sym.reg .r15).eval env).toNat = (reg st2.data .r15).toNat := by rw [hEnv]; rfl
  have eM : (Sym.load 0 88 8).eval env = M := by
    rw [hEnv]
    exact s2.fr.load (List.mem_append_left _ (by simp [exH]))
  have eq8 : (Sym.load 0 16 8).eval env = q := by
    rw [hEnv]
    refine (load_word (a := fr 144 m0 + BitVec.ofNat 64 8 + 8#64) ?_ w8).trans (ofNat_self q)
    exact (addr_add _ 8 8).symm
  have hMp : 0 < ((Sym.load 0 88 8).eval env).toNat := by
    rw [eM]
    exact Nat.pos_of_ne_zero fun h ↦ hM (BitVec.eq_of_toNat_eq h)
  have e3 := free_val e15 ebx (by omega)
  have h2 := pick (env := env) (a := .bin .sub .W64 (.reg .r15) (.reg .rbx)) (b := .load 0 88 8)
  have h3 := pick (env := env) (a := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .r15) (.reg .rbx))
    (.load 0 88 8))) (.load 0 88 8) (.bin .sub .W64 (.reg .r15) (.reg .rbx))) (b := .lit 9223372036854775807)
  have hC : 0 < ((Sym.lit 9223372036854775807).eval env).toNat := by
    show 0 < (BitVec.ofNat 64 9223372036854775807).toNat
    decide
  have e13 : reg st3.data .r13 = (Sym.ite (.not (.cmp .ult .W64 (.ite (.not (.cmp .ult .W64
      (.bin .sub .W64 (.reg .r15) (.reg .rbx)) (.load 0 88 8))) (.load 0 88 8) (.bin .sub .W64 (.reg .r15) (.reg .rbx)))
        (.lit 9223372036854775807))) (.lit 9223372036854775807) (.ite (.not (.cmp .ult .W64
          (.bin .sub .W64 (.reg .r15) (.reg .rbx)) (.load 0 88 8))) (.load 0 88 8)
            (.bin .sub .W64 (.reg .r15) (.reg .rbx)))).eval env := by
    rw [hEnv]
    exact regV f3.hm .r13 _
  have hs := f3.st 8 (by decide +kernel)
  have w80 := word_written f3.hm (r := 0) (o := 80) (n := 8) (b := fr 144 m0) (sz := 152) rfl (by decide)
    (v := .ptr 1 0) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show (Sym.ptr 1 0).eval (ienv 144 m0 v [(fd, 4)] st2.data (Host.addrOf (k + 0)).toBitVec) = v from
    BitVec.add_zero v] at w80
  have hw0 := word_written f3.hm (r := 1) (o := 0) (n := 8) (b := v) (sz := 24) rfl (by decide)
    (v := .reg .r15) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero _] at hw0
  have hw8 := word_written f3.hm (r := 1) (o := 8) (n := 8) (b := v) (sz := 24) rfl (by decide)
    (v := .load 0 16 8) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [← hEnv, eq8] at hw8
  have w48 := word_written f3.hm (r := 0) (o := 48) (n := 8) (b := fr 144 m0) (sz := 152) rfl (by decide)
    (v := .reg .rbx) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have hw16 := he.vword hS' f3.same rfl (o := 16) (by decide) rfl hv2.2.2.1
  refine reads (l0 := reg st.data .r15) (M := M) (X := reg st2.data .rbx) hp hi hread herr he hS more σ' st3 ⟨⟨hs.body,
    ((hs.fr.add w80).add w48).sub fun x hx ↦ ?_⟩, ⟨hw0, hw8, hw16, by omega⟩, regV f3.hm .rbp (.ptr 0 136), ?_,
    ⟨(congrArg BitVec.toNat (regK f3.hm .rbx)).trans hbx, congrArg BitVec.toNat (regV f3.hm .r14 (.reg .r15))⟩,
    by rw [e13]; exact h3.2 (h2.2 (by omega) hMp) hC, by rw [e13]; omega, hH.r15, hH.ge, hM,
    by rw [hbx]; omega⟩ f3.pc
  · simp only [exH, exR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · exact .inl rfl
  · refine (regV f3.hm .r15 (.bin .add .W64 (.reg .rbx) (.load 0 16 8))).trans ?_
    rw [← hEnv, add64, eq8, BitVec.add_comm]
    congr 1
    rw [← ebx]
    exact (ofNat_self _).symm

/-- **From `66` and from `76`**, by the bytes that the `Vec` can still take. -/
theorem rounds (hp : NativeRustcX64.Placed code k) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    {e : BitVec 64} (hread : ReadAnySpec rt Sl e) (herr : ErrnoLocationSpec rt Sl e)
    (hfg : FinishGrowStdSpec rt Sg) (hpr : ProbeRefSpec rt Sp) (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0)
    (hS : 144 + Sl ≤ S) (hSg : 144 + Sg ≤ S) (hSp : 144 + Sp ≤ S) : ∀ a len1, 2 ^ 64 - len1 ≤ a →
      ∀ σ p1 cap1 (st : MachineState), Hd rt S σ0 v p cap len fd R m0 8 σ p1 cap1 len1 st.data →
      (st.pc = Host.addrOf (k + 66) ∧ Lc cap1 len1 st.data ∧ Ini cap1 st.data) ∨ st.pc = Host.addrOf (k + 76) →
      Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st := by
  have hS' : 144 ≤ S := by omega
  intro a
  induction a with
  | zero =>
    intro len1 ha σ p1 cap1 st hH _
    have := vec_lt hH.vec
    omega
  | succ a ih =>
  intro len1 ha
  have more : More rt S k σ0 v p cap len fd R m0 len1 := fun σ p2 cap2 len2 st hlt hH h ↦
    ih len2 (by have := vec_lt hH.vec; omega) σ p2 cap2 st hH h
  -- From `76`: a probe.
  have p76 : ∀ σ p1 cap1 (st : MachineState), Hd rt S σ0 v p cap len fd R m0 8 σ p1 cap1 len1 st.data →
      st.pc = Host.addrOf (k + 76) → Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st :=
    fun σ p1 cap1 st hH hpc ↦ by
      obtain ⟨M, hM, h1⟩ := hH.st
      refine walk (ex' := exH fd M) hp he hS' h1 (by simp [exH]) 80 [] rfl (fun _ h ↦ nomatch h) w76 hpc rfl hH.regs
        (fun _ h ↦ nomatch h) [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 f ↦ ?_, trivial⟩
      have hH1 := Hd.leaf hH.vec hH.r15 hH.ge hM he hS' f rfl rfl 0 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
      refine probed hpr he hSp hH1 f.pc ((regV f.hm .rdi (.ptr 6 0)).trans (BitVec.add_zero _))
        ((regV f.hm .rsi (.ptr 1 0)).trans (BitVec.add_zero _)) fun st2 σ' p2 cap2 len2 hpc2 hH2 hr ↦ ?_
      obtain ⟨M2, hM2, h2⟩ := hH2.st
      obtain ⟨hcl, hle⟩ := vec_lt hH2.vec
      refine walk (ex' := exH fd M2) hp he hS' h2 (by simp [exH]) 0 [] rfl (fun _ h ↦ nomatch h) w80 hpc2 rfl hH2.regs
        (fun _ h ↦ nomatch h) [] (by decide +kernel) rfl (fun _ h ↦ h) rfl ?_
      obtain ⟨env, hEnv⟩ : ∃ env, env = ienv 144 m0 v [(fd, 4)] st2.data (Host.addrOf (k + 0)).toBitVec := ⟨_, rfl⟩
      obtain ⟨l1, -, l3⟩ := loads (m0 := m0) hH2.vec (Ys := [(fd, 4)]) (ret := (Host.addrOf (k + 0)).toBitVec)
      rw [← hEnv] at l1 l3
      have e1 : ((Sym.load 1 0 8).eval env).toNat = cap2 := by rw [l1, lit_nat hcl]
      have e2 : ((Sym.load 1 16 8).eval env).toNat = len2 := by rw [l3, lit_nat (by omega)]
      have e3 := free_val e1 e2 hle
      have eax : (Sym.reg .rax).eval env = reg st2.data .rax := by rw [hEnv]; rfl
      have edx : (Sym.reg .rdx).eval env = reg st2.data .rdx := by rw [hEnv]; rfl
      -- The two results of the probe, as the code tells them apart.
      have ok : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0))).eval env = false →
          reg st2.data .rax = 0#64 ∧ len2 = len1 + (reg st2.data .rdx).toNat := fun h ↦
        hr.resolve_right fun h' ↦ by
          have := bit_test.2 (eax.trans h'.1)
          rw [of_not_f h] at this
          exact absurd this (by decide)
      have grew : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0))).eval env = false →
          (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval env = false → len1 < len2 :=
        fun h h' ↦ by
          have h3 := (ok h).2
          have h4 := HashSet.ne64 h'
          rw [edx] at h4
          have : (reg st2.data .rdx).toNat ≠ 0 := fun h ↦ h4 (BitVec.eq_of_toNat_eq h)
          omega
      -- The state at the next cut.
      have nx : ∀ {lf : Leaf} {st' : MachineState}, Lf rt S σ0 (bufBlk p cap) v R m0 144 pu σ' (bufBlk p2 cap2) (exH fd
          M2)
          (ienv 144 m0 v [(fd, 4)] st2.data (Host.addrOf (k + 0)).toBitVec) st2.data [] k lf st' →
          lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → lf.S.reg .rbp = some (.ptr 0 136) →
          lf.S.reg .r13 = some (.ptr 1 0) → lf.S.reg .r15 = some (.reg .r15) → lf.S.reg .rbx = some (.load 1 16 8) →
          lf.S.reg .r14 = some (.load 1 0 8) → Hd rt S σ0 v p cap len fd R m0 8 σ' p2 cap2 len2 st'.data ∧
            Lc cap2 len2 st'.data := fun f h1 h2 h3 h4 h5 h6 ↦
        ⟨Hd.leaf hH2.vec hH2.r15 hH2.ge hM2 he hS' f rfl rfl 8 h1 h2 h3 h4,
          (congrArg BitVec.toNat (f.hm.regs .rbx _ h5)).trans (by rw [← hEnv]; exact e2),
          (congrArg BitVec.toNat (f.hm.regs .r14 _ h6)).trans (by rw [← hEnv]; exact e1)⟩
      have more2 : len1 < len2 → More rt S k σ0 v p cap len fd R m0 len2 := fun h σ p3 cap3 len3 st h' ↦
        more σ p3 cap3 len3 st (by omega)
      have go100 : ∀ {st' : MachineState}, len1 < len2 → Hd rt S σ0 v p cap len fd R m0 8 σ' p2 cap2 len2 st'.data ∧
          Lc cap2 len2 st'.data → cap2 - len2 < 32 → st'.pc = Host.addrOf (k + 100) →
          Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st' := fun hlt h hf hpc ↦
        from100 hp hi hread herr hfg he hS hSg (more2 hlt) h.1 h.2 hf hpc
      have go131 : ∀ {st' : MachineState}, len1 < len2 → Hd rt S σ0 v p cap len fd R m0 8 σ' p2 cap2 len2 st'.data ∧
          Lc cap2 len2 st'.data → reg st'.data .r12 = (Sym.load 1 16 8).eval env → 32 ≤ cap2 - len2 →
          st'.pc = Host.addrOf (k + 131) →
          Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st' := fun hlt h h12 hf hpc ↦
        from131 hp hi hread herr he hS (more2 hlt) h.1 h.2 (.of_len ((congrArg BitVec.toNat h12).trans e2) hle) hf hpc
      have lt : (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8)) (.lit 32)).eval env = true →
          cap2 - len2 < 32 := fun h ↦ by have := HashSet.lt64 h; rw [e3] at this; exact this
      have nlt : (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8)) (.lit 32)).eval env = false →
          32 ≤ cap2 - len2 := fun h ↦ by have := HashSet.le64 h; rw [e3] at this; exact this
      refine ⟨fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_,
        fun st3 f3 ↦ ?_, trivial⟩ <;> have hc := f3.hc <;> rw [← hEnv] at hc
      · -- An error.
        obtain ⟨-, h4, -⟩ := hr.resolve_left fun h' ↦ by
          have := bit_test.1 (eax.trans h'.1)
          rw [of_not_t hc.1] at this
          exact absurd this (by decide)
        obtain ⟨r1, r2, r3⟩ := f3.ret he h2.fr rfl (by decide +kernel) (by decide +kernel) saved_all (.refl _)
        exact .done _ (.inl ⟨r1, r2, σ', p2, cap2, len2, r3, he.vkeep hS' f3.same rfl rfl hH2.vec, hH2.ge,
          .inr ⟨regV f3.hm .rax (.lit 1), by rw [regK f3.hm .rdx]; exact h4⟩⟩)
      · obtain ⟨r1, r2, r3⟩ := f3.ret he h2.fr rfl (by decide +kernel) (by decide +kernel) saved_all (.refl _)
        exact .done _ (.inl ⟨r1, r2, σ', p2, cap2, len2, r3, he.vkeep hS' f3.same rfl rfl hH2.vec, hH2.ge,
          .inl (regV f3.hm .rax (.lit 0))⟩)
      · refine go100 (grew hc.2.2.2.1 hc.2.2.1) (nx f3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lt ?_) f3.pc
        exact (Bool.not_eq_false' _).mp (al_test.symm.trans (of_not_t hc.1))
      · refine go131 (grew hc.2.2.2.1 hc.2.2.1) (nx f3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel))
          ((f3.hm.regs .r12 (.load 1 16 8) (by decide +kernel)).trans (by rw [hEnv])) (nlt ?_) f3.pc
        exact (Bool.not_eq_true' _).mp (al_test.symm.trans (of_not_f hc.1))
      · exact more σ' p2 cap2 len2 st3 (grew hc.2.2.2.1 hc.2.2.1) (nx f3 (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1 (.inr f3.pc)
      · exact go131 (grew hc.2.2.2.2.1 hc.2.2.2.1) (nx f3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel))
          ((f3.hm.regs .r12 (.load 1 16 8) (by decide +kernel)).trans (by rw [hEnv])) (nlt hc.2.1) f3.pc
      · exact absurd (al_test.symm.trans hc.1) (by rw [hc.2.1]; decide)
  intro σ p1 cap1 st hH h
  rcases h with ⟨hpc, hlc, hin⟩ | hpc
  swap
  · exact p76 σ p1 cap1 st hH hpc
  obtain ⟨M, hM, h1⟩ := hH.st
  obtain ⟨hcl, hle⟩ := vec_lt hH.vec
  refine walk (ex' := exH fd M) hp he hS' h1 (by simp [exH]) 0 [] rfl (fun _ h ↦ nomatch h) w66 hpc rfl hH.regs
    (fun _ h ↦ nomatch h) [] (by decide +kernel) rfl (fun _ h ↦ h) rfl ?_
  obtain ⟨env, hEnv⟩ : ∃ env, env = ienv 144 m0 v [(fd, 4)] st.data (Host.addrOf (k + 0)).toBitVec := ⟨_, rfl⟩
  have e3 := free_val (env := env) (a := .reg .r14) (b := .reg .rbx) (by rw [hEnv]; exact hlc.2)
    (by rw [hEnv]; exact hlc.1) hle
  have nx : ∀ {lf : Leaf} {st' : MachineState}, Lf rt S σ0 (bufBlk p cap) v R m0 144 pu σ (bufBlk p1 cap1) (exH fd M)
      (ienv 144 m0 v [(fd, 4)] st.data (Host.addrOf (k + 0)).toBitVec) st.data [] k lf st' →
      lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → lf.S.reg .rbp = some (.ptr 0 136) →
      lf.S.reg .r13 = some (.ptr 1 0) → keepsAll [.rbx, .r14, .r15, .r12] lf.S = true →
      Hd rt S σ0 v p cap len fd R m0 8 σ p1 cap1 len1 st'.data ∧ Lc cap1 len1 st'.data ∧ Ini cap1 st'.data :=
    fun f h1 h2 h3 h4 ↦ by
    have hk := fun r hr ↦ of_decide_eq_true (List.all_eq_true.mp h4 r hr)
    exact ⟨Hd.leaf hH.vec hH.r15 hH.ge hM he hS' f rfl rfl 8 h1 h2 h3 (hk .r15 (by simp)),
      ⟨(congrArg BitVec.toNat (f.hm.regs .rbx _ (hk .rbx (by simp)))).trans hlc.1,
        (congrArg BitVec.toNat (f.hm.regs .r14 _ (hk .r14 (by simp)))).trans hlc.2⟩,
      hin.of_reg (f.hm.regs .r12 _ (hk .r12 (by simp)))⟩
  have lt : (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .r14) (.reg .rbx)) (.lit 32)).eval env = true →
      cap1 - len1 < 32 := fun h ↦ by have := HashSet.lt64 h; rw [e3] at this; exact this
  have nlt : (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .r14) (.reg .rbx)) (.lit 32)).eval env = false →
      32 ≤ cap1 - len1 := fun h ↦ by have := HashSet.le64 h; rw [e3] at this; exact this
  refine ⟨fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, trivial⟩ <;>
    have hc := f3.hc <;> rw [← hEnv] at hc <;> have hn := nx f3 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact from131 hp hi hread herr he hS more hn.1 hn.2.1 hn.2.2
      (nlt ((Bool.not_eq_true' _).mp (al_test.symm.trans hc.1))) f3.pc
  · exact from100 hp hi hread herr hfg he hS hSg more hn.1 hn.2.1
      (lt ((Bool.not_eq_false' _).mp (al_test.symm.trans hc.1))) f3.pc
  · exact from131 hp hi hread herr he hS more hn.1 hn.2.1 hn.2.2
      (nlt ((Bool.not_eq_true' _).mp (al_test.symm.trans hc.1))) f3.pc
  · exact from100 hp hi hread herr hfg he hS hSg more hn.1 hn.2.1
      (lt ((Bool.not_eq_false' _).mp (al_test.symm.trans hc.1))) f3.pc
  · exact p76 σ p1 cap1 st3 hn.1 f3.pc

/-- **From `37`**: the first probe, if fewer than 32 bytes are free. -/
theorem from37 (hp : NativeRustcX64.Placed code k) (hpr : ProbeRefSpec rt Sp) (he : Ent rt S σ0 (bufBlk p cap) v [(fd, 4)] R m0)
    (hS : 144 + Sp ≤ S) (hH : Hd rt S σ0 v p cap len fd R m0 8 σ p1 cap1 len1 st.data)
    (hdi : (reg st.data .rdi).toNat = cap1) (h15 : (reg st.data .r15).toNat = len1) (hpc : st.pc = Host.addrOf (k + 37))
    (next : ∀ σ p2 cap2 len2 (st' : MachineState), Hd rt S σ0 v p cap len fd R m0 8 σ p2 cap2 len2 st'.data →
      Lc cap2 len2 st'.data → Ini cap2 st'.data → st'.pc = Host.addrOf (k + 66) →
      Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ0 v p cap len m0) st := by
  have hS' : 144 ≤ S := by omega
  obtain ⟨M, hM, h1⟩ := hH.st
  refine walk (ex' := exH fd M) hp he hS' h1 (by simp [exH]) 45 [] rfl (fun _ h ↦ nomatch h) w37 hpc rfl hH.regs
    (fun _ h ↦ nomatch h) [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 f ↦ ?_, fun st1 f ↦ ?_, trivial⟩
  · exact next σ p1 cap1 len1 st1 (Hd.leaf hH.vec hH.r15 hH.ge hM he hS' f rfl rfl 8 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
      ⟨(congrArg BitVec.toNat (regV f.hm .rbx (.reg .r15))).trans h15,
        (congrArg BitVec.toNat (regV f.hm .r14 (.reg .rdi))).trans hdi⟩
      (.of_len ((congrArg BitVec.toNat (regV f.hm .r12 (.reg .r15))).trans h15) (vec_lt hH.vec).2) f.pc
  have hH1 := Hd.leaf hH.vec hH.r15 hH.ge hM he hS' f rfl rfl 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine probed hpr he hS hH1 f.pc ((regV f.hm .rdi (.ptr 6 0)).trans (BitVec.add_zero _))
    ((regV f.hm .rsi (.ptr 1 0)).trans (BitVec.add_zero _)) fun st2 σ' p2 cap2 len2 hpc2 hH2 hr ↦ ?_
  obtain ⟨M2, hM2, h2⟩ := hH2.st
  obtain ⟨hcl, hle⟩ := vec_lt hH2.vec
  refine walk (ex' := exH fd M2) hp he hS' h2 (by simp [exH]) 0 [] rfl (fun _ h ↦ nomatch h) w45 hpc2 rfl hH2.regs
    (fun _ h ↦ nomatch h) [] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, fun st3 f3 ↦ ?_, trivial⟩
  · have h3 : reg st2.data .rax = 1#64 := of_eq f3.hc.1
    obtain ⟨-, h4, -⟩ := hr.resolve_left fun h' ↦ absurd (h3.symm.trans h'.1) (by decide)
    obtain ⟨r1, r2, r3⟩ := f3.ret he h2.fr rfl (by decide +kernel) (by decide +kernel) saved_all (.refl _)
    exact .done _ (.inl ⟨r1, r2, σ', p2, cap2, len2, r3, he.vkeep hS' f3.same rfl rfl hH2.vec, hH2.ge,
      .inr ⟨regV f3.hm .rax (.lit 1), by rw [regK f3.hm .rdx]; exact h4⟩⟩)
  · obtain ⟨r1, r2, r3⟩ := f3.ret he h2.fr rfl (by decide +kernel) (by decide +kernel) saved_all (.refl _)
    exact .done _ (.inl ⟨r1, r2, σ', p2, cap2, len2, r3, he.vkeep hS' f3.same rfl rfl hH2.vec, hH2.ge,
      .inl (regV f3.hm .rax (.lit 0))⟩)
  · obtain ⟨l1, -, l3⟩ := loads (m0 := m0) hH2.vec (Ys := [(fd, 4)]) (ret := (Host.addrOf (k + 0)).toBitVec)
    exact next σ' p2 cap2 len2 st3 (Hd.leaf hH2.vec hH2.r15 hH2.ge hM2 he hS' f3 rfl rfl 8 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
      ⟨(congrArg BitVec.toNat ((regV f3.hm .rbx (.load 1 16 8)).trans l3)).trans (lit_nat (by omega)),
        (congrArg BitVec.toNat ((regV f3.hm .r14 (.load 1 0 8)).trans l1)).trans (lit_nat hcl)⟩
      (.of_len ((congrArg BitVec.toNat (regV f3.hm .r12 (.reg .r15))).trans hH2.r15) (Nat.le_trans hH2.ge hle)) f3.pc

/-- The most that the first read asks for, from the size hint, is not `0`. -/
theorem hint_ne {env : Env} {c : SBool} {a b : Sym} (ha : (a.eval env).toNat ≠ 0) :
    (Sym.ite c a (.ite (.not (.cmp .ult .W64 b a)) b (.lit 8192))).eval env ≠ 0#64 := fun h ↦ by
  cases h1 : c.eval env
  · rw [HashSet.ite_false h1] at h
    cases h2 : (SBool.not (.cmp .ult .W64 b a)).eval env
    · rw [HashSet.ite_false h2] at h
      exact absurd (show BitVec.ofNat 64 8192 = 0#64 from h) (by decide)
    · rw [HashSet.ite_true h2] at h
      have h3 := HashSet.le64 (HashSet.not_true h2)
      rw [h] at h3
      exact ha (Nat.le_zero.mp h3)
  · rw [HashSet.ite_true h1] at h
    rw [h] at ha
    exact ha rfl

/-- **The entry**: the prologue, to the first probe or to the loop. -/
theorem entry (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 (bufBlk p cap) (reg m0 .rsi) [(reg m0 .rdi, 4)] R m0)
    (hS : 144 ≤ S) (hv : VecAt m0.dmem (reg m0 .rsi) p cap len) {Q : MachineState → Prop}
    (cont : ∀ st, Hd rt S σ0 (reg m0 .rsi) p cap len (reg m0 .rdi) R m0 8 σ0 p cap len st.data →
      (st.pc = Host.addrOf (k + 37) ∧ (reg st.data .rdi).toNat = cap ∧ (reg st.data .r15).toNat = len) ∨
        (st.pc = Host.addrOf (k + 66) ∧ Lc cap len st.data ∧ Ini cap st.data) → Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨hcl, hle⟩ := vec_lt hv
  obtain ⟨l1, -, l3⟩ := loads (m0 := m0) hv (Ys := [(reg m0 .rdi, 4)]) (ret := (Host.addrOf (k + 0)).toBitVec)
  have hlen := (congrArg BitVec.toNat l3).trans (lit_nat (n := len) (by omega))
  have hcap := (congrArg BitVec.toNat l1).trans (lit_nat hcl)
  -- The state after the prologue.
  have hd : ∀ {lf : Leaf} {st : MachineState}, Lf0 rt S σ0 (bufBlk p cap) (reg m0 .rsi) R m0 144 pu
      (ienv 144 m0 (reg m0 .rsi) [(reg m0 .rdi, 4)] m0 (Host.addrOf (k + 0)).toBitVec) [(0, 32, 144)] k lf st →
      ∀ x : Sym, x.eval (ienv 144 m0 (reg m0 .rsi) [(reg m0 .rdi, 4)] m0 (Host.addrOf (k + 0)).toBitVec) ≠ 0#64 →
      lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → pushedOk 144 pu lf.S = true → lf.S.reg .rbp = some (.ptr 0 136)
          →
      lf.S.reg .r13 = some (.ptr 1 0) → lf.S.reg .r15 = some (.load 1 16 8) →
      ((List.range 8).all fun i ↦ findWrite 0 (56 + i) lf.S.mem == some (.ptr 6 0, i)) = true →
      ((List.range 8).all fun i ↦ findWrite 0 (88 + i) lf.S.mem == some (x, i)) = true →
      Hd rt S σ0 (reg m0 .rsi) p cap len (reg m0 .rdi) R m0 8 σ0 p cap len st.data :=
    fun f x hx h1 h2 h3 h4 h5 h6 h7 ↦ by
      have s1 := f.st 8 h1 h2
      have w56 := word_written f.hm (r := 0) (o := 56) (n := 8) (b := fr 144 m0) (sz := 152) rfl (by decide)
        (v := .ptr 6 0) (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp h6 i (List.mem_range.mpr hi)))
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      rw [show (Sym.ptr 6 0).eval (ienv 144 m0 (reg m0 .rsi) [(reg m0 .rdi, 4)] m0 (Host.addrOf (k + 0)).toBitVec) =
        reg m0 .rdi from BitVec.add_zero _] at w56
      have w88 := word_written f.hm (r := 0) (o := 88) (n := 8) (b := fr 144 m0) (sz := 152) rfl (by decide)
        (v := x) (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp h7 i (List.mem_range.mpr hi)))
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      exact ⟨⟨_, hx, s1.body, (s1.fr.add w56).add w88⟩, he.vkeep hS f.same rfl rfl hv, f.hm.regs .rbp _ h3,
        (f.hm.regs .r13 _ h4).trans (BitVec.add_zero _), (congrArg BitVec.toNat (f.hm.regs .r15 _ h5)).trans hlen,
        Nat.le_refl _⟩
  have h8192 : (Sym.lit 8192).eval (ienv 144 m0 (reg m0 .rsi) [(reg m0 .rdi, 4)] m0 (Host.addrOf (k + 0)).toBitVec) ≠
      0#64 := show BitVec.ofNat 64 8192 ≠ 0#64 by decide
  have hhint : (SBool.and (.not (.cmp .ult .W64 (.reg .rcx) (.lit 18446744073709550591)))
      (.not (.cmp .eq .W64 (.reg .rcx) (.lit 18446744073709550591)))).eval (ienv 144 m0 (reg m0 .rsi) [(reg m0 .rdi,
          4)] m0
        (Host.addrOf (k + 0)).toBitVec) = false → ((Sym.bin .add .W64 (.reg .rcx) (.lit 1024)).eval (ienv 144 m0
          (reg m0 .rsi) [(reg m0 .rdi, 4)] m0 (Host.addrOf (k + 0)).toBitVec)).toNat ≠ 0 := fun h ↦ by
    have h1 := of_decide_eq_false (above64.symm.trans h)
    rw [show ((Sym.lit 18446744073709550591).eval (ienv 144 m0 (reg m0 .rsi) [(reg m0 .rdi, 4)] m0
      (Host.addrOf (k + 0)).toBitVec)).toNat = 18446744073709550591 from by
        show (BitVec.ofNat 64 18446744073709550591).toNat = _; decide] at h1
    rw [add64, BitVec.toNat_add, show ((Sym.lit 1024).eval (ienv 144 m0 (reg m0 .rsi) [(reg m0 .rdi, 4)] m0
      (Host.addrOf (k + 0)).toBitVec)).toNat = 1024 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  refine St.enter (pu := pu) hp wEntry he hS 0 [(reg m0 .rdi, 4)] rfl (fun r hr ↦ ?_) rfl
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial
    (fun _ h ↦ nomatch h) [(0, 32, 144)] (by decide +kernel) rfl
    ⟨fun st f ↦ ?_, fun st f ↦ ?_, fun st f ↦ ?_, fun st f ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact he.rdy kept_start (List.mem_append_right _ (List.mem_singleton_self _))
  · exact cont st (hd f (.lit 8192) h8192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.inl ⟨f.pc,
        (congrArg BitVec.toNat (regV f.hm .rdi (.load 1 0 8))).trans hcap,
        (congrArg BitVec.toNat (regV f.hm .r15 (.load 1 16 8))).trans hlen⟩)
  · exact cont st (hd f (.lit 8192) h8192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.inr ⟨f.pc,
        ⟨(congrArg BitVec.toNat (regV f.hm .rbx (.load 1 16 8))).trans hlen,
          (congrArg BitVec.toNat (regV f.hm .r14 (.load 1 0 8))).trans hcap⟩,
        .of_len ((congrArg BitVec.toNat (regV f.hm .r12 (.load 1 16 8))).trans hlen) hle⟩)
  · exact cont st (hd f askS (hint_ne (hhint f.hc.2.1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.inr ⟨f.pc,
        ⟨(congrArg BitVec.toNat (regV f.hm .rbx (.load 1 16 8))).trans hlen,
          (congrArg BitVec.toNat (regV f.hm .r14 (.load 1 0 8))).trans hcap⟩,
        .of_len ((congrArg BitVec.toNat (regV f.hm .r12 (.load 1 16 8))).trans hlen) hle⟩)
  · exact cont st (hd f askS (hint_ne (hhint f.hc.2.1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.inl ⟨f.pc,
        (congrArg BitVec.toNat (regV f.hm .rdi (.load 1 0 8))).trans hcap,
        (congrArg BitVec.toNat (regV f.hm .r15 (.load 1 16 8))).trans hlen⟩)

end

/-- **`default_read_to_end::<&File>` meets its contract**, with 144 bytes of stack besides its calls'. -/
theorem toEnd_spec [Host] {k ki : Nat} (hp : NativeRustcX64.Placed code k)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) {rt : Runtime} {S Sl Sg Sp : Nat}
    {e : BitVec 64} (hread : ReadAnySpec rt Sl e) (herr : ErrnoLocationSpec rt Sl e) (hfg : FinishGrowStdSpec rt Sg)
    (hpr : ProbeRefSpec rt Sp) (hS : 144 + Sl ≤ S) (hSg : 144 + Sg ≤ S) (hSp : 144 + Sp ≤ S) : ToEndSpec rt S := by
  intro σ0 p cap len m0 ⟨h1, h2, h3⟩
  obtain ⟨R, hR⟩ := h1.2.1
  have hS' : 144 ≤ S := by omega
  rw [show Kraken.label! toEndLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have he : Ent rt S σ0 (bufBlk p cap) (reg m0 .rsi) [(reg m0 .rdi, 4)] R m0 := ⟨h1, hR, h2⟩
  have go := fun len1 ↦ rounds (len := len) hp hi hread herr hfg hpr he hS hSg hSp _ len1 (Nat.le_refl _)
  refine entry hp he hS' h3 fun st hH hpc ↦ ?_
  rcases hpc with ⟨hpc, hdi, h15⟩ | hpc
  · exact from37 hp hpr he hSp hH hdi h15 hpc fun σ p2 cap2 len2 st' hH' hlc hin hpc' ↦
      go len2 σ p2 cap2 st' hH' (.inl ⟨hpc', hlc, hin⟩)
  · exact go len σ0 p cap st hH (.inl hpc)

#guard_axioms toEnd_spec

end

end ProverAsm.Runtime.Topo.Read.ToEnd
