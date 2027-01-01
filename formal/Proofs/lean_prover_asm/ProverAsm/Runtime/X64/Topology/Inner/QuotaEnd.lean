module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Inner.Call
public import ProverAsm.Runtime.X64.Topology.Inner.Vec
public import ProverAsm.Runtime.X64.Topology.Inner.QuotaNum
public import ProverAsm.Runtime.X64.Topology.Inner.QuotaWalks
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Topology.Inner.QuotaWalks

/-!
# `quota_v1`'s closure, after the file is open

`Q` is the state between two walks: the path (`P`, `C`, `E`: address, capacity, length) and the line (`L`, `D`, `N`),
whose blocks the function holds. From `PathBuf::pop` (`pop_call`): the file is read into the line (`at187`), closed, the
line trimmed (`at224`) and its number parsed; or the function returns at once.

What is said of the path's bytes is what the loop of `quota_v1` needs (`Fin`).
-/

namespace ProverAsm.Runtime.Topo.Inner.Quota

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Runtime.CgroupQuotaV1 (code jumpTargets)

@[expose] public section

/-- The two headers: the path's and the line's. -/
abbrev hd (m0 : MachineData) : List (BitVec 64) := [reg m0 .rdi, reg m0 .rsi]

/-- The function's blocks. -/
abbrev bl (P C L D : BitVec 64) : List Blk := bufBlk P C.toNat ++ bufBlk L D.toNat

/-- The headers' words. -/
abbrev hw (P C E L D N : BitVec 64) : List (Nat × Nat × BitVec 64) := vecW 0 P C E ++ vecW 1 L D N

/-- The callees' stacks. -/
structure Stk where
  (res mem opn cstr pop read close trim : Nat)

/-- **What the proof takes**: its callees' contracts, and that their stacks are within the function's. -/
structure Deps [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (s : Stk) : Prop where
  /-- Proof: `reserve_spec` (`Read/Reserve.lean`). -/
  res : ReserveStdSpec rt s.res ∧ 496 + s.res ≤ S
  /-- The C library's. -/
  mem : MemcpySpec rt s.mem ∧ 496 + s.mem ≤ S
  /-- Proof: `Topology/Stat`. -/
  opn : OpenCSpec rt s.opn tb ∧ 496 + s.opn ≤ S
  /-- Proof: `Topology/Stat`. -/
  cstr : CStrOpenSpec rt s.cstr tb ∧ 496 + s.cstr ≤ S
  /-- Proof: `pop_spec` (`PathBack/All.lean`). -/
  pop : PathBack.PopSpec rt s.pop ∧ 496 + s.pop ≤ S
  /-- Proof: `Topology/Read`. -/
  read : FileReadSpec rt s.read tb ∧ 496 + s.read ≤ S
  /-- The C library's. -/
  close : CloseSpec rt s.close ∧ 496 + s.close ≤ S
  /-- Proof: `trim_spec` (`Str/Trim.lean`). -/
  trim : TrimSpec trimStdLabel rt s.trim ∧ 496 + s.trim ≤ S

/-- **The entry**: the contract's precondition, but for what the headers hold. -/
structure Ent [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (take R : List Blk)
    (m0 : MachineData) : Prop where
  c : Ctx rt S 496 σ0 tb take R (hd m0) m0
  len : 3 ≤ (reg m0 .rcx).toNat
  lt : (reg m0 .rcx).toNat < 2 ^ 61
  nm : CallerBytes σ0 S m0 (reg m0 .rdx) (reg m0 .rcx).toNat
  off : OffB take (reg m0 .rdx) (reg m0 .rcx).toNat
  ap1 : Apart (reg m0 .rdi) 24 (reg m0 .rdx) (reg m0 .rcx).toNat
  ap2 : Apart (reg m0 .rsi) 24 (reg m0 .rdx) (reg m0 .rcx).toNat
  io : ∀ i < (reg m0 .rcx).toNat, ¬ IoG (reg m0 .rdx + BitVec.ofNat 64 i)
  ne : ∀ i < (reg m0 .rcx).toNat, m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 i) ≠ some 47

/-- **The state between two walks.** -/
structure Q [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (take R : List Blk) (m0 : MachineData) (d : Nat)
    (σ : RtState) (P C E L D N : BitVec 64) (ex : List (Nat × BitVec 64)) (m : MachineData) : Prop where
  st : St rt S 496 σ0 take R (hd m0) m0 d σ (bl P C L D) ex (hw P C E L D N) m
  r14 : reg m .r14 = reg m0 .rdi
  rbx : reg m .rbx = reg m0 .rsi
  le : E.toNat ≤ C.toNat
  le2 : N.toNat ≤ D.toNat

/-- **The path at the return**, `e` bytes at `P`: the first ones of what it was, `n` bytes at `p`, or at most one. -/
def Fin (p : BitVec 64) (n : Nat) (d0 d : DataMem) (P : BitVec 64) (e : Nat) : Prop :=
  (e ≤ n ∧ ∀ i < e, d.get? (P + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i)) ∨ e ≤ 1

/-- What the function's run reaches: its return, or a stop. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (take : List Blk) (m0 : MachineData)
    (p : BitVec 64) (n : Nat) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' p' cap' n' q' cap2' n2',
    Eff rt S σ0 σ' (QuotaG m0) take (bufBlk p' cap' ++ bufBlk q' cap2') m0 st.data ∧
      VecAt st.data.dmem (reg m0 .rdi) p' cap' n' ∧ VecAt st.data.dmem (reg m0 .rsi) q' cap2' n2' ∧
      Fin p n m0.dmem st.data.dmem p' n') ∨ TopoOut rt st

end

public section

theorem Fin.keep {p P : BitVec 64} {n e : Nat} {d0 d d' : DataMem} (h : Fin p n d0 d P e)
    (hk : ∀ i < e, d'.get? (P + BitVec.ofNat 64 i) = d.get? (P + BitVec.ofNat 64 i)) : Fin p n d0 d' P e :=
  h.imp (fun h ↦ ⟨h.1, fun i hi ↦ (hk i hi).trans (h.2 i hi)⟩) id

section
variable [Host] {rt : Runtime} {S S' k d n : Nat} {s : Stk} {σ0 σ σ' : RtState} {tb p : BitVec 64}
  {take R : List Blk} {m0 m m' m1 m2 : MachineData} {P C E L D N : BitVec 64} {ex ex' : List (Nat × BitVec 64)}
  {st : MachineState} {G : BitVec 64 → Prop}

theorem Q.memP (_ : Q rt S σ0 take R m0 d σ P C E L D N ex m) : ∀ b ∈ bufBlk P C.toNat, b ∈ bl P C L D :=
  fun _ h ↦ List.mem_append_left _ h

theorem Q.memL (_ : Q rt S σ0 take R m0 d σ P C E L D N ex m) : ∀ b ∈ bufBlk L D.toNat, b ∈ bl P C L D :=
  fun _ h ↦ List.mem_append_right _ h

/-- The path's bytes are the function's. -/
theorem Q.path (h : Q rt S σ0 take R m0 d σ P C E L D N ex m) {i : Nat} (hi : i < C.toNat) :
    InBlks (bl P C L D) (P + BitVec.ofNat 64 i) := h.st.buf_in h.memP hi

theorem Q.path' (h : Q rt S σ0 take R m0 d σ P C E L D N ex m) {i : Nat} (hi : i < E.toNat) :
    InBlks (bl P C L D) (P + BitVec.ofNat 64 i) := h.path (Nat.lt_of_lt_of_le hi h.le)

theorem Q.line (h : Q rt S σ0 take R m0 d σ P C E L D N ex m) {i : Nat} (hi : i < D.toNat) :
    InBlks (bl P C L D) (L + BitVec.ofNat 64 i) := h.st.buf_in h.memL hi

/-- The body's registers, for a walk. -/
theorem Q.hr (h : Q rt S σ0 take R m0 8 σ P C E L D N ex m) {Xs Rs : List Blk} {ret : BitVec 64} :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (wenv 496 m0 (hdr (hd m0) ++ Xs) Rs m ret)) B :=
  ⟨h.st.frm.rsp, h.st.rbp, h.r14.trans (BitVec.add_zero _).symm, h.rbx.trans (BitVec.add_zero _).symm, trivial⟩

/-- **A walk's leaf.** -/
theorem Q.leaf (h : Q rt S σ0 take R m0 8 σ P C E L D N ex m) {Xs Rs : List Blk} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} {lf : Leaf} (hf : Lf rt S 496 σ0 take R (hd m0) m0 σ (bl P C L D) ex'
      (hw P C E L D N) (wenv 496 m0 (hdr (hd m0) ++ Xs) Rs m ret) k lim m lf st)
    (h1 : lf.S.reg .rsp = some (.ptr 0 (d : Int))) (h2 : lf.S.reg .rbp = some (.ptr 0 ((496 - 8 : Nat) : Int)))
    (h3 : lf.S.reg .r14 = some (.ptr 1 0)) (h4 : lf.S.reg .rbx = some (.ptr 2 0)) :
    Q rt S σ0 take R m0 d σ P C E L D N ex' st.data :=
  ⟨hf.state d h1 h2, (hf.hm.regs .r14 _ h3).trans (BitVec.add_zero _), (hf.hm.regs .rbx _ h4).trans (BitVec.add_zero _),
    h.le, h.le2⟩

/-- A walk leaves the blocks' bytes. -/
theorem Q.keep (h : Q rt S σ0 take R m0 8 σ P C E L D N ex m) (e : Ent rt S σ0 tb take R m0) {Rs : List Blk}
    {ret : BitVec 64} {lim : List (Nat × Nat × Nat)} {lf : Leaf} {ws' : List (Nat × Nat × BitVec 64)}
    (hf : Lf rt S 496 σ0 take R (hd m0) m0 σ (bl P C L D) ex' ws'
      (wenv 496 m0 (hdr (hd m0) ++ []) Rs m ret) k lim m lf st)
    (hlo : limOk 496 ((hdr (hd m0) ++ ([] : List Blk)).map (·.2)) lim = true) (q : BitVec 64)
    (hq : InBlks (bl P C L D) q) :
    st.data.dmem.get? q = m.dmem.get? q := hf.blk e.c h.st.body hlo (h.st.body.zone q hq)

/-- A stretch that only reads. -/
theorem Q.same {cl : List Reg64} (h : Q rt S σ0 take R m0 d σ P C E L D N ex m) (hk : PerfCores.Kp cl m m')
    (hc : (cl.contains .rsp || cl.contains .rbp) = false) (h1 : cl.contains .r14 = false)
    (h2 : cl.contains .rbx = false) : Q rt S σ0 take R m0 d σ P C E L D N ex m' :=
  ⟨h.st.same hk hc, (hk.regs .r14 h1).trans h.r14, (hk.regs .rbx h2).trans h.rbx, h.le, h.le2⟩

/-- **A call that takes no block and gives none**, and writes no header: `fs` the pieces of the frame it writes. -/
theorem Q.callN (h : Q rt S σ0 take R m0 0 σ P C E L D N ex m1) (e : Ent rt S σ0 tb take R m0) (hS : 496 + S' ≤ S)
    (ef : Eff rt S' σ σ' G [] [] m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (fs : List (Nat × Nat))
    (hG : ∀ p, G p → CallG 496 (hd m0) m0 fs [] p) (ex' : List (Nat × BitVec 64))
    (hf : fsOk 496 (kept 496 ex') fs = true := by rfl)
    (hlt : fs.all (fun q ↦ decide (q.1 + q.2 ≤ 496)) = true := by rfl) (hsub : ∀ q ∈ ex', q ∈ ex := by simp) :
    Q rt S σ0 take R m0 8 σ' P C E L D N ex' m2 ∧ ∀ q, InBlks (bl P C L D) q → m2.dmem.get? q = m1.dmem.get? q :=
  ⟨⟨h.st.call e.c hS ef hr (L' := bl P C L D) (.refl _) fs [] hG ex' (hw P C E L D N) hf hlt
      (List.all_eq_true.mpr fun _ _ ↦ rfl) hsub (fun _ h ↦ h), (ef.post.1.1 .r14 rfl).trans h.r14,
      (ef.post.1.1 .rbx rfl).trans h.rbx, h.le, h.le2⟩,
    fun _ hq ↦ h.st.call_blk e.c hS ef hG hf hlt hq not_inBlks_nil⟩

/-- What `QuotaG` names. -/
theorem gs_quota {q : BitVec 64} (h : Gs (hd m0) q) : QuotaG m0 q := by
  rcases h with ⟨g, hg, h⟩ | h
  · simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **The return.** -/
theorem Q.ret (h : Q rt S σ0 take R m0 8 σ P C E L D N ex m) (e : Ent rt S σ0 tb take R m0)
    (hF : Fin p n m0.dmem m.dmem P E.toNat) {rt' : BitVec 64} {S1 : SState} {cs : List (SBool × Bool)}
    {ws' : List (Nat × Nat × BitVec 64)}
    (hf : Lf rt S 496 σ0 take R (hd m0) m0 σ (bl P C L D) ex' ws' (wenv 496 m0 (hdr (hd m0) ++ []) [] m rt') k [] m
      ⟨cs, S1, .ret (.load 0 496 8)⟩ st)
    (h1 : S1.reg .rsp = some (.ptr 0 ((496 + 8 : Nat) : Int))) (h2 : poppedOk (pu 496) S1 = true) :
    Goal rt S σ0 take m0 p n st := by
  obtain ⟨h3, h4, h5, h6⟩ := h.st.ret e.c hf h1 h2 rfl (.refl _)
  exact .inl ⟨h3, h4, σ, P, C.toNat, E.toNat, L, D.toNat, N.toNat, h5.mono fun _ h ↦ gs_quota h,
    (vecW_at (i := 0) h.st (by simp) rfl h.le).of_eq h6, (vecW_at (i := 1) h.st (by simp) rfl h.le2).of_eq h6,
    hF.keep fun i _ ↦ h6 _⟩

variable (hp : NativeRustcX64.Placed code k) (e : Ent rt S σ0 tb take R m0)
include hp e

/-- **The epilogue.** -/
theorem at211 (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data) (hF : Fin p n m0.dmem st.data.dmem P E.toNat)
    (hpc : st.pc = Host.addrOf (k + 211)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st :=
  h.st.go0 (n := 2) e.c hp w211 hpc 0 [] (hw P C E L D N) [] h.hr
    ⟨fun _ hf ↦ .done _ (h.ret e hF hf rfl (by decide +kernel)), trivial⟩

/-- The return with no number. -/
theorem at208 (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data) (hF : Fin p n m0.dmem st.data.dmem P E.toNat)
    (hpc : st.pc = Host.addrOf (k + 208)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st :=
  h.st.go0 (n := 2) e.c hp w208 hpc 0 [] (hw P C E L D N) [] h.hr
    ⟨fun _ hf ↦ .done _ (h.ret e hF hf rfl (by decide +kernel)), trivial⟩

omit hp in
/-- `close`. -/
theorem close_call (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 0 σ P C E L D N ex st.data) {j : Nat}
    (hpc : st.pc = Kraken.label! "close" ∧ retOf st.data = Host.addrOf (k + j)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + j) ∧
      ∃ σ', Q rt S σ0 take R m0 8 σ' P C E L D N [] st'.data ∧
        ∀ q, InBlks (bl P C L D) q → st'.data.dmem.get? q = st.data.dmem.get? q) ∨ TopoOut rt st') st := by
  have hS := D'.close.2
  refine (CallSpec.out (rt := rt) (D'.close.1 σ) hpc.1 (h.st.call0 e.c hS).1).mono fun st' h1 ↦ h1.imp_left fun ⟨h1, h2, h3⟩ ↦ ?_
  obtain ⟨σ', ef⟩ := h3.toEff
  exact ⟨h1.trans hpc.2, σ', h.callN e hS ef h2 [] (fun _ h ↦ h.elim) []⟩

/-- **The line trimmed**, and its number. -/
theorem at224 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data)
    (hF : Fin p n m0.dmem st.data.dmem P E.toNat) (hstr : StrAt st.data.dmem L N.toNat)
    (hpc : st.pc = Host.addrOf (k + 224)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.go0 (n := 2) e.c hp w224 hpc 227 [] (hw P C E L D N) [(0, 0, 8)] h.hr ⟨fun st1 hf ↦ ?_, trivial⟩
  have hS := D'.trim.2
  have h1 := h.leaf hf (d := 0) rfl rfl rfl rfl
  have hk := h.keep e hf rfl
  have hdi : reg st1.data .rdi = L := (hf.hm.regs .rdi _ rfl).trans (h.st.gl (g := 1) (o := 8) (by simp))
  have hsi : reg st1.data .rsi = N := (hf.hm.regs .rsi _ rfl).trans (h.st.gl (g := 1) (o := 16) (by simp))
  refine Eventually.bind (stop_apply (D'.trim.1 σ) hf.pc.1 ⟨h1.st.call0 e.c hS, ?_, ?_, ?_, Nat.mod_one _⟩)
    fun st2 h2 ↦ ?_
  · rw [hdi, hsi]
    exact h1.st.bufC e.c hS h1.memL h.le2
  · rw [hdi, hsi]
    exact hstr.of_agree fun i hi ↦ hk _ (h.line (Nat.lt_of_lt_of_le hi h.le2))
  · exact h1.st.imgC e.c hS (topoReads_lab (l := whiteMap) (n := 256) (by decide +kernel))
  rcases h2 with ⟨h2, h3, ef, -, ⟨i, h4, h5⟩, -⟩ | h2
  rotate_left
  · exact .done _ (.inr h2)
  rw [hdi] at h4
  rw [hsi] at h5
  obtain ⟨h6, h7⟩ := h1.callN e hS ef h3 [] (fun _ h ↦ h.elim) []
  have hle := h.le2
  have hD := D.isLt
  have hrd : PerfCores.Rd st2.data.dmem (reg st2.data .rax) (reg st2.data .rdx).toNat := by
    rw [h4]
    exact (h6.st.bufRd h6.memL).sub (by omega) (by omega)
  refine Eventually.bind (QuotaNum.num_run hp hrd (h2.trans hf.pc.2)) fun st3 ⟨h8, h9⟩ ↦ ?_
  refine at211 hp e (h6.same h8 rfl rfl rfl) (hF.keep fun i hi ↦ ?_) h9
  have hq := h.path' hi
  rw [h8.mem, h7 _ hq, hk _ hq]

/-- **The file read**: close it. -/
theorem at221 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data)
    (hF : Fin p n m0.dmem st.data.dmem P E.toNat) (hstr : StrAt st.data.dmem L N.toNat)
    (hpc : st.pc = Host.addrOf (k + 221)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.goS (n := 2) (l := "close") e.c hp w221 (by unfold Slot; decide +kernel) rfl hpc 224 [] (hw P C E L D N)
    [(0, 0, 8)] h.hr ⟨fun st1 hf ↦ ?_, trivial⟩
  have hk := h.keep e hf rfl
  refine Eventually.bind (close_call e D' (h.leaf hf (d := 0) rfl rfl rfl rfl) hf.pc) fun st2 hq ↦ hq.elim (fun ⟨h1, σ', h2, h3⟩ ↦ ?_) fun hq ↦ .done _ (.inr hq)
  exact at224 hp e D' h2 (hF.keep fun i hi ↦ (h3 _ (h.path' hi)).trans
    (hk _ (h.path' hi))) (hstr.of_agree fun i hi ↦
      (h3 _ (h.line (Nat.lt_of_lt_of_le hi h.le2))).trans (hk _ (h.line (Nat.lt_of_lt_of_le hi h.le2)))) h1

/-- **`read_to_string`'s return**: an error's drop runs no code. -/
theorem at194 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data)
    (hF : Fin p n m0.dmem st.data.dmem P E.toNat) (hstr : StrAt st.data.dmem L N.toNat)
    (herr : reg st.data .rax ≠ 0#64 → IoErrOk (reg st.data .rdx))
    (hpc : st.pc = Host.addrOf (k + 194)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  have shut : ∀ {lf : Leaf} {st1 : MachineState}, Lf rt S 496 σ0 take R (hd m0) m0 σ (bl P C L D) [] (hw P C E L D N)
      (wenv 496 m0 (hdr (hd m0) ++ []) [(gotAddr "close", 8)] st.data (Host.addrOf (k + 208)).toBitVec) k [(0, 0, 8)]
        st.data lf st1 → Q rt S σ0 take R m0 0 σ P C E L D N [] st1.data →
      (st1.pc = Kraken.label! "close" ∧ retOf st1.data = Host.addrOf (k + 208)) →
      Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st1 := fun {lf st1} hf h1 hpc1 ↦ by
    have hk := h.keep e hf rfl
    refine Eventually.bind (close_call e D' h1 hpc1) fun st2 hq ↦ hq.elim (fun ⟨h2, σ', h3, h4⟩ ↦ ?_) fun hq ↦ .done _ (.inr hq)
    exact at208 hp e h3 (hF.keep fun i hi ↦ (h4 _ (h.path' hi)).trans
      (hk _ (h.path' hi))) h2
  refine h.st.goS (n := 2) (l := "close") e.c hp w194 (by unfold Slot; decide +kernel) rfl hpc 208 [] (hw P C E L D N)
    [(0, 0, 8)] h.hr ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · have hk := h.keep e hf rfl
    exact at221 hp e D' (h.leaf hf rfl rfl rfl rfl) (hF.keep fun i hi ↦ hk _ (h.path' hi))
      (hstr.of_agree fun i hi ↦ hk _ (h.line (Nat.lt_of_lt_of_le hi h.le2))) hf.pc
  · exact shut hf (h.leaf hf (d := 0) rfl rfl rfl rfl) hf.pc
  · exact shut hf (h.leaf hf (d := 0) rfl rfl rfl rfl) hf.pc
  · obtain ⟨h1, h2, h3, -⟩ := hf.hc
    have h4 : reg st.data .rax = 1#64 := of_decide_eq_true (eq64.symm.trans (not_false h3))
    exact absurd (PerfCores.boxed h2 h1) (herr (by rw [h4]; decide))

/-- **The file open or not**: if it is, read it. -/
theorem at187 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 ex st.data)
    (hF : Fin p n m0.dmem st.data.dmem P E.toNat)
    (hpc : st.pc = Host.addrOf (k + 187)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.go0 (n := 2) e.c hp w187 hpc 194 [] (hw P C E L D 0#64) [(0, 0, 8), (0, 432, 436)] h.hr
    ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · have hk := h.keep e hf rfl
    exact at208 hp e (h.leaf hf rfl rfl rfl rfl) (hF.keep fun i hi ↦ hk _ (h.path' hi)) hf.pc
  have hk := h.keep e hf rfl
  have h1 := h.leaf hf (d := 0) rfl rfl rfl rfl
  have hS := D'.read.2
  have hdi : reg st1.data .rdi = fr 496 m0 + BitVec.ofNat 64 432 :=
    (hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 504) rfl 432)
  have hsi : reg st1.data .rsi = reg m0 .rsi := (hf.hm.regs .rsi _ rfl).trans (BitVec.add_zero _)
  have hg : reg m0 .rsi ∈ hd m0 := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hL : (bl P C L D).Perm (bufBlk L D.toNat ++ bufBlk P C.toNat) := List.perm_append_comm
  obtain ⟨ho, hob⟩ := h1.st.gOut e.c hS hg
  obtain ⟨hf1, hf2⟩ := h1.st.fOut e.c hS (o := 432) (n := 4) (by decide) (by decide) (by decide)
  have sub : ∀ {a : BitVec 64} {n : Nat}, OffB (bl P C L D) a n → OffB (bufBlk L D.toNat) a n :=
    fun h i hi ⟨b, hb, hp⟩ ↦ h i hi ⟨b, h1.memL b hb, hp⟩
  refine Eventually.bind (TopoOrOut.call (D'.read.1 σ L D.toNat) hf.pc.1
    ⟨⟨h1.st.ioOk e.c hS hL, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩) fun st2 h2 ↦ ?_
  · rw [hsi]; exact ho
  · rw [hsi]; exact sub hob
  · rw [hsi]; exact vecW_at (i := 1) (E := 0#64) h1.st (by simp) rfl h1.le2
  · rw [hdi]; exact hf1.1.1
  · rw [hsi, hdi]; exact e.c.hdr_fr hg (by decide) (by decide)
  · rw [hdi]; exact sub hf2
  · rw [hdi]; exact hf1.2
  rcases h2 with ⟨h2, h3, σ', L', c2, l2, ef, hv, hstr, herr⟩ | h2
  rotate_left
  · exact .done _ (.inr h2)
  obtain ⟨D2, rfl⟩ := word_bv hv.1
  obtain ⟨N2, rfl⟩ := word_bv hv.2.2.1
  have hG : ∀ q, (InRange (reg st1.data .rsi) 24 q ∨ IoG q) → CallG 496 (hd m0) m0 [] [1] q := fun q hq ↦ by
    rw [hsi] at hq
    exact hq.elim (fun hq ↦ .inr (.inl ⟨1, List.mem_singleton_self _, (by decide : 1 < 2), hq⟩)) fun hq ↦ .inr (.inr hq)
  have h4 := h1.st.call e.c hS ef h3 hL [] [1] hG [] (vecW 0 P C E) rfl rfl rfl (by simp)
    fun _ h ↦ List.mem_append_left _ h
  rw [hsi] at hv
  have h5 : Q rt S σ0 take R m0 8 σ' P C E L' D2 N2 [] st2.data := ⟨(h4.withW fun q hq ↦
      (List.mem_append.mp hq).imp id (vecW_ws (gs := hd m0) (i := 1) hv (by decide : 1 < 2) rfl q)).perm
      List.perm_append_comm,
    (ef.post.1.1 .r14 rfl).trans h1.r14, (ef.post.1.1 .rbx rfl).trans h1.rbx, h.le, hv.2.2.2⟩
  refine at194 hp e D' h5 (hF.keep fun i hi ↦ ?_) hstr herr (h2.trans hf.pc.2)
  have hi' := Nat.lt_of_lt_of_le hi h.le
  exact (h1.st.call_blk e.c hS ef hG (ks := kept 496 []) rfl rfl (h1.path hi')
    (h1.st.apart2 (.refl _) (h1.st.buf_self h1.memP hi'))).trans (hk _ (h1.path hi'))

/-- **`pop`'s return**: an error of the open is dropped. -/
theorem at174 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 ex st.data)
    (hF : Fin p n m0.dmem st.data.dmem P E.toNat)
    (herr : reg st.data .r13 = 0#64 ∨ IoErrOk (reg st.data .r12))
    (hpc : st.pc = Host.addrOf (k + 174)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.go0 (n := 2) e.c hp w174 hpc 0 [] (hw P C E L D 0#64) [] h.hr
    ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · have hk := h.keep e hf rfl
    exact at187 hp e D' (h.leaf hf rfl rfl rfl rfl) (hF.keep fun i hi ↦ hk _ (h.path' hi)) hf.pc
  · have hk := h.keep e hf rfl
    exact at187 hp e D' (h.leaf hf rfl rfl rfl rfl) (hF.keep fun i hi ↦ hk _ (h.path' hi)) hf.pc
  · have hk := h.keep e hf rfl
    exact at187 hp e D' (h.leaf hf rfl rfl rfl rfl) (hF.keep fun i hi ↦ hk _ (h.path' hi)) hf.pc
  · obtain ⟨h1, h2, h3, -⟩ := hf.hc
    rcases herr with h0 | h0
    · have h4 : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st.data .r13) (reg st.data .r13))
          (BitVec.ofNat 64 0) = false := h3
      rw [h0] at h4
      exact absurd h4 (by decide)
    · exact absurd (PerfCores.boxed h2 h1) h0

end

end

end ProverAsm.Runtime.Topo.Inner.Quota
