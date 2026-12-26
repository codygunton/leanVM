module

public import ProverAsm.Runtime.X64.Topology.Body
public import ProverAsm.Runtime.X64.Topology.Contract
public import Bridge.ProverX64V3Clmul.Code.Runtime.ToVecU8
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ToVecU8
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.Value
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `<[u8]>::to_vec` meets its contract

The smallest callee of `TOPOLOGY`'s setup with a call, and the pattern for the others:

1. `Entry`: the contract's precondition; `Mid`: the state after a call, a `Body` with the registers the function
   keeps and the caller's registers in its frame (`saves`).
2. `env_wf` and `cut_match`: a walk's environment there.
3. The walks. Regions: `0` the frame, 48 bytes below the entry's RSP and the return address; `1` the result, 24 bytes;
   read only, `2` and `3` the GOT slots of `malloc` and `memcpy`. The cuts are the calls' returns, `14` and `22`, and
   `35`, the call of `handle_error`.
4. A walk's run (`Hrk.walk_run`), and at each leaf: `Body.write` for the function's writes, `Body.callOk` for the
   callee's precondition, `Eff.of_allocated` and `Body.call` for its return, `Body.eff` for the function's own.

For a proof on this pattern:

- Put `sym_walk` in the proof's own module: no other module can read the states it defines, and the dev lane, which
  skips the kernel, does not show it at a `decide +kernel`.
- `decide` refuses `0 < (a, 24).2` with `a` a variable: write `show 0 < 24 by decide`.
- After `cases r`, close the registers that are not callee-saved with `(cases hr; done)`: at a callee-saved one
  `cases hr` succeeds and leaves the goal.
- `import all Kraken.X64.Semantics`: a register's index is not exposed, and `rfl` on `S.reg r = some v` needs it.
-/

namespace ProverAsm.Runtime.Topo.ToVec

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.ToVecU8 (code jumpTargets)

@[expose] public section

/-- The regions' labels. -/
def labs : List (Label × Nat) := [(gotLabel "malloc", 2), (gotLabel "memcpy", 3)]

/-- The GOT slots. -/
def slots : List Write := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "memcpy"⟩]

/-- A state with the known registers `regs`. -/
def cut (regs : List (Reg64 × Sym)) : SState :=
  { init [56, 24, 8, 8] regs labs with known := slots, roRegions := [2, 3] }

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 40), (.r14, .ptr 1 0)]

/-- The frame: 48 bytes below the entry's RSP. -/
abbrev fr (m0 : MachineData) : BitVec 64 := rspOf m0 - 48#64

/-- The regions the walks write. -/
def wrs (m0 : MachineData) : List (BitVec 64 × Nat) := [(fr m0, 56), (reg m0 .rdi, 24)]

/-- The regions they only read. -/
def rds [Kraken.Labels] : List (BitVec 64 × Nat) := [(gotAddr "malloc", 8), (gotAddr "memcpy", 8)]

/-- The function's writes. -/
def Wr (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ InRange (reg m0 .rdi) 24 p

/-- The caller's registers and the return address, by their place in the frame. -/
def saves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m0 .rbx), (24, reg m0 .r14), (32, reg m0 .r15), (40, reg m0 .rbp), (48, (retOf m0).toBitVec)]

/-- **The entry**: the contract's precondition. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 [] m0
  out : OutOk σ0 S m0 (reg m0 .rdi) 24
  src : CallerBytes σ0 S m0 (reg m0 .rsi) (reg m0 .rdx).toNat

/-- **The state after a call**, holding the blocks `L`: RBX the length, R14 the result, R15 the source. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (L : List Blk) (m : MachineData) : Prop where
  body : Body rt σ0 [] (Wr S m0) σ0.live m0 σ L m
  rsp : reg m .rsp = fr m0 + 8#64
  rbp : reg m .rbp = fr m0 + 40#64
  rbx : reg m .rbx = reg m0 .rdx
  r14 : reg m .r14 = reg m0 .rdi
  r15 : reg m .r15 = reg m0 .rsi
  r12 : reg m .r12 = reg m0 .r12
  r13 : reg m .r13 = reg m0 .r13
  df : m.df = false
  saved : ∀ q ∈ saves m0, WordAt m.dmem (fr m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat

/-- The environment of a walk from `m`. -/
def envAt [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m (wrs m0 ++ rds) (fun _ ↦ 0) ret with roRegions := [2, 3] }

/-- The block at `p` holds the source's bytes, if the result does not overlap them. -/
def Copied (m0 : MachineData) (p : BitVec 64) (m : MachineData) : Prop :=
  Apart (reg m0 .rdi) 24 (reg m0 .rsi) (reg m0 .rdx).toNat →
    BytesAt m.dmem p (NativeRustcX64.bytesOf m0.dmem (reg m0 .rsi) (reg m0 .rdx).toNat)

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' p,
    Eff rt S σ0 σ' (InRange (reg m0 .rdi) 24) [] (bufBlk p (reg m0 .rdx).toNat) m0 st.data ∧
      VecAt st.data.dmem (reg m0 .rdi) p (reg m0 .rdx).toNat (reg m0 .rdx).toNat ∧ Copied m0 p st.data) ∨ AtStop st

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [] 0 (cut [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)])
sym_walk w14 := run code jumpTargets [35] 14 (cut body)
sym_walk w22 := run code jumpTargets [] 22 (cut body)
sym_walk w35 := run code jumpTargets [] 35 (cut body)

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S0 : Nat} {σ0 σ σ' : RtState} {L : List Blk} {m0 m m1 m2 : MachineData}
  {ret : BitVec 64}

omit [Kraken.Labels] in
theorem length_bytes (d : DataMem) (a : BitVec 64) (n : Nat) : (NativeRustcX64.bytesOf d a n).length = n := by
  rw [NativeRustcX64.bytesOf, List.length_map, List.length_range]

omit [Kraken.Labels] in
theorem no_take {p : BitVec 64} : InBlks [] p → ¬ scratchRet m0 S p := fun h ↦ absurd h not_inBlks_nil

theorem Entry.pre (he : Entry rt S σ0 m0) : RtPre rt S σ0 m0 := he.ok.1.1

theorem Entry.wr (he : Entry rt S σ0 m0) : WrOk σ0 [] m0 (Wr S m0) := WrOk.of he.ok he.out fun _ _ ↦ not_inBlks_nil

theorem fr_toNat (he : Entry rt S σ0 m0) (hS : 48 ≤ S) : (fr m0).toNat = (rspOf m0).toNat - 48 :=
  toNat_sub_of_le (S := 48) (Nat.le_trans hS he.pre.1.1)

/-- The frame's bytes are the stack's. -/
theorem frame_scr (he : Entry rt S σ0 m0) (hS : 48 ≤ S) {i : Nat} (hi : i < 56) :
    scratchRet m0 S (fr m0 + BitVec.ofNat 64 i) := by
  have h1 := he.pre.1.1
  have h2 := he.pre.1.2.1
  have hf := fr_toNat he hS
  rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
  omega

/-- A slot of the runtime's: its word, not wrapping, not the runtime's, off the stack. -/
theorem slot (he : Entry rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) :
    WordAt m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8 ∧
      ∀ i < 8, ¬ σ0.own (gotAddr l + BitVec.ofNat 64 i) ∧ ¬ scratchRet m0 S (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3⟩ := he.pre.2.2.2.2.1.1 l hl
  exact ⟨h1, h2, fun i hi ↦ ⟨h3 i hi, he.pre.2.2.2.2.2 l hl i hi⟩⟩

theorem rds_syms {r : BitVec 64 × Nat} (hr : r ∈ rds) : ∃ l ∈ runtimeSyms, r = (gotAddr l, 8) := by
  simp only [rds, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨"malloc", by simp [runtimeSyms], rfl⟩
  · exact ⟨"memcpy", by simp [runtimeSyms], rfl⟩

/-- **A walk's environment is well formed.** -/
theorem env_wf (he : Entry rt S σ0 m0) (hS : 48 ≤ S) (hk : Kept m0.dmem m.dmem) : (envAt m0 m ret).WFRo := by
  have h2 := he.pre.1.2.1
  have hf := fr_toNat he hS
  have hfn : NoWrap (fr m0) 56 := by unfold NoWrap; omega
  have hfr : ∀ q : BitVec 64 × Nat, 0 < q.2 → NoWrap q.1 q.2 →
      (∀ i < q.2, ¬ scratchRet m0 S (q.1 + BitVec.ofNat 64 i)) → Apart (fr m0) 56 q.1 q.2 :=
    fun q h0 hn h ↦ apart_of_off (by decide) h0 hfn hn fun i hi hq ↦ by
      obtain ⟨j, hj, hp⟩ := inRange_off hq
      exact h j hj (hp ▸ frame_scr he hS hi)
  refine wfRo_split (wrs m0) rds rfl rfl (fun r hr ↦ ?_) ?_ fun w hw r hr ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨fun i hi ↦ hk _ (stackOk_mapped he.pre.1 (frame_scr he hS hi)), hfn⟩
      · exact ⟨fun i hi ↦ hk _ (he.out.1.1 i hi), he.out.1.2.1⟩
    · obtain ⟨l, hl, rfl⟩ := rds_syms hr
      obtain ⟨h1, h2, -⟩ := slot he hl
      exact ⟨fun i hi ↦ hk _ (h1.1 i hi), h2⟩
  · refine List.Pairwise.cons (fun q hq ↦ ?_) (List.pairwise_singleton _ _)
    rw [List.mem_singleton] at hq
    subst hq
    exact hfr _ (show 0 < 24 by decide) he.out.1.2.1 fun i hi ↦ (he.out.1.2.2 i hi).2
  · obtain ⟨l, hl, rfl⟩ := rds_syms hr
    obtain ⟨-, h2, h3⟩ := slot he hl
    simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hfr _ (show 0 < 8 by decide) h2 fun i hi ↦ (h3 i hi).2
    · refine Or.symm (apart_of_off (show 0 < 8 by decide) (show 0 < 24 by decide) h2 he.out.1.2.1 fun i hi ↦
        he.out.2 l hl i hi)

/-- **A walk's state holds** at `m`, with the known registers `regs`. -/
theorem cut_match (hB : Body rt σ0 [] (Wr S m0) σ0.live m0 σ L m)
    {regs : List (Reg64 × Sym)} (hr : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (envAt m0 m ret)) regs) :
    Match (envAt m0 m ret) (cut regs) m := by
  have hs : ∀ l ∈ runtimeSyms, ∀ i < 8, m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (Kraken.label! l).toBitVec i) := fun l hl ↦ by
    refine WordAt.bytes ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (hB.at_.2.2.1 l hl).1
  exact { match_ofMachine_ro (m := m) (ro := [2, 3]) (sregions := [56, 24, 8, 8]) (regions := wrs m0 ++ rds)
      (vars := fun _ ↦ 0) (ret := ret) (labels := labs) ⟨rfl, rfl, rfl, rfl, trivial⟩ hr ⟨rfl, rfl, trivial⟩
      (bounds := []) trivial (aliases := []) trivial with
    known := fun w hw ↦ by
      have hw : w ∈ slots := hw
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hs "malloc" (by simp [runtimeSyms])
      · exact hs "memcpy" (by simp [runtimeSyms]) }

/-- What a walk writes, the frame below the caller's registers and the result, is the function's. -/
theorem lim_wr (he : Entry rt S σ0 m0) (hS : 48 ≤ S) {p : BitVec 64}
    (h : InLim (envAt m0 m ret) [(0, 0, 48), (1, 0, 24)] p) : Wr S m0 p := by
  have h1 := he.pre.1.1
  have hf := fr_toNat he hS
  have ho := he.out.1.2.1
  obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> cases hb <;> simp only at h3 h4
  · refine .inl ?_
    rw [scratch_iff h1]
    omega
  · refine .inr ?_
    rw [Sym.inRange_iff ho]
    omega

omit [Kraken.Labels] in
/-- The caller's registers' words as `Mid` keeps them: bytes of the frame above `8`. -/
theorem saves_off {q : Nat × BitVec 64} (hq : q ∈ saves m0) : 16 ≤ q.1 ∧ q.1 + 8 ≤ 56 := by
  simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp

/-- The callee's stack is the function's. -/
theorem call_scr (he : Entry rt S σ0 m0) (hS : 48 + S0 ≤ S) (hrsp : rspOf m1 = rspOf m0 - BitVec.ofNat 64 48)
    {p : BitVec 64} (h : scratch m1 S0 p) : scratch m0 S p ∧ ∀ o, 8 ≤ o → o < 56 → p ≠ fr m0 + BitVec.ofNat 64 o := by
  have h1 := he.pre.1.1
  have h2 := he.pre.1.2.1
  have hf := fr_toNat he (by omega)
  have hr : (rspOf m1).toNat = (rspOf m0).toNat - 48 := by rw [hrsp]; exact hf
  rw [scratch_iff (by omega), hr] at h
  refine ⟨by rw [scratch_iff h1]; omega, fun o h3 h4 hp ↦ ?_⟩
  rw [hp, toNat_add_of_lt (by omega)] at h
  omega

omit [Kraken.Labels] in
/-- **The caller's registers' words** through a change of memory off the frame above `8`. -/
theorem saved_keep {V : BitVec 64 → Prop} (hs : SameOutside m.dmem m1.dmem V)
    (hV : ∀ o, 8 ≤ o → o < 56 → ¬ V (fr m0 + BitVec.ofNat 64 o))
    (h : ∀ q ∈ saves m0, WordAt m.dmem (fr m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat) :
    ∀ q ∈ saves m0, WordAt m1.dmem (fr m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat := fun q hq ↦ by
  have ⟨h1, h2⟩ := saves_off hq
  refine (h q hq).of_agree fun i hi ↦ hs _ ?_
  rw [addr_add]
  exact hV _ (by omega) (by omega)

/-- A byte of the function's blocks or the runtime's is not in its frame, nor in the result. -/
theorem zone_apart (he : Entry rt S σ0 m0) (hS : 48 ≤ S) {p : BitVec 64} (h : Zone σ0 [] m0 p) :
    (∀ o < 56, p ≠ fr m0 + BitVec.ofNat 64 o) ∧ ∀ i < 24, p ≠ reg m0 .rdi + BitVec.ofNat 64 i :=
  ⟨fun _ ho hp ↦ zone_off_stack he.pre (fun _ ↦ no_take) (frame_scr he hS ho) (hp ▸ h),
    fun _ hi hp ↦ (he.wr.1 _ (.inr (inRange_at he.out.1.2.1 hi))).2 (hp ▸ h)⟩

end

section
variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {m0 : MachineData} {k : Nat}

/-- A stop entry. -/
theorem stop_goal {st : MachineState} {l : Label} (hl : l ∈ stopEntries) (h : st.pc = Kraken.label! l) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := .done _ (.inr ⟨l, hl, h⟩)

/-- **From `memcpy`'s return**: the length, and the function's return. -/
theorem back22 (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 m0) (hS : 48 + S0 ≤ S) {p : BitVec 64}
    (hn : (reg m0 .rdx).toNat ≠ 0) {st : MachineState}
    (hM : Mid rt S σ0 m0 σ [(p, (reg m0 .rdx).toNat)] st.data) (hpc : st.pc = Host.addrOf (k + 22))
    (h0 : WordAt st.data.dmem (reg m0 .rdi) 8 (reg m0 .rdx).toNat)
    (h8 : WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 p.toNat) (hcp : Copied m0 p st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 48 ≤ S := by omega
  have hwf := env_wf (ret := 0) he hS' hM.body.kept
  refine walk_run hp w22 hwf (fun lf hlf ↦ ?_) hpc
    (cut_match hM.body ⟨hM.rsp, hM.rbp, hM.r14.trans (BitVec.add_zero _).symm, trivial⟩) [(1, 16, 24)]
    (fun lf hlf ↦ ?_) fun lf hlf st' h hk hs ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · exact trivial
  · decide +kernel
  obtain ⟨hm, -, hpc'⟩ := h
  have ho := he.out.1.2.1
  have hf := fr_toNat he hS'
  have hV : ∀ q, InLim (envAt m0 st.data 0) [(1, 16, 24)] q →
      (reg m0 .rdi).toNat + 16 ≤ q.toNat ∧ q.toNat < (reg m0 .rdi).toNat + 24 := fun q ⟨x, hx, b, sz, hb, h3, h4⟩ ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    cases hb
    exact ⟨h3, h4⟩
  have hB' := hM.body.write he.wr hk hs fun q hq ↦ .inl (.inr (by
    have := hV q hq
    rw [Sym.inRange_iff ho]
    omega))
  unfold NoWrap at ho
  -- The caller's registers, popped.
  have ld : ∀ q ∈ saves m0, (Sym.load 0 q.1 8).eval (envAt m0 st.data 0) = q.2 := fun q hq ↦
    (load_word rfl (hM.saved q hq)).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hrbx : (Sym.reg .rbx).eval (envAt m0 st.data 0) = reg m0 .rdx := hM.rbx
  refine .done _ (.inl ⟨?_, ?_, σ, p, ?_, ⟨?_, ?_, ?_, Nat.le_refl _⟩, fun ha i hi ↦ ?_⟩)
  · refine (show st'.pc = Int64.ofBitVec _ from hpc').trans ?_
    rw [ld (48, (retOf m0).toBitVec) (by simp [saves])]
    exact Int64.ofBitVec_toBitVec _
  · refine (hm.regs .rsp (.ptr 0 56) rfl).trans ?_
    show rspOf m0 - 48#64 + 56#64 = _
    bv_omega
  · refine hB'.eff (List.Perm.refl _) (.of_eq (by rw [bufBlk, ite_eq_right hn])) (fun _ h ↦ h) (fun r hr ↦ ?_)
      (hm.df.trans hM.df)
    cases r <;> first
      | (cases hr; done)
      | exact (hm.regs .rbx (.load 0 16 8) rfl).trans (ld (16, reg m0 .rbx) (by simp [saves]))
      | exact (hm.regs .r14 (.load 0 24 8) rfl).trans (ld (24, reg m0 .r14) (by simp [saves]))
      | exact (hm.regs .r15 (.load 0 32 8) rfl).trans (ld (32, reg m0 .r15) (by simp [saves]))
      | exact (hm.regs .rbp (.load 0 40 8) rfl).trans (ld (40, reg m0 .rbp) (by simp [saves]))
      | exact (hm.regs .r12 (.reg .r12) rfl).trans hM.r12
      | exact (hm.regs .r13 (.reg .r13) rfl).trans hM.r13
  · refine h0.of_agree fun i hi ↦ hs _ fun hq ↦ ?_
    have := hV _ hq
    rw [toNat_add_of_lt (by omega)] at this
    omega
  · refine h8.of_agree fun i hi ↦ hs _ fun hq ↦ ?_
    have := hV _ hq
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, toNat_add_of_lt (by omega)] at this
    omega
  · have := word_written hm (r := 1) (o := 16) (n := 8) (b := reg m0 .rdi) (sz := 24) rfl (by decide)
      (v := .reg .rbx) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rwa [hrbx] at this
  · have hi' : i < (reg m0 .rdx).toNat := Nat.lt_of_lt_of_eq hi (length_bytes _ _ _)
    have hb := hM.body.at_.2.1.2.2 _ (hM.body.mem_live (List.mem_singleton_self _))
    refine (hs _ fun hq ↦ ?_).trans (hcp ha i hi)
    have := hV _ hq
    have hout : InRange (reg m0 .rdi) 24 (p + BitVec.ofNat 64 i) := by rw [Sym.inRange_iff ho]; omega
    exact (he.wr.1 _ (.inr hout)).2
      (hM.body.zone _ ⟨_, List.mem_singleton_self _, inRange_at hb.2.1 hi'⟩)

/-- **From `malloc`'s return**: the stop, or the call of `memcpy`. -/
theorem back14 (hp : NativeRustcX64.Placed code k) (hcpy : MemcpySpec S0) (he : Entry rt S σ0 m0) (hS : 48 + S0 ≤ S)
    (hn : (reg m0 .rdx).toNat ≠ 0) {st : MachineState}
    (hM : Mid rt S σ0 m0 σ (if reg st.data .rax = 0 then [] else [(reg st.data .rax, (reg m0 .rdx).toNat)]) st.data)
    (hpc : st.pc = Host.addrOf (k + 14)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 48 ≤ S := by omega
  have hr0 := he.pre.1.1
  have hf := fr_toNat he hS'
  have ho := he.out.1.2.1
  refine walk_run hp w14 (env_wf (ret := (Host.addrOf (k + 22)).toBitVec) he hS' hM.body.kept) ?_ hpc
    (cut_match hM.body ⟨hM.rsp, hM.rbp, hM.r14.trans (BitVec.add_zero _).symm, trivial⟩) [(0, 0, 8), (1, 0, 16)]
    ?_ fun lf hlf st1 h hk hs ↦ ?_
  · intro lf hlf
    rcases List.mem_cons.mp hlf with rfl | hlf
    · exact trivial
    · rw [List.mem_singleton] at hlf
      subst hlf
      exact rfl
  · intro lf hlf
    rcases List.mem_cons.mp hlf with rfl | hlf
    · decide +kernel
    · rw [List.mem_singleton] at hlf
      subst hlf
      decide +kernel
  have hB1 := hM.body.write he.wr hk hs fun p hp ↦ .inl (lim_wr he hS' (ret := (Host.addrOf (k + 22)).toBitVec) (by
    obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨(0, 0, 48), by simp, b, sz, hb, h3, by simp only at h4 ⊢; omega⟩
    · exact ⟨(1, 0, 24), by simp, b, sz, hb, h3, by simp only at h4 ⊢; omega⟩))
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- `handle_error`.
    obtain ⟨hm, -, hpc1⟩ := h
    refine walk_run hp w35 (env_wf (ret := (Host.addrOf (k + 39)).toBitVec) he hS' hB1.kept) (fun lf hlf ↦ ?_) hpc1
      (cut_match hB1 ⟨hm.regs .rsp (.ptr 0 8) rfl, hm.regs .rbp (.ptr 0 40) rfl, hm.regs .r14 (.ptr 1 0) rfl, trivial⟩)
      [(0, 0, 8)]
      (fun lf hlf ↦ ?_) fun lf hlf st2 h _ _ ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
    · exact rfl
    · decide +kernel
    · exact stop_goal (l := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error") (by simp [stopEntries]) h.2.2.1
  -- `memcpy`.
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, hc, hpc1⟩ := h
  have hrax : reg st.data .rax ≠ 0 := fun h0 ↦
    of_decide_eq_false (eq64.symm.trans hc.1) (and64.trans h0)
  rw [ite_eq_right hrax] at hM hB1
  have hL : (reg st.data .rax, (reg m0 .rdx).toNat) ∈ [(reg st.data .rax, (reg m0 .rdx).toNat)] :=
    List.mem_singleton_self _
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := (hm.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = reg st.data .rax := hm.regs .rdi (.reg .rax) rfl
  have hrsi : reg st1.data .rsi = reg m0 .rsi := (hm.regs .rsi (.reg .r15) rfl).trans hM.r15
  have hrdx : reg st1.data .rdx = reg m0 .rdx := (hm.regs .rdx (.reg .rbx) rfl).trans hM.rbx
  have hd := hB1.blk he.pre (fun _ ↦ no_take) hrsp hS hL
  have hsr := hB1.callerBytes he.pre hrsp hS he.src fun _ _ ↦ not_inBlks_nil
  have hst := (hB1.rtPre he.pre (fun _ ↦ no_take) hrsp hS).1
  have hzone : ∀ p, InRange (reg st.data .rax) (reg m0 .rdx).toNat p → Zone σ0 [] m0 p := fun p hp ↦
    hB1.zone p ⟨_, hL, hp⟩
  have hpos : 0 < (reg m0 .rdx).toNat := Nat.pos_of_ne_zero hn
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data S0 ∧ st1.data.df = false := by
    refine ⟨?_, hst, hm.df.trans hM.df⟩
    unfold MemcpyPre
    simp only [hrdi, hrsi, hrdx]
    refine ⟨StackOk.mono hst (Nat.zero_le _), hd.1, hsr.1, hd.2.1, hsr.2.1, ?_, ?_⟩
    · refine Or.symm (apart_of_off hpos hpos hsr.2.1 hd.2.1 fun i hi hin ↦ ?_)
      exact not_zone he.src (fun _ _ ↦ not_inBlks_nil) i hi (hzone _ hin)
    · refine Or.symm (apart_of_off (by decide) hpos hst.2.1 hd.2.1 fun i hi hin ↦ ?_)
      refine zone_off_stack he.pre (fun _ ↦ no_take) (frame_scr he hS' (i := i) (by omega)) ?_
      have := hzone _ hin
      rwa [hrsp] at this
  refine Eventually.bind (Spec.apply hcpy hpc1.1 hpre) fun st2 ⟨h1, h2, h3, h4⟩ ↦ ?_
  obtain ⟨hsv, hs2⟩ := memcpy_same h3
  rw [hrdi, hrdx] at hs2
  have hB2 := hB1.write he.wr hsv.2 hs2 fun p hp ↦ hp.imp (fun h ↦ .inl (call_scr he hS hrsp h).1)
    fun h ↦ ⟨_, hL, h⟩
  have hcopy : Copied m0 (reg st.data .rax) st2.data := fun ha i hi ↦ by
    have hsrc : NativeRustcX64.bytesOf st1.data.dmem (reg m0 .rsi) (reg m0 .rdx).toNat =
        NativeRustcX64.bytesOf m0.dmem (reg m0 .rsi) (reg m0 .rdx).toNat := by
      refine List.map_congr_left fun j hj ↦ ?_
      have hj := List.mem_range.mp hj
      rw [hB1.get_eq (not_zone he.src (fun _ _ ↦ not_inBlks_nil) j hj) fun hw ↦ ?_]
      rcases hw with hw | hw
      · refine (he.src.2.2 j hj).2 ?_
        rw [scratch_iff hr0] at hw
        rw [scratchRet_iff hr0 he.pre.1.2.1]
        omega
      · exact not_inRange_of_apart ho he.src.2.1 ha hw (inRange_at he.src.2.1 hj)
    obtain ⟨⟨d, ⟨-, hby, -⟩, hsd⟩, -⟩ := h3
    have hby : BytesAt d (reg st1.data .rdi)
        (NativeRustcX64.bytesOf st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat) := hby
    rw [hrdi, hrsi, hrdx, hsrc] at hby
    refine (hsd _ fun hq ↦ ?_).trans (hby i hi)
    exact (he.wr.1 _ (.inl (call_scr he hS hrsp hq).1)).2
      (hzone _ (inRange_at hd.2.1 (Nat.lt_of_lt_of_eq hi (length_bytes _ _ _))))
  have hlim : ∀ o, 8 ≤ o → o < 56 →
      ¬ InLim (envAt m0 st.data (Host.addrOf (k + 22)).toBitVec) [(0, 0, 8), (1, 0, 16)]
        (fr m0 + BitVec.ofNat 64 o) := fun o h5 h6 ⟨q, hq, b, sz, hb, h7, h8⟩ ↦ by
    have h9 := he.pre.1.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hb <;> simp only at h7 h8
    · rw [toNat_add_of_lt (by omega)] at h8
      omega
    · refine (he.out.1.2.2 ((fr m0 + BitVec.ofNat 64 o).toNat - (reg m0 .rdi).toNat) (by omega)).2 ?_
      unfold NoWrap at ho
      rw [show reg m0 .rdi + BitVec.ofNat 64 ((fr m0 + BitVec.ofNat 64 o).toNat - (reg m0 .rdi).toNat) =
        fr m0 + BitVec.ofNat 64 o from BitVec.eq_of_toNat_eq (by rw [toNat_add_of_lt (by omega)]; omega)]
      exact frame_scr he hS' h6
  have hsave := saved_keep hs2 (fun o h5 h6 hp ↦ hp.elim (fun h ↦ (call_scr he hS hrsp h).2 o h5 h6 rfl)
    fun h ↦ (zone_apart he hS' (hzone _ h)).1 o h6 rfl) (saved_keep hs hlim hM.saved)
  -- The result's words, written before the call.
  have out : ∀ (o : Nat) (x : BitVec 64), o + 8 ≤ 24 →
      WordAt st1.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 x.toNat →
      WordAt st2.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 x.toNat := fun o x h5 hw ↦
    hw.of_agree fun i hi ↦ hs2 _ fun hp ↦ by
      rw [addr_add] at hp
      rcases hp with hp | hp
      · have := (call_scr he hS hrsp hp).1
        refine (he.out.1.2.2 (o + i) (by omega)).2 ?_
        rw [scratch_iff hr0] at this
        rw [scratchRet_iff hr0 he.pre.1.2.1]
        omega
      · exact (zone_apart he hS' (hzone _ hp)).2 (o + i) (by omega) rfl
  have w0 := word_written hm (r := 1) (o := 0) (n := 8) (b := reg m0 .rdi) (sz := 24) rfl (by decide)
    (v := .reg .rbx) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have w8 := word_written hm (r := 1) (o := 8) (n := 8) (b := reg m0 .rdi) (sz := 24) rfl (by decide)
    (v := .reg .rax) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have e0 : (Sym.reg .rbx).eval (envAt m0 st.data (Host.addrOf (k + 22)).toBitVec) = reg m0 .rdx := hM.rbx
  rw [e0] at w0
  have w0' := out 0 _ (by omega) w0
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0'
  have reg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsv.1
  refine back22 hp he hS hn (p := reg st.data .rax) ⟨hB2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h4, hsave⟩ (h1.trans hpc1.2) w0'
    (out 8 _ (by omega) w8) hcopy
  · exact h2.trans (by rw [hrsp])
  · exact (reg2 .rbp rfl).trans (hm.regs .rbp (.ptr 0 40) rfl)
  · exact (reg2 .rbx rfl).trans ((hm.regs .rbx (.reg .rbx) rfl).trans hM.rbx)
  · exact (reg2 .r14 rfl).trans ((hm.regs .r14 (.ptr 1 0) rfl).trans (BitVec.add_zero _))
  · exact (reg2 .r15 rfl).trans ((hm.regs .r15 (.reg .r15) rfl).trans hM.r15)
  · exact (reg2 .r12 rfl).trans ((hm.regs .r12 (.reg .r12) rfl).trans hM.r12)
  · exact (reg2 .r13 rfl).trans ((hm.regs .r13 (.reg .r13) rfl).trans hM.r13)

/-- **The entry**: an empty slice at once, or the call of `malloc`. -/
theorem entry_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hcpy : MemcpySpec S0) (he : Entry rt S σ0 m0)
    (hS : 48 + S0 ≤ S) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 48 ≤ S := by omega
  have hr0 := he.pre.1.1
  have hf := fr_toNat he hS'
  have hB0 : Body rt σ0 [] (Wr S m0) σ0.live m0 σ0 [] m0 := Body.start he.pre (List.Perm.refl _)
  refine walk_run hp wEntry (env_wf (ret := (Host.addrOf (k + 14)).toBitVec) he hS' fun _ h ↦ h) ?_ rfl
    (cut_match (regs := [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]) hB0
      ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, trivial⟩) [(0, 0, 48), (1, 0, 24)]
    ?_ fun lf hlf st1 h hk hs ↦ ?_
  · intro lf hlf
    rcases List.mem_cons.mp hlf with rfl | hlf
    · exact trivial
    · rw [List.mem_singleton] at hlf
      subst hlf
      exact rfl
  · intro lf hlf
    rcases List.mem_cons.mp hlf with rfl | hlf
    · decide +kernel
    · rw [List.mem_singleton] at hlf
      subst hlf
      decide +kernel
  have hB1 := hB0.write he.wr hk hs fun p hp ↦ .inl (lim_wr he hS' hp)
  have hret : (Sym.load 0 48 8).eval (envAt m0 m0 (Host.addrOf (k + 14)).toBitVec) = (retOf m0).toBitVec := by
    refine (load_word (a := rspOf m0) (BitVec.sub_add_cancel _ _) (wordAt_ret fun i hi ↦ ?_)).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    refine stackOk_mapped he.pre.1 ?_
    rw [scratchRet_iff hr0 he.pre.1.2.1, toNat_add_of_lt (by have := he.pre.1.2.1; omega)]
    omega
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- An empty slice: capacity `0` and the address `1`.
    obtain ⟨hm, hc, hpc1⟩ := h
    have hz : reg m0 .rdx = 0#64 := and64.symm.trans (of_decide_eq_true (eq64.symm.trans hc.1))
    have hz' : (reg m0 .rdx).toNat = 0 := by rw [hz]; rfl
    have wd : ∀ (o n : Nat) (hn : n < 256), o + 8 ≤ 24 →
        (∀ i < 8, findWrite 1 (o + i) wEntry.S0.mem = some (.lit n, i)) →
        WordAt st1.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 n := fun o n hn ho hw ↦ by
      have h := word_written hm (r := 1) (o := o) (n := 8) (b := reg m0 .rdi) (sz := 24) rfl ho (v := .lit n) hw
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      rwa [show ((Sym.lit n).eval (envAt m0 m0 (Host.addrOf (k + 14)).toBitVec)).toNat = n from by
        show (BitVec.ofNat 64 n).toNat = n
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]] at h
    refine .done _ (.inl ⟨?_, ?_, σ0, 1#64, ?_, ?_, fun _ i hi ↦ ?_⟩)
    · refine (show st1.pc = Int64.ofBitVec _ from hpc1).trans ?_
      rw [hret]
      exact Int64.ofBitVec_toBitVec _
    · refine (hm.regs .rsp (.ptr 0 56) rfl).trans ?_
      show rspOf m0 - 48#64 + 56#64 = _
      bv_omega
    · refine hB1.eff (List.Perm.refl _) (.of_eq (by rw [hz', bufBlk, ite_eq_left rfl])) (fun _ h ↦ h) (fun r hr ↦ ?_)
        (hm.df.trans he.ok.1.2.1)
      have sv : wEntry.S0.reg r = some (.reg r) := by cases r <;> first | (cases hr; done) | rfl
      exact hm.regs r _ sv
    · rw [hz']
      have w0 := wd 0 0 (by decide) (by decide) (by decide +kernel)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
      exact ⟨w0, wd 8 1 (by decide) (by decide) (by decide +kernel),
        wd 16 0 (by decide) (by decide) (by decide +kernel), Nat.le_refl _⟩
    · rw [length_bytes, hz'] at hi
      exact absurd hi (Nat.not_lt_zero _)
  -- `malloc`.
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, hc, hpc1⟩ := h
  have hn : (reg m0 .rdx).toNat ≠ 0 := fun h0 ↦
    of_decide_eq_false (eq64.symm.trans hc.1) (and64.trans (BitVec.eq_of_toNat_eq h0))
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := (hm.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = reg m0 .rdx := hm.regs .rdi (.reg .rdx) rfl
  have hpre := hB1.rtPre he.pre (fun _ ↦ no_take) hrsp hS
  -- The caller's registers, pushed, and the return address.
  have pushed : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 56 →
      (∀ i < 8, findWrite 0 (o + i) wEntry.S1.mem = some (.reg r, i)) →
      WordAt st1.data.dmem (fr m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw ↦
    word_written hm (r := 0) (b := fr m0) (sz := 56) rfl ho (v := .reg r) hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have hra : WordAt st1.data.dmem (fr m0 + BitVec.ofNat 64 48) 8 (retOf m0).toBitVec.toNat := by
    have h48 : fr m0 + BitVec.ofNat 64 48 = rspOf m0 := BitVec.sub_add_cancel _ _
    rw [h48]
    have hmap : ∀ i < 8, scratchRet m0 S (rspOf m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [scratchRet_iff hr0 he.pre.1.2.1, toNat_add_of_lt (by have := he.pre.1.2.1; omega)]
      omega
    refine (wordAt_ret fun i hi ↦ stackOk_mapped he.pre.1 (hmap i hi)).of_agree fun i hi ↦ hs _ fun hp ↦ ?_
    rcases lim_wr he hS' hp with h | h
    · rw [scratch_iff hr0, toNat_add_of_lt (by have := he.pre.1.2.1; omega)] at h
      omega
    · obtain ⟨j, hj, h⟩ := inRange_off h
      exact (he.out.1.2.2 j hj).2 (h ▸ hmap i hi)
  have hsave : ∀ q ∈ saves m0, WordAt st1.data.dmem (fr m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat := by
    intro q hq
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pushed 16 .rbx (by decide) (by decide +kernel)
    · exact pushed 24 .r14 (by decide) (by decide +kernel)
    · exact pushed 32 .r15 (by decide) (by decide +kernel)
    · exact pushed 40 .rbp (by decide) (by decide +kernel)
    · exact hra
  refine Eventually.bind (Spec.apply (hmal σ0) hpc1.1 ⟨hpre, by rw [hrdi]; omega, hm.df.trans he.ok.1.2.1⟩)
    fun st2 ⟨h1, h2, ⟨σ1, ha⟩, h4⟩ ↦ ?_
  rw [hrdi] at ha
  have e := Eff.of_allocated ha h4
  have hB2 := hB1.call e (L' := []) (List.Perm.refl _) fun p hp ↦ hp.elim (fun h ↦ h.elim) fun h ↦
    .inl (.inl (call_scr he hS hrsp h).1)
  rw [List.append_nil] at hB2
  have hsave2 := saved_keep e.post.2.2.2.1 (fun o h5 h6 hp ↦ by
    rcases hp with hp | hp | (hp | hp) | hp
    · exact (zone_apart he hS' (hB1.own _ hp)).1 o h6 rfl
    · exact (call_scr he hS hrsp hp).2 o h5 h6 rfl
    · exact hp
    · exact not_inBlks_nil hp
    · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome
        (hB1.kept _ (stackOk_mapped he.pre.1 (frame_scr he hS' h6))) hp) hsave
  have reg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := e.post.1.1
  refine back14 hp hcpy he hS hn ⟨hB2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h4, hsave2⟩ (h1.trans hpc1.2)
  · exact h2.trans (by rw [hrsp])
  · exact (reg2 .rbp rfl).trans (hm.regs .rbp (.ptr 0 40) rfl)
  · exact (reg2 .rbx rfl).trans (hm.regs .rbx (.reg .rdx) rfl)
  · exact (reg2 .r14 rfl).trans ((hm.regs .r14 (.ptr 1 0) rfl).trans (BitVec.add_zero _))
  · exact (reg2 .r15 rfl).trans (hm.regs .r15 (.reg .rsi) rfl)
  · exact (reg2 .r12 rfl).trans (hm.regs .r12 (.reg .r12) rfl)
  · exact (reg2 .r13 rfl).trans (hm.regs .r13 (.reg .r13) rfl)

/-- **`<[u8]>::to_vec` meets its contract**, with 48 bytes of stack besides its calls' `S0`. -/
theorem to_vec_spec (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hcpy : MemcpySpec S0) (hS : 48 + S0 ≤ S) :
    ToVecSpec rt S := by
  rintro σ0 m0 ⟨h1, h2, h3⟩
  rw [show Kraken.label! toVecLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact entry_step hp hmal hcpy ⟨h1, h2, h3⟩ hS

end

#guard_axioms to_vec_spec

end

end ProverAsm.Runtime.Topo.ToVec
